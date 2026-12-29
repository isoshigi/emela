//! Unit tests for lowering monomorphic Core IR into the fact-preserving SSA fragment.

use emela_core::{
    Arm, BinOp, Builtin, Callee, CtorRef, EnumDef, Expr, External, ExternalBinding, HostModule,
    HostRef, Lit, Module, OpTy, Pat, TypeId, UnOp, VariantDef,
};

use emela_ir::{
    DefectKind, EvalValue, LowerErrorKind, Outcome, Type, eval_with_limit, lower_function,
    lower_monomorphic, verify,
};

fn int_binary(core: &mut Module, op: BinOp, ty: OpTy) -> emela_core::FnId {
    let f = core.declare("op", false);
    let x = core.local("x", TypeId::INT);
    let y = core.local("y", TypeId::INT);
    let body = Expr::Binary {
        op,
        ty,
        lhs: Box::new(Expr::Var(x)),
        rhs: Box::new(Expr::Lit(Lit::Int(2))),
    };
    core.define(f, vec![x, y], TypeId::INT, body);
    f
}

#[test]
fn lowers_scalar_arithmetic_rem_and_float_negation() {
    let mut core = Module::new();
    let f = int_binary(&mut core, BinOp::Rem, OpTy::Int);
    let ir = lower_function(&core, f).unwrap();
    verify(&ir).unwrap();
    assert_eq!(
        eval_with_limit(&ir, &[EvalValue::Int(7), EvalValue::Int(0)], 100).outcome,
        Outcome::Returned(EvalValue::Int(1))
    );
    assert_eq!(
        eval_with_limit(&ir, &[EvalValue::Int(-7), EvalValue::Int(0)], 100).outcome,
        Outcome::Returned(EvalValue::Int(-1))
    );

    // Float negation from Core unary Neg lowers to FloatNeg.
    let f = core.declare("fneg", false);
    let x = core.local("x", TypeId::FLOAT);
    let body = Expr::Unary {
        op: UnOp::Neg,
        ty: OpTy::Float,
        operand: Box::new(Expr::Var(x)),
    };
    core.define(f, vec![x], TypeId::FLOAT, body);
    let ir = lower_function(&core, f).unwrap();
    verify(&ir).unwrap();
    let out = eval_with_limit(&ir, &[EvalValue::Float(2.5)], 100).outcome;
    assert_eq!(out, Outcome::Returned(EvalValue::Float(-2.5)));
}

#[test]
fn single_variant_enum_lowers_to_record_and_multi_variant_to_sum() {
    let mut core = Module::new();
    let body_enum = core.add_enum(EnumDef {
        name: "Body".into(),
        params: 0,
        variants: vec![VariantDef::named("Body", vec![("x", TypeId::INT)])],
        error: false,
        external: false,
    });
    let body_ty = core.enum_type(body_enum, Vec::new());
    let make = core.declare("make_body", false);
    let x = core.local("x", TypeId::INT);
    let body = Expr::Ctor {
        ctor: emela_core::CtorRef {
            enum_id: body_enum,
            variant: 0,
        },
        ty_args: Vec::new(),
        args: vec![Expr::Var(x)],
    };
    core.define(make, vec![x], body_ty, body);
    let make_ir = lower_function(&core, make).unwrap();
    verify(&make_ir).unwrap();
    assert_eq!(make_ir.ret_ty, Type::Record(vec![Type::Int]));
    assert_eq!(
        eval_with_limit(&make_ir, &[EvalValue::Int(7)], 100).outcome,
        Outcome::Returned(EvalValue::Record(vec![EvalValue::Int(7)]))
    );

    let get = core.declare("body_x", false);
    let b = core.local("b", body_ty);
    let field = Expr::Field {
        base: Box::new(Expr::Var(b)),
        ctor: emela_core::CtorRef {
            enum_id: body_enum,
            variant: 0,
        },
        index: 0,
    };
    core.define(get, vec![b], TypeId::INT, field);
    let get_ir = lower_function(&core, get).unwrap();
    verify(&get_ir).unwrap();
    assert_eq!(
        eval_with_limit(&get_ir, &[EvalValue::Record(vec![EvalValue::Int(9)])], 100).outcome,
        Outcome::Returned(EvalValue::Int(9))
    );

    let choice_enum = core.add_enum(EnumDef {
        name: "Choice".into(),
        params: 0,
        variants: vec![
            VariantDef::positional("A", vec![TypeId::INT]),
            VariantDef::unit("B"),
        ],
        error: false,
        external: false,
    });
    let choice_ty = core.enum_type(choice_enum, Vec::new());
    let choose = core.declare("choose", false);
    let flag = core.local("flag", TypeId::BOOL);
    let body = Expr::If {
        cond: Box::new(Expr::Var(flag)),
        then: Box::new(Expr::Ctor {
            ctor: emela_core::CtorRef {
                enum_id: choice_enum,
                variant: 0,
            },
            ty_args: Vec::new(),
            args: vec![Expr::Lit(Lit::Int(1))],
        }),
        else_: Box::new(Expr::Ctor {
            ctor: emela_core::CtorRef {
                enum_id: choice_enum,
                variant: 1,
            },
            ty_args: Vec::new(),
            args: Vec::new(),
        }),
    };
    core.define(choose, vec![flag], choice_ty, body);
    let choose_ir = lower_function(&core, choose).unwrap();
    verify(&choose_ir).unwrap();
    assert_eq!(
        choose_ir.ret_ty,
        Type::Sum(vec![vec![Type::Int], Vec::new()])
    );
    assert_eq!(
        eval_with_limit(&choose_ir, &[EvalValue::Bool(true)], 100).outcome,
        Outcome::Returned(EvalValue::Sum {
            variant: 0,
            fields: vec![EvalValue::Int(1)]
        })
    );
    assert_eq!(
        eval_with_limit(&choose_ir, &[EvalValue::Bool(false)], 100).outcome,
        Outcome::Returned(EvalValue::Sum {
            variant: 1,
            fields: Vec::new(),
        })
    );

    let both = lower_monomorphic(&core, &[make, choose]).unwrap();
    assert_eq!(both.len(), 2);
}

#[test]
fn recursive_and_unsupported_core_features_return_structured_errors() {
    let mut core = Module::new();
    let rec = core.declare("rec", false);
    let x = core.local("x", TypeId::INT);
    let body = Expr::Call {
        callee: Callee::Direct {
            f: rec,
            ty_args: Vec::new(),
        },
        args: vec![Expr::Var(x)],
        fails: false,
        suspends: false,
    };
    core.define(rec, vec![x], TypeId::INT, body);
    let errors = lower_function(&core, rec).unwrap_err();
    assert_eq!(errors[0].kind, LowerErrorKind::RecursiveCall);
    assert!(errors[0].to_string().contains("rec"));

    let div = int_binary(&mut core, BinOp::Div, OpTy::Int);
    let errors = lower_function(&core, div).unwrap_err();
    assert_eq!(errors[0].kind, LowerErrorKind::UnsupportedFeature);

    let host = core.declare("host", false);
    let hx = core.local("hx", TypeId::INT);
    core.define_external(
        host,
        vec![hx],
        TypeId::INT,
        External {
            bindings: vec![ExternalBinding {
                target: "c".into(),
                host: HostRef::Global("host_fn".into()),
            }],
        },
    );
    let caller = core.declare("caller", false);
    let body = Expr::Call {
        callee: Callee::Direct {
            f: host,
            ty_args: Vec::new(),
        },
        args: vec![Expr::Lit(Lit::Int(1))],
        fails: false,
        suspends: false,
    };
    core.define(caller, vec![], TypeId::INT, body);
    let errors = lower_function(&core, caller).unwrap_err();
    assert_eq!(errors[0].kind, LowerErrorKind::UnsupportedFeature);
}

#[test]
fn unchecked_array_load_gets_an_explicit_guard_defect() {
    let mut core = Module::new();
    let array_ty = TypeId::INT;
    let array_core = core.intern(emela_core::Type::Array(array_ty));
    let load = core.declare("load", false);
    let a = core.local("a", array_core);
    let i = core.local("i", TypeId::INT);
    let body = Expr::Builtin {
        op: Builtin::ArrayLoadUnchecked,
        ty_args: vec![TypeId::INT],
        args: vec![Expr::Var(a), Expr::Var(i)],
    };
    core.define(load, vec![a, i], TypeId::INT, body);
    let ir = lower_function(&core, load).unwrap();
    verify(&ir).unwrap();
    let ok = eval_with_limit(
        &ir,
        &[
            EvalValue::Array(vec![EvalValue::Int(10), EvalValue::Int(20)]),
            EvalValue::Int(1),
        ],
        100,
    );
    assert_eq!(ok.outcome, Outcome::Returned(EvalValue::Int(20)));
    assert_eq!(ok.counts.bounds_guards, 1);
    assert_eq!(ok.counts.array_get, 1);

    let bad = eval_with_limit(
        &ir,
        &[
            EvalValue::Array(vec![EvalValue::Int(10)]),
            EvalValue::Int(4),
        ],
        100,
    );
    assert!(matches!(
        bad.outcome,
        Outcome::Defect {
            kind: emela_ir::DefectKind::IndexOutOfBounds,
            ..
        }
    ));
    assert_eq!(bad.counts.defects_raised, 1);
}

fn int_array_ty(core: &mut Module) -> TypeId {
    core.intern(emela_core::Type::Array(TypeId::INT))
}

fn lower_and_verify(core: &Module, f: emela_core::FnId) -> emela_ir::Function {
    let ir = lower_function(core, f).unwrap();
    verify(&ir).unwrap();
    ir
}

#[test]
fn nested_patterns_match_recursively() {
    // Tuple literal subpatterns.
    let mut core = Module::new();
    let pair_ty = core.tuple(vec![TypeId::INT, TypeId::INT]);
    let pair_fn = core.declare("pair_match", false);
    let p = core.local("p", pair_ty);
    let x = core.local("x", TypeId::INT);
    let body = Expr::Match {
        scrutinee: Box::new(Expr::Var(p)),
        arms: vec![
            Arm {
                pat: Pat::Tuple(vec![Pat::Lit(Lit::Int(0)), Pat::Bind(x)]),
                guard: None,
                body: Expr::Var(x),
            },
            Arm {
                pat: Pat::Wild,
                guard: None,
                body: Expr::Lit(Lit::Int(99)),
            },
        ],
    };
    core.define(pair_fn, vec![p], TypeId::INT, body);
    let ir = lower_and_verify(&core, pair_fn);
    assert_eq!(
        eval_with_limit(
            &ir,
            &[EvalValue::Record(vec![
                EvalValue::Int(1),
                EvalValue::Int(7)
            ])],
            1000
        )
        .outcome,
        Outcome::Returned(EvalValue::Int(99))
    );
    assert_eq!(
        eval_with_limit(
            &ir,
            &[EvalValue::Record(vec![
                EvalValue::Int(0),
                EvalValue::Int(7)
            ])],
            1000
        )
        .outcome,
        Outcome::Returned(EvalValue::Int(7))
    );

    // Single-variant enum fields are matched recursively as record fields.
    let wrap = core.add_enum(EnumDef {
        name: "Wrap".into(),
        params: 0,
        variants: vec![VariantDef::positional("Wrap", vec![TypeId::INT])],
        error: false,
        external: false,
    });
    let wrap_ty = core.enum_type(wrap, Vec::new());
    let wrap_fn = core.declare("wrap_match", false);
    let w = core.local("w", wrap_ty);
    let v = core.local("v", TypeId::INT);
    let ctor = CtorRef {
        enum_id: wrap,
        variant: 0,
    };
    let body = Expr::Match {
        scrutinee: Box::new(Expr::Var(w)),
        arms: vec![
            Arm {
                pat: Pat::Ctor {
                    ctor,
                    fields: vec![Pat::Lit(Lit::Int(0))],
                },
                guard: None,
                body: Expr::Lit(Lit::Int(11)),
            },
            Arm {
                pat: Pat::Ctor {
                    ctor,
                    fields: vec![Pat::Bind(v)],
                },
                guard: None,
                body: Expr::Var(v),
            },
        ],
    };
    core.define(wrap_fn, vec![w], TypeId::INT, body);
    let ir = lower_and_verify(&core, wrap_fn);
    assert_eq!(
        eval_with_limit(&ir, &[EvalValue::Record(vec![EvalValue::Int(0)])], 1000).outcome,
        Outcome::Returned(EvalValue::Int(11))
    );
    assert_eq!(
        eval_with_limit(&ir, &[EvalValue::Record(vec![EvalValue::Int(5)])], 1000).outcome,
        Outcome::Returned(EvalValue::Int(5))
    );

    // Multi-variant nested constructor and literal patterns.
    let inner = core.add_enum(EnumDef {
        name: "Inner".into(),
        params: 0,
        variants: vec![
            VariantDef::positional("X", vec![TypeId::INT]),
            VariantDef::positional("Y", vec![TypeId::INT]),
        ],
        error: false,
        external: false,
    });
    let inner_ty = core.enum_type(inner, Vec::new());
    let outer = core.add_enum(EnumDef {
        name: "Outer".into(),
        params: 0,
        variants: vec![
            VariantDef::positional("A", vec![inner_ty]),
            VariantDef::unit("B"),
        ],
        error: false,
        external: false,
    });
    let outer_ty = core.enum_type(outer, Vec::new());
    let nested_fn = core.declare("nested_sum_match", false);
    let o = core.local("o", outer_ty);
    let nx = core.local("nx", TypeId::INT);
    let ny = core.local("ny", TypeId::INT);
    let outer_a = CtorRef {
        enum_id: outer,
        variant: 0,
    };
    let outer_b = CtorRef {
        enum_id: outer,
        variant: 1,
    };
    let inner_x = CtorRef {
        enum_id: inner,
        variant: 0,
    };
    let inner_y = CtorRef {
        enum_id: inner,
        variant: 1,
    };
    let body = Expr::Match {
        scrutinee: Box::new(Expr::Var(o)),
        arms: vec![
            Arm {
                pat: Pat::Ctor {
                    ctor: outer_a,
                    fields: vec![Pat::Ctor {
                        ctor: inner_x,
                        fields: vec![Pat::Lit(Lit::Int(0))],
                    }],
                },
                guard: None,
                body: Expr::Lit(Lit::Int(10)),
            },
            Arm {
                pat: Pat::Ctor {
                    ctor: outer_a,
                    fields: vec![Pat::Ctor {
                        ctor: inner_x,
                        fields: vec![Pat::Bind(nx)],
                    }],
                },
                guard: None,
                body: Expr::Var(nx),
            },
            Arm {
                pat: Pat::Ctor {
                    ctor: outer_a,
                    fields: vec![Pat::Ctor {
                        ctor: inner_y,
                        fields: vec![Pat::Bind(ny)],
                    }],
                },
                guard: None,
                body: Expr::Var(ny),
            },
            Arm {
                pat: Pat::Ctor {
                    ctor: outer_b,
                    fields: Vec::new(),
                },
                guard: None,
                body: Expr::Lit(Lit::Int(40)),
            },
            Arm {
                pat: Pat::Wild,
                guard: None,
                body: Expr::Lit(Lit::Int(99)),
            },
        ],
    };
    core.define(nested_fn, vec![o], TypeId::INT, body);
    let ir = lower_and_verify(&core, nested_fn);
    let value = |inner_variant: usize, n: i32| EvalValue::Sum {
        variant: 0,
        fields: vec![EvalValue::Sum {
            variant: inner_variant,
            fields: vec![EvalValue::Int(n)],
        }],
    };
    assert_eq!(
        eval_with_limit(&ir, &[value(0, 0)], 1000).outcome,
        Outcome::Returned(EvalValue::Int(10))
    );
    assert_eq!(
        eval_with_limit(&ir, &[value(0, 5)], 1000).outcome,
        Outcome::Returned(EvalValue::Int(5))
    );
    assert_eq!(
        eval_with_limit(&ir, &[value(1, 7)], 1000).outcome,
        Outcome::Returned(EvalValue::Int(7))
    );
    assert_eq!(
        eval_with_limit(
            &ir,
            &[EvalValue::Sum {
                variant: 1,
                fields: Vec::new()
            }],
            1000
        )
        .outcome,
        Outcome::Returned(EvalValue::Int(40))
    );

    // Nested list patterns are rejected with a structured error.
    let bad = core.declare("nested_list", false);
    let q = core.local("q", pair_ty);
    let body = Expr::Match {
        scrutinee: Box::new(Expr::Var(q)),
        arms: vec![Arm {
            pat: Pat::Tuple(vec![
                Pat::Bind(x),
                Pat::List {
                    elems: Vec::new(),
                    rest: None,
                },
            ]),
            guard: None,
            body: Expr::Lit(Lit::Int(0)),
        }],
    };
    core.define(bad, vec![q], TypeId::INT, body);
    let errors = lower_function(&core, bad).unwrap_err();
    assert_eq!(errors[0].kind, LowerErrorKind::UnsupportedFeature);
}

#[test]
fn repeated_array_extraction_from_aggregate_preserves_value_semantics() {
    let mut core = Module::new();
    let array_int = int_array_ty(&mut core);
    let holder_enum = core.add_enum(EnumDef {
        name: "Holder".into(),
        params: 0,
        variants: vec![VariantDef::positional("H", vec![array_int])],
        error: false,
        external: false,
    });
    let holder_ty = core.enum_type(holder_enum, Vec::new());
    let probe = core.declare("holder_probe", false);
    let r = core.local("r", holder_ty);
    let x = core.local("x", array_int);
    let y = core.local("y", array_int);
    let ignored = core.local("ignored", array_int);
    let ctor = CtorRef {
        enum_id: holder_enum,
        variant: 0,
    };
    let field = || Expr::Field {
        base: Box::new(Expr::Var(r)),
        ctor,
        index: 0,
    };
    let set = Expr::Builtin {
        op: Builtin::ArraySet,
        ty_args: vec![TypeId::INT],
        args: vec![
            Expr::Var(x),
            Expr::Lit(Lit::Int(0)),
            Expr::Lit(Lit::Int(99)),
        ],
    };
    let load = Expr::Builtin {
        op: Builtin::ArrayLoadUnchecked,
        ty_args: vec![TypeId::INT],
        args: vec![Expr::Var(y), Expr::Lit(Lit::Int(0))],
    };
    let body = Expr::Let {
        var: x,
        value: Box::new(field()),
        body: Box::new(Expr::Let {
            var: y,
            value: Box::new(field()),
            body: Box::new(Expr::Let {
                var: ignored,
                value: Box::new(set),
                body: Box::new(load),
            }),
        }),
    };
    core.define(probe, vec![r], TypeId::INT, body);
    let ir = lower_and_verify(&core, probe);
    let result = eval_with_limit(
        &ir,
        &[EvalValue::Record(vec![EvalValue::Array(vec![
            EvalValue::Int(0),
        ])])],
        1000,
    );
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert_eq!(result.counts.array_set_copy, 1);
    assert_eq!(result.counts.array_set_unique, 0);
}

#[test]
fn nested_array_copy_and_construction_preserve_value_semantics() {
    let mut core = Module::new();
    let array_int = int_array_ty(&mut core);
    let array_array = core.intern(emela_core::Type::Array(array_int));

    // Repeated extraction through an array of arrays.
    let probe = core.declare("nested_load_probe", false);
    let outer = core.local("outer", array_array);
    let x = core.local("x", array_int);
    let y = core.local("y", array_int);
    let ignored = core.local("ignored", array_int);
    let load_outer = || Expr::Builtin {
        op: Builtin::ArrayLoadUnchecked,
        ty_args: vec![array_int],
        args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(0))],
    };
    let body = Expr::Let {
        var: x,
        value: Box::new(load_outer()),
        body: Box::new(Expr::Let {
            var: y,
            value: Box::new(load_outer()),
            body: Box::new(Expr::Let {
                var: ignored,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArraySet,
                    ty_args: vec![TypeId::INT],
                    args: vec![
                        Expr::Var(x),
                        Expr::Lit(Lit::Int(0)),
                        Expr::Lit(Lit::Int(99)),
                    ],
                }),
                body: Box::new(Expr::Builtin {
                    op: Builtin::ArrayLoadUnchecked,
                    ty_args: vec![TypeId::INT],
                    args: vec![Expr::Var(y), Expr::Lit(Lit::Int(0))],
                }),
            }),
        }),
    };
    core.define(probe, vec![outer], TypeId::INT, body);
    let ir = lower_and_verify(&core, probe);
    assert_eq!(
        eval_with_limit(
            &ir,
            &[EvalValue::Array(vec![EvalValue::Array(vec![
                EvalValue::Int(0)
            ])])],
            1000
        )
        .outcome,
        Outcome::Returned(EvalValue::Int(0))
    );

    // Copying an array through Array.set retains its nested array elements.
    let copy_probe = core.declare("nested_copy_probe", false);
    let outer = core.local("outer", array_array);
    let replacement = core.local("replacement", array_int);
    let updated = core.local("updated", array_array);
    let x = core.local("x", array_int);
    let ignored = core.local("ignored", array_int);
    let body = Expr::Let {
        var: updated,
        value: Box::new(Expr::Builtin {
            op: Builtin::ArraySet,
            ty_args: vec![array_int],
            args: vec![
                Expr::Var(outer),
                Expr::Lit(Lit::Int(1)),
                Expr::Var(replacement),
            ],
        }),
        body: Box::new(Expr::Let {
            var: x,
            value: Box::new(Expr::Builtin {
                op: Builtin::ArrayLoadUnchecked,
                ty_args: vec![array_int],
                args: vec![Expr::Var(updated), Expr::Lit(Lit::Int(0))],
            }),
            body: Box::new(Expr::Let {
                var: ignored,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArraySet,
                    ty_args: vec![TypeId::INT],
                    args: vec![
                        Expr::Var(x),
                        Expr::Lit(Lit::Int(0)),
                        Expr::Lit(Lit::Int(99)),
                    ],
                }),
                body: Box::new(Expr::Builtin {
                    op: Builtin::ArrayLoadUnchecked,
                    ty_args: vec![TypeId::INT],
                    args: vec![
                        Expr::Builtin {
                            op: Builtin::ArrayLoadUnchecked,
                            ty_args: vec![array_int],
                            args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(0))],
                        },
                        Expr::Lit(Lit::Int(0)),
                    ],
                }),
            }),
        }),
    };
    core.define(copy_probe, vec![outer, replacement], TypeId::INT, body);
    let ir = lower_and_verify(&core, copy_probe);
    assert_eq!(
        eval_with_limit(
            &ir,
            &[
                EvalValue::Array(vec![
                    EvalValue::Array(vec![EvalValue::Int(0)]),
                    EvalValue::Array(vec![EvalValue::Int(1)]),
                ]),
                EvalValue::Array(vec![EvalValue::Int(7)]),
            ],
            1000
        )
        .outcome,
        Outcome::Returned(EvalValue::Int(0))
    );

    // Duplicating an array local through Array.from_list and Array.fill.
    let from_list = core.declare("from_list_duplicate", false);
    let inner = core.local("inner", array_int);
    let outer = core.local("outer", array_array);
    let x = core.local("x", array_int);
    let y = core.local("y", array_int);
    let ignored = core.local("ignored", array_int);
    let body = Expr::Let {
        var: inner,
        value: Box::new(Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![Expr::List {
                elem: TypeId::INT,
                elems: vec![Expr::Lit(Lit::Int(0))],
                tail: None,
            }],
        }),
        body: Box::new(Expr::Let {
            var: outer,
            value: Box::new(Expr::Builtin {
                op: Builtin::ArrayFromList,
                ty_args: vec![array_int],
                args: vec![Expr::List {
                    elem: array_int,
                    elems: vec![Expr::Var(inner), Expr::Var(inner)],
                    tail: None,
                }],
            }),
            body: Box::new(Expr::Let {
                var: x,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArrayLoadUnchecked,
                    ty_args: vec![array_int],
                    args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(0))],
                }),
                body: Box::new(Expr::Let {
                    var: y,
                    value: Box::new(Expr::Builtin {
                        op: Builtin::ArrayLoadUnchecked,
                        ty_args: vec![array_int],
                        args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(1))],
                    }),
                    body: Box::new(Expr::Let {
                        var: ignored,
                        value: Box::new(Expr::Builtin {
                            op: Builtin::ArraySet,
                            ty_args: vec![TypeId::INT],
                            args: vec![
                                Expr::Var(x),
                                Expr::Lit(Lit::Int(0)),
                                Expr::Lit(Lit::Int(99)),
                            ],
                        }),
                        body: Box::new(Expr::Builtin {
                            op: Builtin::ArrayLoadUnchecked,
                            ty_args: vec![TypeId::INT],
                            args: vec![Expr::Var(y), Expr::Lit(Lit::Int(0))],
                        }),
                    }),
                }),
            }),
        }),
    };
    core.define(from_list, vec![], TypeId::INT, body);
    let ir = lower_and_verify(&core, from_list);
    assert_eq!(
        eval_with_limit(&ir, &[], 1000).outcome,
        Outcome::Returned(EvalValue::Int(0))
    );

    let fill = core.declare("fill_duplicate", false);
    let inner = core.local("inner", array_int);
    let outer = core.local("outer", array_array);
    let x = core.local("x", array_int);
    let y = core.local("y", array_int);
    let ignored = core.local("ignored", array_int);
    let body = Expr::Let {
        var: inner,
        value: Box::new(Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![Expr::List {
                elem: TypeId::INT,
                elems: vec![Expr::Lit(Lit::Int(0))],
                tail: None,
            }],
        }),
        body: Box::new(Expr::Let {
            var: outer,
            value: Box::new(Expr::Builtin {
                op: Builtin::ArrayFill,
                ty_args: vec![array_int],
                args: vec![Expr::Var(inner), Expr::Lit(Lit::Int(2))],
            }),
            body: Box::new(Expr::Let {
                var: x,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArrayLoadUnchecked,
                    ty_args: vec![array_int],
                    args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(0))],
                }),
                body: Box::new(Expr::Let {
                    var: y,
                    value: Box::new(Expr::Builtin {
                        op: Builtin::ArrayLoadUnchecked,
                        ty_args: vec![array_int],
                        args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(1))],
                    }),
                    body: Box::new(Expr::Let {
                        var: ignored,
                        value: Box::new(Expr::Builtin {
                            op: Builtin::ArraySet,
                            ty_args: vec![TypeId::INT],
                            args: vec![
                                Expr::Var(x),
                                Expr::Lit(Lit::Int(0)),
                                Expr::Lit(Lit::Int(99)),
                            ],
                        }),
                        body: Box::new(Expr::Builtin {
                            op: Builtin::ArrayLoadUnchecked,
                            ty_args: vec![TypeId::INT],
                            args: vec![Expr::Var(y), Expr::Lit(Lit::Int(0))],
                        }),
                    }),
                }),
            }),
        }),
    };
    core.define(fill, vec![], TypeId::INT, body);
    let ir = lower_and_verify(&core, fill);
    assert_eq!(
        eval_with_limit(&ir, &[], 1000).outcome,
        Outcome::Returned(EvalValue::Int(0))
    );
}

#[test]
fn dynamic_panic_and_array_set_defects_keep_messages() {
    let mut core = Module::new();
    let panic_fn = core.declare("panic_msg", false);
    let s = core.local("s", TypeId::STRING);
    let body = Expr::Builtin {
        op: Builtin::Panic,
        ty_args: Vec::new(),
        args: vec![Expr::Var(s)],
    };
    core.define(panic_fn, vec![s], TypeId::INT, body);
    let ir = lower_and_verify(&core, panic_fn);
    let result = eval_with_limit(&ir, &[EvalValue::String("boom".to_owned())], 1000);
    match result.outcome {
        Outcome::Defect { kind, message, .. } => {
            assert_eq!(kind, DefectKind::Panic);
            assert_eq!(message.as_deref(), Some("boom"));
        }
        other => panic!("expected a Panic defect, got {other:?}"),
    }

    let literal_panic = core.declare("literal_panic", false);
    let body = Expr::Builtin {
        op: Builtin::Panic,
        ty_args: Vec::new(),
        args: vec![Expr::Lit(Lit::String("literal".into()))],
    };
    core.define(literal_panic, vec![], TypeId::INT, body);
    let ir = lower_and_verify(&core, literal_panic);
    match eval_with_limit(&ir, &[], 1000).outcome {
        Outcome::Defect { kind, message, .. } => {
            assert_eq!(kind, DefectKind::Panic);
            assert_eq!(message.as_deref(), Some("literal"));
        }
        other => panic!("expected a Panic defect, got {other:?}"),
    }

    let array_int = int_array_ty(&mut core);
    let set_fn = core.declare("set_at", false);
    let a = core.local("a", array_int);
    let i = core.local("i", TypeId::INT);
    let v = core.local("v", TypeId::INT);
    let body = Expr::Builtin {
        op: Builtin::ArraySet,
        ty_args: vec![TypeId::INT],
        args: vec![Expr::Var(a), Expr::Var(i), Expr::Var(v)],
    };
    core.define(set_fn, vec![a, i, v], array_int, body);
    let ir = lower_and_verify(&core, set_fn);
    let bad = eval_with_limit(
        &ir,
        &[
            EvalValue::Array(vec![EvalValue::Int(1), EvalValue::Int(2)]),
            EvalValue::Int(5),
            EvalValue::Int(9),
        ],
        1000,
    );
    match bad.outcome {
        Outcome::Defect { kind, message, .. } => {
            assert_eq!(kind, DefectKind::IndexOutOfBounds);
            assert_eq!(
                message.as_deref(),
                Some("Array.set was given position 5 in an array of size 2")
            );
        }
        other => panic!("expected IndexOutOfBounds, got {other:?}"),
    }
    let good = eval_with_limit(
        &ir,
        &[
            EvalValue::Array(vec![EvalValue::Int(1), EvalValue::Int(2)]),
            EvalValue::Int(1),
            EvalValue::Int(9),
        ],
        1000,
    );
    assert_eq!(
        good.outcome,
        Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(1), EvalValue::Int(9)]))
    );
}

#[test]
fn nested_nonrecursive_calls_are_not_recursion() {
    let mut core = Module::new();
    let inc = core.declare("inc", false);
    let x = core.local("x", TypeId::INT);
    let body = Expr::Binary {
        op: BinOp::Add,
        ty: OpTy::Int,
        lhs: Box::new(Expr::Var(x)),
        rhs: Box::new(Expr::Lit(Lit::Int(1))),
    };
    core.define(inc, vec![x], TypeId::INT, body);
    let caller = core.declare("caller", false);
    let inner = Expr::Call {
        callee: Callee::Direct {
            f: inc,
            ty_args: Vec::new(),
        },
        args: vec![Expr::Lit(Lit::Int(1))],
        fails: false,
        suspends: false,
    };
    let outer = Expr::Call {
        callee: Callee::Direct {
            f: inc,
            ty_args: Vec::new(),
        },
        args: vec![inner],
        fails: false,
        suspends: false,
    };
    core.define(caller, vec![], TypeId::INT, outer);
    let ir = lower_and_verify(&core, caller);
    assert_eq!(
        eval_with_limit(&ir, &[], 1000).outcome,
        Outcome::Returned(EvalValue::Int(3))
    );
}

fn lower_sqrt_case(
    flags: (bool, bool, bool),
    param_ty: TypeId,
    ret_ty: TypeId,
    bindings: Vec<ExternalBinding>,
) -> Result<emela_ir::Function, Vec<emela_ir::LowerError>> {
    let mut core = Module::new();
    let sqrt = core.declare("sqrt", false);
    let x = core.local("x", param_ty);
    core.define_external(sqrt, vec![x], ret_ty, External { bindings });
    core.functions[sqrt].fails = flags.0;
    core.functions[sqrt].suspends = flags.1;
    core.functions[sqrt].constant = flags.2;
    let caller = core.declare("caller", false);
    let body = Expr::Call {
        callee: Callee::Direct {
            f: sqrt,
            ty_args: Vec::new(),
        },
        args: vec![Expr::Lit(Lit::Float(4.0))],
        fails: false,
        suspends: false,
    };
    core.define(caller, vec![], TypeId::FLOAT, body);
    lower_function(&core, caller)
}

fn c_binding(symbol: &str) -> ExternalBinding {
    ExternalBinding {
        target: "c".into(),
        host: HostRef::Global(symbol.into()),
    }
}

#[test]
fn external_sqrt_requires_purity_signature_and_binding() {
    let ok = lower_sqrt_case(
        (false, false, false),
        TypeId::FLOAT,
        TypeId::FLOAT,
        vec![c_binding("sqrt")],
    )
    .unwrap();
    verify(&ok).unwrap();
    let out = eval_with_limit(&ok, &[], 1000);
    let Outcome::Returned(EvalValue::Float(value)) = out.outcome else {
        panic!("sqrt call did not return a Float");
    };
    assert_eq!(value.to_bits(), 2.0f64.to_bits());

    let ok_js = lower_sqrt_case(
        (false, false, false),
        TypeId::FLOAT,
        TypeId::FLOAT,
        vec![c_binding("Math.sqrt")],
    )
    .unwrap();
    verify(&ok_js).unwrap();
    let ok_wasm = lower_sqrt_case(
        (false, false, false),
        TypeId::FLOAT,
        TypeId::FLOAT,
        vec![ExternalBinding {
            target: "wasm".into(),
            host: HostRef::Import {
                module: HostModule::Named("env".into()),
                name: "sqrt".into(),
            },
        }],
    )
    .unwrap();
    verify(&ok_wasm).unwrap();

    for flags in [
        (true, false, false),
        (false, true, false),
        (false, false, true),
    ] {
        let errors = lower_sqrt_case(flags, TypeId::FLOAT, TypeId::FLOAT, vec![c_binding("sqrt")])
            .unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.kind == LowerErrorKind::UnsupportedFeature),
            "expected UnsupportedFeature for flags {flags:?}, got {errors:?}"
        );
    }
    for (param_ty, ret_ty) in [(TypeId::INT, TypeId::FLOAT), (TypeId::FLOAT, TypeId::INT)] {
        let errors = lower_sqrt_case(
            (false, false, false),
            param_ty,
            ret_ty,
            vec![c_binding("sqrt")],
        )
        .unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.kind == LowerErrorKind::TypeMismatch),
            "expected TypeMismatch for signature, got {errors:?}"
        );
    }
    for bindings in [
        vec![c_binding("sin")],
        vec![c_binding("evil.sqrt")],
        Vec::new(),
        vec![ExternalBinding {
            target: "wasm".into(),
            host: HostRef::Import {
                module: HostModule::Named("evil".into()),
                name: "sqrt".into(),
            },
        }],
    ] {
        let errors = lower_sqrt_case(
            (false, false, false),
            TypeId::FLOAT,
            TypeId::FLOAT,
            bindings,
        )
        .unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.kind == LowerErrorKind::UnsupportedFeature),
            "expected UnsupportedFeature for wrong binding, got {errors:?}"
        );
    }
}

#[test]
fn duplicated_aggregate_arrays_keep_independent_owners() {
    // Exact repeated-field-extraction probe with a single-variant enum (lowered to a record)
    // duplicated through Array.from_list and overwritten through Array.set.
    let mut core = Module::new();
    let array_int = int_array_ty(&mut core);
    let holder = core.add_enum(EnumDef {
        name: "Holder".into(),
        params: 0,
        variants: vec![VariantDef::positional("Holder", vec![array_int])],
        error: false,
        external: false,
    });
    let holder_ty = core.enum_type(holder, Vec::new());
    let holder_array = core.intern(emela_core::Type::Array(holder_ty));
    let holder_ctor = CtorRef {
        enum_id: holder,
        variant: 0,
    };
    let probe = core.declare("duplicated_holder", false);
    let a = core.local("a", array_int);
    let r = core.local("r", holder_ty);
    let outer = core.local("outer", holder_array);
    let x = core.local("x", array_int);
    let o1 = core.local("o1", holder_array);
    let o2 = core.local("o2", holder_array);
    let ignored = core.local("ignored", array_int);
    let list_int = |values: Vec<i32>| Expr::List {
        elem: TypeId::INT,
        elems: values.into_iter().map(|n| Expr::Lit(Lit::Int(n))).collect(),
        tail: None,
    };
    let holder_of_ints = |values: Vec<i32>| Expr::Ctor {
        ctor: holder_ctor,
        ty_args: Vec::new(),
        args: vec![Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![list_int(values)],
        }],
    };
    let outer_load = |base: Expr| Expr::Builtin {
        op: Builtin::ArrayLoadUnchecked,
        ty_args: vec![holder_ty],
        args: vec![base, Expr::Lit(Lit::Int(0))],
    };
    let body = Expr::Let {
        var: a,
        value: Box::new(Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![list_int(vec![0])],
        }),
        body: Box::new(Expr::Let {
            var: r,
            value: Box::new(Expr::Ctor {
                ctor: holder_ctor,
                ty_args: Vec::new(),
                args: vec![Expr::Var(a)],
            }),
            body: Box::new(Expr::Let {
                var: outer,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArrayFromList,
                    ty_args: vec![holder_ty],
                    args: vec![Expr::List {
                        elem: holder_ty,
                        elems: vec![Expr::Var(r), Expr::Var(r), Expr::Var(r)],
                        tail: None,
                    }],
                }),
                body: Box::new(Expr::Let {
                    var: x,
                    value: Box::new(Expr::Field {
                        base: Box::new(outer_load(Expr::Var(outer))),
                        ctor: holder_ctor,
                        index: 0,
                    }),
                    body: Box::new(Expr::Let {
                        var: o1,
                        value: Box::new(Expr::Builtin {
                            op: Builtin::ArraySet,
                            ty_args: vec![holder_ty],
                            args: vec![
                                Expr::Var(outer),
                                Expr::Lit(Lit::Int(1)),
                                holder_of_ints(vec![5]),
                            ],
                        }),
                        body: Box::new(Expr::Let {
                            var: o2,
                            value: Box::new(Expr::Builtin {
                                op: Builtin::ArraySet,
                                ty_args: vec![holder_ty],
                                args: vec![
                                    Expr::Var(o1),
                                    Expr::Lit(Lit::Int(2)),
                                    holder_of_ints(vec![6]),
                                ],
                            }),
                            body: Box::new(Expr::Let {
                                var: ignored,
                                value: Box::new(Expr::Builtin {
                                    op: Builtin::ArraySet,
                                    ty_args: vec![TypeId::INT],
                                    args: vec![
                                        Expr::Var(x),
                                        Expr::Lit(Lit::Int(0)),
                                        Expr::Lit(Lit::Int(99)),
                                    ],
                                }),
                                body: Box::new(Expr::Builtin {
                                    op: Builtin::ArrayLoadUnchecked,
                                    ty_args: vec![TypeId::INT],
                                    args: vec![
                                        Expr::Field {
                                            base: Box::new(outer_load(Expr::Var(o2))),
                                            ctor: holder_ctor,
                                            index: 0,
                                        },
                                        Expr::Lit(Lit::Int(0)),
                                    ],
                                }),
                            }),
                        }),
                    }),
                }),
            }),
        }),
    };
    core.define(probe, vec![], TypeId::INT, body);
    let ir = lower_and_verify(&core, probe);
    let result = eval_with_limit(&ir, &[], 2000);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert!(
        result.counts.array_set_copy > 0,
        "extracted shared array must take the copy arm: {}",
        result.counts.summary()
    );

    // Multi-variant sum containing an array, duplicated through Array.fill and overwritten
    // through Array.set.
    let maybe = core.add_enum(EnumDef {
        name: "MaybeArray".into(),
        params: 0,
        variants: vec![
            VariantDef::positional("Wrap", vec![array_int]),
            VariantDef::unit("Empty"),
        ],
        error: false,
        external: false,
    });
    let maybe_ty = core.enum_type(maybe, Vec::new());
    let maybe_array = core.intern(emela_core::Type::Array(maybe_ty));
    let wrap_ctor = CtorRef {
        enum_id: maybe,
        variant: 0,
    };
    let sum_probe = core.declare("duplicated_sum", false);
    let a = core.local("a", array_int);
    let s = core.local("s", maybe_ty);
    let outer = core.local("outer", maybe_array);
    let x = core.local("x", array_int);
    let o1 = core.local("o1", maybe_array);
    let o2 = core.local("o2", maybe_array);
    let ignored = core.local("ignored", array_int);
    let wrap_ints = |values: Vec<i32>| Expr::Ctor {
        ctor: wrap_ctor,
        ty_args: Vec::new(),
        args: vec![Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![list_int(values)],
        }],
    };
    let sum_load = |base: Expr, index: i32| Expr::Builtin {
        op: Builtin::ArrayLoadUnchecked,
        ty_args: vec![maybe_ty],
        args: vec![base, Expr::Lit(Lit::Int(index))],
    };
    let body = Expr::Let {
        var: a,
        value: Box::new(Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![list_int(vec![0])],
        }),
        body: Box::new(Expr::Let {
            var: s,
            value: Box::new(Expr::Ctor {
                ctor: wrap_ctor,
                ty_args: Vec::new(),
                args: vec![Expr::Var(a)],
            }),
            body: Box::new(Expr::Let {
                var: outer,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArrayFill,
                    ty_args: vec![maybe_ty],
                    args: vec![Expr::Var(s), Expr::Lit(Lit::Int(3))],
                }),
                body: Box::new(Expr::Let {
                    var: x,
                    value: Box::new(Expr::Field {
                        base: Box::new(sum_load(Expr::Var(outer), 0)),
                        ctor: wrap_ctor,
                        index: 0,
                    }),
                    body: Box::new(Expr::Let {
                        var: o1,
                        value: Box::new(Expr::Builtin {
                            op: Builtin::ArraySet,
                            ty_args: vec![maybe_ty],
                            args: vec![
                                Expr::Var(outer),
                                Expr::Lit(Lit::Int(1)),
                                wrap_ints(vec![5]),
                            ],
                        }),
                        body: Box::new(Expr::Let {
                            var: o2,
                            value: Box::new(Expr::Builtin {
                                op: Builtin::ArraySet,
                                ty_args: vec![maybe_ty],
                                args: vec![
                                    Expr::Var(o1),
                                    Expr::Lit(Lit::Int(2)),
                                    wrap_ints(vec![6]),
                                ],
                            }),
                            body: Box::new(Expr::Let {
                                var: ignored,
                                value: Box::new(Expr::Builtin {
                                    op: Builtin::ArraySet,
                                    ty_args: vec![TypeId::INT],
                                    args: vec![
                                        Expr::Var(x),
                                        Expr::Lit(Lit::Int(0)),
                                        Expr::Lit(Lit::Int(99)),
                                    ],
                                }),
                                body: Box::new(Expr::Builtin {
                                    op: Builtin::ArrayLoadUnchecked,
                                    ty_args: vec![TypeId::INT],
                                    args: vec![
                                        Expr::Field {
                                            base: Box::new(sum_load(Expr::Var(o2), 0)),
                                            ctor: wrap_ctor,
                                            index: 0,
                                        },
                                        Expr::Lit(Lit::Int(0)),
                                    ],
                                }),
                            }),
                        }),
                    }),
                }),
            }),
        }),
    };
    core.define(sum_probe, vec![], TypeId::INT, body);
    let ir = lower_and_verify(&core, sum_probe);
    let result = eval_with_limit(&ir, &[], 2000);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert!(result.counts.array_set_copy > 0);

    // Tuple containing an array, duplicated through Array.from_list and Array.set, with slot
    // overwrites releasing old references.
    let pair_ty = core.tuple(vec![array_int, TypeId::INT]);
    let pair_array = core.intern(emela_core::Type::Array(pair_ty));
    let tuple_probe = core.declare("duplicated_tuple", false);
    let a = core.local("a", array_int);
    let pair = core.local("pair", pair_ty);
    let outer = core.local("outer", pair_array);
    let x = core.local("x", array_int);
    let o1 = core.local("o1", pair_array);
    let o2 = core.local("o2", pair_array);
    let o3 = core.local("o3", pair_array);
    let ignored = core.local("ignored", array_int);
    let final_arr = core.local("final_arr", array_int);
    let tuple_load = |base: Expr, index: i32| Expr::Builtin {
        op: Builtin::ArrayLoadUnchecked,
        ty_args: vec![pair_ty],
        args: vec![base, Expr::Lit(Lit::Int(index))],
    };
    let bind_first = |scrutinee: Expr, var: emela_core::Local, body: Expr| Expr::Match {
        scrutinee: Box::new(scrutinee),
        arms: vec![Arm {
            pat: Pat::Tuple(vec![Pat::Bind(var), Pat::Wild]),
            guard: None,
            body,
        }],
    };
    let new_pair = |n: i32| {
        Expr::Tuple(vec![
            Expr::Builtin {
                op: Builtin::ArrayFromList,
                ty_args: vec![TypeId::INT],
                args: vec![list_int(vec![n])],
            },
            Expr::Lit(Lit::Int(7)),
        ])
    };
    let body = Expr::Let {
        var: a,
        value: Box::new(Expr::Builtin {
            op: Builtin::ArrayFromList,
            ty_args: vec![TypeId::INT],
            args: vec![list_int(vec![0])],
        }),
        body: Box::new(Expr::Let {
            var: pair,
            value: Box::new(Expr::Tuple(vec![Expr::Var(a), Expr::Lit(Lit::Int(7))])),
            body: Box::new(Expr::Let {
                var: outer,
                value: Box::new(Expr::Builtin {
                    op: Builtin::ArrayFromList,
                    ty_args: vec![pair_ty],
                    args: vec![Expr::List {
                        elem: pair_ty,
                        elems: vec![Expr::Var(pair), Expr::Var(pair), Expr::Var(pair)],
                        tail: None,
                    }],
                }),
                body: Box::new(Expr::Let {
                    var: x,
                    value: Box::new(bind_first(tuple_load(Expr::Var(outer), 0), x, Expr::Var(x))),
                    body: Box::new(Expr::Let {
                        var: o1,
                        value: Box::new(Expr::Builtin {
                            op: Builtin::ArraySet,
                            ty_args: vec![pair_ty],
                            args: vec![Expr::Var(outer), Expr::Lit(Lit::Int(1)), Expr::Var(pair)],
                        }),
                        body: Box::new(Expr::Let {
                            var: o2,
                            value: Box::new(Expr::Builtin {
                                op: Builtin::ArraySet,
                                ty_args: vec![pair_ty],
                                args: vec![Expr::Var(o1), Expr::Lit(Lit::Int(1)), new_pair(5)],
                            }),
                            body: Box::new(Expr::Let {
                                var: o3,
                                value: Box::new(Expr::Builtin {
                                    op: Builtin::ArraySet,
                                    ty_args: vec![pair_ty],
                                    args: vec![Expr::Var(o2), Expr::Lit(Lit::Int(2)), new_pair(6)],
                                }),
                                body: Box::new(Expr::Let {
                                    var: ignored,
                                    value: Box::new(Expr::Builtin {
                                        op: Builtin::ArraySet,
                                        ty_args: vec![TypeId::INT],
                                        args: vec![
                                            Expr::Var(x),
                                            Expr::Lit(Lit::Int(0)),
                                            Expr::Lit(Lit::Int(99)),
                                        ],
                                    }),
                                    body: Box::new(bind_first(
                                        tuple_load(Expr::Var(o3), 0),
                                        final_arr,
                                        Expr::Builtin {
                                            op: Builtin::ArrayLoadUnchecked,
                                            ty_args: vec![TypeId::INT],
                                            args: vec![
                                                Expr::Var(final_arr),
                                                Expr::Lit(Lit::Int(0)),
                                            ],
                                        },
                                    )),
                                }),
                            }),
                        }),
                    }),
                }),
            }),
        }),
    };
    core.define(tuple_probe, vec![], TypeId::INT, body);
    let ir = lower_and_verify(&core, tuple_probe);
    let result = eval_with_limit(&ir, &[], 2000);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert!(result.counts.array_set_copy > 0);
}

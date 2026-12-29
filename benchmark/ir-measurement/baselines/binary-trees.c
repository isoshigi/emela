/*
 * Hand-written C baseline for the binary-trees hot loops.
 *
 * Observable-semantics contract (see benchmark/ir-measurement/emela_vs_c.py):
 *  - The program prints the same checks and drops each temporary tree at the
 *    same scope end as the Emela program. Freeing a node immediately instead of
 *    using the Emela runtime's pooled blocks changes memory strategy, not
 *    observable output; the plan allows memory release time to differ for
 *    pure data (no `with` or finalizer here).
 *  - `build` and `check` recurse to depth max+1; no bounds test or ownership
 *    check exists in this workload. `malloc`/`free` are the C baseline's
 *    representation choice (Emela uses the runtime pool and RC drops).
 *  - Invalid arguments match Emela's `Int.parse`/panic path: stderr
 *    `defect: the size is not a number`, empty stdout, exit 101.
 */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

static int parse_emela_int(const char *s, int *out) {
  if (s == NULL) return 0;
  const char *p = s;
  int neg = 0;
  if (*p == '+' || *p == '-') {
    neg = (*p == '-');
    p++;
  }
  if (*p < '0' || *p > '9') return 0;
  long long value = 0;
  while (*p != '\0') {
    if (*p < '0' || *p > '9') return 0;
    value = value * 10 + (*p - '0');
    if (value > 2147483648LL) return 0;
    p++;
  }
  if (neg) {
    if (value > 2147483648LL) return 0;
    *out = (int)(-value);
  } else {
    if (value > INT_MAX) return 0;
    *out = (int)value;
  }
  return 1;
}

static int size_arg(int argc, char **argv) {
  if (argc <= 1) return 10;
  int n = 0;
  if (!parse_emela_int(argv[1], &n)) {
    fprintf(stderr, "defect: the size is not a number\n");
    exit(101);
  }
  return n;
}

typedef struct node { struct node *left, *right; } node;

static node *build(int depth) {
  node *t = malloc(sizeof(node));
  if (t == NULL) abort();
  t->left = depth > 0 ? build(depth - 1) : NULL;
  t->right = depth > 0 ? build(depth - 1) : NULL;
  return t;
}

static int check(const node *t) { return t == NULL ? 0 : 1 + check(t->left) + check(t->right); }

static void drop(node *t) {
  if (t == NULL) return;
  drop(t->left);
  drop(t->right);
  free(t);
}

static int sum_checks(int count, int depth) {
  int sum = 0;
  for (int i = 0; i < count; i++) {
    node *t = build(depth);
    sum += check(t);
    drop(t);
  }
  return sum;
}

int main(int argc, char **argv) {
  int max = size_arg(argc, argv);
  node *stretch = build(max + 1);
  printf("%d\n", check(stretch));
  drop(stretch);
  node *kept = build(max);
  for (int depth = 4; depth <= max; depth += 2) {
    int count = 1 << (max - depth + 4);
    int sum = sum_checks(count, depth);
    printf("%d %d %d\n", count, depth, sum);
  }
  printf("%d\n", check(kept));
  drop(kept);
  return 0;
}

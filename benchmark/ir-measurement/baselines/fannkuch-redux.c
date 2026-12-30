/*
 * Hand-written C baseline for the fannkuch-redux hot loops.
 *
 * Observable-semantics contract (see benchmark/ir-measurement/emela_vs_c.py):
 *  - The arrays `perm`, `perm1` and `count` are uniquely owned for the whole
 *    run, so mutation in place has the same observable result as Emela's
 *    `Array.set`: no aliasing copy is observable. The ownership proof is the
 *    single allocation below and the absence of any other reference.
 *  - `flip(perm, lo, hi)` gets `0 <= lo < hi < n` because `k = perm[0]` is a
 *    permutation value in [0, n-1] and each step increases `lo` and decreases
 *    `hi`. The per-access bounds tests of Emela's `at`/`Array.set` are therefore
 *    proved redundant by the hand-written baseline, not removed unsafely.
 *  - `next_state` is the hot loop of Emela's `next`: it rotates the prefix
 *    `[0, r]`, decrements `count[r]`, and continues with `r + 1` while the
 *    counter reaches zero, returning `0` for Done and `1` for Next. `main`
 *    calls it instead of keeping that loop inline.
 *  - Argument parsing matches `Int.parse` plus the program's panic message:
 *    an invalid or out-of-range argument prints
 *    `defect: the size is not a number` to stderr and exits 101 with empty
 *    stdout, like the Emela program. Valid n < 1 reproduces the Emela
 *    `Array.set` defect at position n - 1 on the empty array.
 *  - There is no floating-point work in this workload.
 */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

/* Int.parse: optional + or -, decimal digits only, no whitespace, i32 range. */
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
  if (argc <= 1) return 7;
  int n = 0;
  if (!parse_emela_int(argv[1], &n)) {
    fprintf(stderr, "defect: the size is not a number\n");
    exit(101);
  }
  return n;
}

static void flip(int *perm, int lo, int hi) {
  while (lo < hi) {
    int t = perm[lo];
    perm[lo] = perm[hi];
    perm[hi] = t;
    lo++;
    hi--;
  }
}

/* Moves the elements from i+1 down to i up to r; bounds follow from r < n. */
static void shift(int *perm, int i, int r) {
  while (i < r) {
    perm[i] = perm[i + 1];
    i++;
  }
}

static int count_flips(int *perm) {
  int flips = 0;
  while (perm[0] != 0) {
    flip(perm, 0, perm[0]);
    flips++;
  }
  return flips;
}

/* Emela `next`: one step of the permutation generator; returns 0 for Done. */
static int next_state(int *perm, int *count, int *r_io, int n) {
  int r = *r_io;
  for (;;) {
    if (r == n) return 0;
    int first = perm[0];
    shift(perm, 0, r);
    perm[r] = first;
    int c = --count[r];
    if (c > 0) {
      *r_io = r;
      return 1;
    }
    r++;
  }
}

int main(int argc, char **argv) {
  int n = size_arg(argc, argv);
  if (n < 1) {
    fprintf(stderr, "defect: Array.set was given position %d in an array of size 0\n", n - 1);
    return 101;
  }
  int *perm = malloc(sizeof(int) * (size_t)n);
  int *perm1 = malloc(sizeof(int) * (size_t)n);
  int *count = malloc(sizeof(int) * (size_t)n);
  if (perm == NULL || perm1 == NULL || count == NULL) return 1;
  int max = 0, sum = 0, index = 0, r = n;
  for (int i = 0; i < n; i++) {
    perm1[i] = i;
    count[i] = 0;
  }
  for (;;) {
    for (; r != 1; r--) count[r - 1] = r;
    for (int i = 0; i < n; i++) perm[i] = perm1[i];
    int flips = count_flips(perm);
    if (flips > max) max = flips;
    sum += index % 2 == 0 ? flips : -flips;
    if (!next_state(perm1, count, &r, n)) {
      printf("%d\n%d\n", sum, max);
      free(perm);
      free(perm1);
      free(count);
      return 0;
    }
    index++;
  }
}

/*
 * Hand-written C baseline for the n-body hot loops.
 *
 * Observable-semantics contract (see benchmark/ir-measurement/emela_vs_c.py):
 *  - Compiled with `-ffp-contract=off` (same flags as the Emela native target)
 *    and with the arithmetic order of the Emela program for `energy`,
 *    `velocities`/attract and `positions`. The harness checks equal printed
 *    rounded output, not raw Float bit patterns; bit-exactness is not claimed
 *    by this harness beyond the shared flags and operation order.
 *  - The `bodies` array is uniquely owned by the benchmark loop, so updating
 *    the fixed-size array in place is observably the same as Emela's
 *    `Array.set`; the hand-written baseline has proved no aliasing reference
 *    escapes. Loop bounds are exactly the array length (5 bodies), so bounds
 *    tests are proved redundant.
 *  - `sqrt` is the same external function (`@external(c, "sqrt")`) and is
 *    called with the same arguments.
 *  - Invalid arguments match Emela's `Int.parse`/panic path: stderr
 *    `defect: the size is not a number`, empty stdout, exit 101.
 *  - Memory release time is not observable here (no `with` or finalizer).
 */
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define PI 3.141592653589793
#define SOLAR_MASS (4.0 * PI * PI)
#define DAYS 365.24
#define N 5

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
  if (argc <= 1) return 1000;
  int n = 0;
  if (!parse_emela_int(argv[1], &n)) {
    fprintf(stderr, "defect: the size is not a number\n");
    exit(101);
  }
  return n;
}

typedef struct { double x, y, z, vx, vy, vz, mass; } body;

static body bodies[N] = {
  {0, 0, 0, 0, 0, 0, SOLAR_MASS},
  {4.84143144246472090, -1.16032004402742839, -0.103622044471123109,
   0.00166007664274403694 * DAYS, 0.00769901118419740425 * DAYS, -0.0000690460016972063023 * DAYS,
   0.000954791938424326609 * SOLAR_MASS},
  {8.34336671824457987, 4.12479856412430479, -0.403523417114321381,
   -0.00276742510726241190 * DAYS, 0.00499852801234917238 * DAYS, 0.0000230417297573763929 * DAYS,
   0.000285885980666130812 * SOLAR_MASS},
  {12.8943695621391310, -15.1111514016986312, -0.223307578892655734,
   0.00296460137564761618 * DAYS, 0.00237847173959480950 * DAYS, -0.0000296589568540237556 * DAYS,
   0.0000436624404335156298 * SOLAR_MASS},
  {15.3796971148509165, -25.9193146099879641, 0.179258772950371181,
   0.00268067772490389322 * DAYS, 0.00162824170038242295 * DAYS, -0.0000951592254519715870 * DAYS,
   0.0000515138902046611451 * SOLAR_MASS},
};

static void offset_momentum(void) {
  double px = 0, py = 0, pz = 0;
  for (int i = 0; i < N; i++) {
    px += bodies[i].vx * bodies[i].mass;
    py += bodies[i].vy * bodies[i].mass;
    pz += bodies[i].vz * bodies[i].mass;
  }
  bodies[0].vx = -px / SOLAR_MASS;
  bodies[0].vy = -py / SOLAR_MASS;
  bodies[0].vz = -pz / SOLAR_MASS;
}

static double energy(void) {
  double e = 0;
  for (int i = 0; i < N; i++) {
    body *a = &bodies[i];
    e += 0.5 * a->mass * (a->vx * a->vx + a->vy * a->vy + a->vz * a->vz);
    for (int j = i + 1; j < N; j++) {
      body *b = &bodies[j];
      double dx = a->x - b->x, dy = a->y - b->y, dz = a->z - b->z;
      e -= a->mass * b->mass / sqrt(dx * dx + dy * dy + dz * dz);
    }
  }
  return e;
}

static void velocities(double dt) {
  for (int i = 0; i < N; i++) {
    body *a = &bodies[i];
    for (int j = i + 1; j < N; j++) {
      body *b = &bodies[j];
      double dx = a->x - b->x, dy = a->y - b->y, dz = a->z - b->z;
      double d2 = dx * dx + dy * dy + dz * dz;
      double mag = dt / (d2 * sqrt(d2));
      double am = a->mass * mag, bm = b->mass * mag;
      double bvx = b->vx + dx * am, bvy = b->vy + dy * am, bvz = b->vz + dz * am;
      double avx = a->vx - dx * bm, avy = a->vy - dy * bm, avz = a->vz - dz * bm;
      b->vx = bvx;
      b->vy = bvy;
      b->vz = bvz;
      a->vx = avx;
      a->vy = avy;
      a->vz = avz;
    }
  }
}

static void positions(double dt) {
  for (int i = 0; i < N; i++) {
    body *a = &bodies[i];
    a->x += dt * a->vx;
    a->y += dt * a->vy;
    a->z += dt * a->vz;
  }
}

int main(int argc, char **argv) {
  int n = size_arg(argc, argv);
  offset_momentum();
  printf("%.0f\n", round(energy() * 1e9));
  for (int i = 0; i < n; i++) {
    velocities(0.01);
    positions(0.01);
  }
  printf("%.0f\n", round(energy() * 1e9));
  return 0;
}

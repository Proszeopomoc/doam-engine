"""Exact checks for SCHANUEL_LOW_DESCENT.md (New Hard order-6).

u(n) = n + S(n),  S(n) = 2 Re(34 a^n + (4+i) b^n),  a = 8+i, b = -4+7i.
E(c,d,m) = m + 65^c * S(m+d)   (S at negative index is an exact rational).

Checks, all in exact integer / Fraction arithmetic:
 1. Frobenius step:  E(c,d,P+m) == E(c',d',m) mod P, with
    (c',d') = (c,d+1) for P = 1 mod 4 and (c+1,d-1) for P = 3 mod 4.
 2. Base grid: no zero of E(c,d,m) for c <= C, |d| <= D, 0 <= m < M.
 3. Phase 2 step: Z(m,c,P+j) == Z(m,c',j') mod P with Z(m,c,k) = m + 65^c S(k).
 4. Empirical window test: for random m, the window [m - floor(m^(1/4)), m]
    contains a prime P not in {2,5,13} with P not dividing a nonzero
    value E(c',d',m-P) (P-adic valuation of the numerator is 0), and the
    analogous phase-2 test on the exponent. Evidence only, not a proof.
Writes a JSON report with exclusive creation (never overwrites).
"""
from fractions import Fraction
import argparse, json, random, time
from sympy import isprime, prevprime

A, B = (8, 1), (-4, 7)
CA, CB = (8, -1), (-4, -7)          # conjugates; a^-1 = conj(a)/65


def mul(x, y):
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def pw(z, n):
    r, x = (1, 0), z
    while n:
        if n & 1:
            r = mul(r, x)
        x = mul(x, x)
        n >>= 1
    return r


def S(k):
    if k >= 0:
        return 2*(34*pw(A, k)[0] + mul((4, 1), pw(B, k))[0])
    h = -k
    return Fraction(2*(34*pw(CA, h)[0] + mul((4, 1), pw(CB, h))[0]), 65**h)


def E(c, d, m):
    return m + 65**c * S(m + d)


def step(c, d, P):
    return (c, d+1) if P % 4 == 1 else (c+1, d-1)


def check_step(primes, pairs, mrange):
    count = 0
    for c, d in pairs:
        for P in primes:
            for m in mrange:
                v = E(c, d, P + m) - E(*step(c, d, P), m)
                assert Fraction(v).denominator == 1 and v % P == 0, (c, d, P, m)
                count += 1
    return count


def good_prime(c, d, m):
    lo = m - int(m ** 0.25)
    P, tried = m + 1, 0
    while True:
        P = prevprime(P)
        if P <= lo:
            return None, tried
        if P in (2, 5, 13):
            continue
        tried += 1
        v = Fraction(E(*step(c, d, P), m - P))
        if v == 0 or v.numerator % P != 0:
            return P, tried


def Z(m, c, k):
    return m + 65**c * S(k)


def good_prime_exponent(m, c, k):
    """Phase 2: m small and fixed, reduce the exponent k only (P > m)."""
    lo = k - int(k ** 0.25)
    P, tried = k + 1, 0
    while True:
        P = prevprime(P)
        if P <= lo:
            return None, tried
        if P in (2, 5, 13):
            continue
        tried += 1
        j = k - P
        v = Fraction(Z(m, c, j + 1) if P % 4 == 1 else Z(m, c + 1, j - 1))
        if v == 0 or v.numerator % P != 0:
            return P, tried


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--output", default="schanuel_low_descent_report.json")
    a = ap.parse_args()
    t0 = time.time()
    assert [n + S(n) for n in range(6)] == [76, 499, 4134, 37393, 228720, 1799543]
    primes = [p for p in range(3, 120) if isprime(p) and p not in (5, 13)]
    pairs = [(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (0, 2), (3, -1)]
    steps = check_step(primes, pairs, range(8, 24))
    zeros = [(c, d, m) for c in range(9) for d in range(-8, 9)
             for m in range(1500) if E(c, d, m) == 0]
    rnd = random.Random(a.seed)
    fails, worst = 0, 0
    for _ in range(a.trials):
        m = rnd.randrange(10**6, 10**12)
        c, d = rnd.randrange(0, 4), rnd.randrange(-3, 4)
        P, tried = good_prime(c, d, m)
        if P is None:
            fails += 1
        else:
            worst = max(worst, tried)
    fails2, worst2 = 0, 0
    for _ in range(a.trials):
        m, c = rnd.randrange(0, 10**4), rnd.randrange(0, 3)
        k = rnd.randrange(10**6, 10**12)
        P, tried = good_prime_exponent(m, c, k)
        if P is None:
            fails2 += 1
        else:
            worst2 = max(worst2, tried)
    # phase-2 step congruence: Z(m,c,P+j) == Z(m,c',j') mod P (numerators)
    for P in primes:
        for m in range(0, 40, 7):
            for c in range(3):
                for j in range(-3, 15):
                    t = Z(m, c, j + 1) if P % 4 == 1 else Z(m, c + 1, j - 1)
                    v = Fraction(Z(m, c, P + j) - t)
                    assert v.numerator % P == 0, (P, m, c, j)
                    steps += 1
    rep = {"step_congruences_checked": steps, "base_grid": "c<=8,|d|<=8,0<=m<1500",
           "base_grid_zeros": zeros, "window_trials": a.trials, "seed": a.seed,
           "window_fails": fails, "max_primes_tried": worst,
           "phase2_window_fails": fails2, "phase2_max_primes_tried": worst2,
           "seconds": round(time.time() - t0, 3)}
    with open(a.output, "x") as f:
        json.dump(rep, f, indent=2)
    print(json.dumps(rep, indent=2))


if __name__ == "__main__":
    main()

"""Baker's explicit abc conjecture applied to the New Hard zero triple.

See BAKER_EXPLICIT_ABC.md. Exact integer checks of the triple
(CONDITIONAL_UPPER.md) for even n, then high-precision (mpmath) log
inequalities. Writes a JSON report with exclusive creation.
"""
import argparse, json, time
from mpmath import mp, mpf, log, e, sqrt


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


def u(n):
    return n + 2*(34*pw((8, 1), n)[0] + mul((4, 1), pw((-4, 7), n))[0])


def triple_checks(nmax):
    """For even n: Db=34(8+i)^n+(4-i)(4+7i)^n, u(n)=n+2Re(Db),
    |Db|^2=13^n N(D), 841*5^n<=N(D)<=1521*5^n, |Im Db|<=39*65^(n/2)."""
    count = 0
    for n in range(2, nmax + 1, 2):
        a = pw((2, -1), n)
        t = mul((4, -1), (a[0], -a[1]))
        D = (34*a[0] + t[0], 34*a[1] + t[1])                        # 34a+(4-i)conj(a)
        b = pw((3, 2), n)
        Db = mul(D, b)
        ref = (34*pw((8, 1), n)[0] + mul((4, -1), pw((4, 7), n))[0],
               34*pw((8, 1), n)[1] + mul((4, -1), pw((4, 7), n))[1])
        assert Db == ref, n
        assert u(n) == n + 2*Db[0], n
        ND = D[0]**2 + D[1]**2
        assert Db[0]**2 + Db[1]**2 == 13**n * ND
        assert 841*5**n <= ND <= 1521*5**n, n
        assert 39**2 * 65**n >= Db[1]**2, n
        count += 1
    return count


def logs(k, lnk):
    lnc = log(841) + 2*k*log(65) - 2*lnk                 # c' >= 841*65^n/k^2
    L = log(771147) + lnk + k*log(65) + 2*k*log(5)       # N <= 771147 k 65^k 5^n
    return lnc, L


def baker_gap(k, lnk):
    """ln c' - ln((6/5) N (lnN)^w / w!) with w <= 1.3841 lnN/lnlnN (Robin)
    and (lnN)^w/w! <= (e lnN/w)^w, increasing in w for w < lnN."""
    lnc, L = logs(k, lnk)
    w = mpf('1.3841')*L/log(L)
    return lnc - (log(mpf(6)/5) + L + w*log(e*L/w)), w*log(e*L/w)/L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmax", type=int, default=400)
    ap.add_argument("--output", default="baker_explicit_abc_report.json")
    a = ap.parse_args()
    mp.dps = 60
    t0 = time.time()
    checked = triple_checks(a.nmax)
    # threshold for Baker's explicit form: smallest x with gap>0 at k=2^x
    lo, hi = mpf(10), mpf(200)
    f = lambda x: baker_gap(mpf(2)**x, x*log(2))[0]
    for _ in range(90):
        mid = (lo + hi)/2
        lo, hi = (lo, mid) if f(mid) > 0 else (mid, hi)
    grid_ok = all(f(mpf(x)) > 0 for x in range(int(hi) + 1, 40000, 37))
    gap_lb, frac_lb = baker_gap(mpf(2)**37766, 37766*log(2))
    # weaker hypothesis abc(eps,K): c <= K N^(1+eps). Ceiling for eps:
    eps_ceiling = 2*log(65)/(log(65) + 2*log(5)) - 1
    weak = {}
    k = mpf(2)**37766
    lnk = 37766*log(2)
    for eps in ("0.05", "0.1", "0.12"):
        lnc, L = logs(k, lnk)
        weak[eps] = mp.nstr(lnc - (1 + mpf(eps))*L, 12)   # allowed ln K below this
    rep = {
        "triple_exact_checks_even_n": checked, "nmax": a.nmax,
        "baker_threshold_k_log2": mp.nstr(hi, 8),
        "baker_threshold_n_log2": mp.nstr(hi + 1, 8),
        "baker_gap_positive_on_grid_up_to_k_2^40000": grid_ok,
        "at_lower_bound_k_2^37766": {"ln_gap": mp.nstr(gap_lb, 10),
                                     "omega_term_over_lnN": mp.nstr(frac_lb, 8)},
        "eps_ceiling": mp.nstr(eps_ceiling, 12),
        "abc_eps_K_allowed_lnK_at_lower_bound": weak,
        "seconds": round(time.time() - t0, 3)}
    with open(a.output, "x") as fh:
        json.dump(rep, fh, indent=2)
    print(json.dumps(rep, indent=2))


if __name__ == "__main__":
    main()

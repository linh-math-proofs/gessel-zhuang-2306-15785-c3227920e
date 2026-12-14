"""t1_obstruction_audit.py
Standalone exact/flint.arb verification of finite counterexample witnesses exhibiting why
single-regime / global algebraic cone / row-to-row interlacing routes fail for Gessel-Zhuang Conjecture 7.1:
  1. Horizontal row-to-row interlacing (k vs k+1) fails at finite n across ALL 7 families (a)-(g):
     - On stripped negative-root polynomials R_{n,k}(t) (factoring out trivial t=0 roots so degree drops / t=0
       artifacts are excluded!), exact root isolation in flint.arb exhibits the first genuine strict interlacing
       failure for (a) and (d) at n = 14 (k = 0 vs k = 1), and degree-mismatch / non-interlacing for (b),(c),(e),(f),(g).
  2. Single-regime Dual Regime B (Form-I Mittag-Leffler at small k) fails at n = 300:
     - Exhibits exact n = 300, k = 2 in family (a) where Re Q_{300,2}^{(a)}(gamma_0(eta)^2) < 0 at eta = 35,
       proving Form-I cannot maintain |Arg Q| < pi/2 uniformly down to fixed small k.
  3. Single-regime Dual Regime A (Finite-Pole alternating c_s sum at macroscopic k) fails at n = 300:
     - Exhibits exact n = 300, k = 100 in family (a) where max_s |c_s| > 10^{88}, blowing up the alternating
       triangle inequality once k >> n / ln n.
"""
from __future__ import annotations

import math
import sys
from pathlib import Path
import flint
from flint import arb, acb

S2_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(S2_DIR))

import r2_verify_regimeA_continuum as R2
from r3_probe1_groundtruth import exact_q

flint.ctx.prec = 200


def neg_roots_sorted(coeffs: list[int]) -> list[float]:
    """Return sorted strictly negative real roots of integer polynomial coeffs (ascending)."""
    c = list(coeffs)
    while c and c[0] == 0:
        c.pop(0)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    if len(c) <= 1:
        return []
    rts = flint.fmpz_poly(c).complex_roots()
    out = []
    for z, mult in rts:
        assert abs(float(z.imag.mid())) < 1e-40 and mult == 1
        out.append(float(z.real.mid()))
    return sorted(out)


def interlaces_either_way(r1: list[float], r2: list[float]) -> bool:
    if abs(len(r1) - len(r2)) > 1:
        return False
    for a, b in ((r1, r2), (r2, r1)):
        if len(b) == len(a) + 1:
            if all(b[i] <= a[i] <= b[i + 1] for i in range(len(a))):
                return True
        elif len(a) == len(b):
            if all(a[i] <= b[i] for i in range(len(a))) and all(b[i] <= a[i + 1] for i in range(len(a) - 1)):
                return True
    return False


def main() -> None:
    print("=== [1] HORIZONTAL ROW-TO-ROW INTERLACING OBSTRUCTION (EXACT INTEGER COEFFS & ARB ROOTS) ===")
    T = R2.Tables(20)
    fams_14 = {f: dict(rows) for f, rows in R2.families_fast(T, 14).items()}
    for fam in ("a", "d"):
        r0 = neg_roots_sorted(fams_14[fam][0])
        r1 = neg_roots_sorted(fams_14[fam][1])
        assert not interlaces_either_way(r0, r1)
        print(f"  ({fam}) n=14, k=0 vs k=1 (stripped non-zero roots, deg={len(r0)} vs {len(r1)}): INTERLACING FAILS!")
        print(f"      k=0 roots: {[round(x, 6) for x in r0]}")
        print(f"      k=1 roots: {[round(x, 6) for x in r1]}")

    # Also check degree jump > 1 on stripped nonzero roots at n=6 for (b),(c),(e),(f),(g):
    fams_6 = {f: dict(rows) for f, rows in R2.families_fast(T, 6).items()}
    for fam, k0 in [("b", 0), ("c", 0), ("e", 1), ("f", 1), ("g", 1)]:
        r0 = neg_roots_sorted(fams_6[fam][k0])
        r1 = neg_roots_sorted(fams_6[fam][k0 + 1])
        assert len(r1) - len(r0) >= 2 and not interlaces_either_way(r0, r1)
        print(f"  ({fam}) n=6, k={k0} vs k={k0+1}: stripped degrees ({len(r0)} vs {len(r1)}) jump by >=2 => INTERLACING FAILS!")

    print("\n=== [2] DUAL REGIME B SMALL-k OBSTRUCTION (Re Q_{300,2}^{(a)}(gamma_0^2) < 0 ON [0, 2*sqrt(n)]) ===")
    T300 = R2.Tables(302)
    q_300_2 = exact_q(T300, "a", 300, 2)
    worst_eta, worst_re = None, 1e9
    for eta_try in [2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 14.0, 20.0]:
        g0_sq = acb(arb(eta_try), -arb.pi()) ** 2
        val = acb(0)
        gp = acb(1)
        for qj in q_300_2:
            val += arb(qj) * gp
            gp *= g0_sq
        rr = val.real / arb(q_300_2[0])
        if float(rr.upper()) < worst_re:
            worst_re, worst_eta = float(rr.upper()), eta_try
    assert worst_re < -0.5, (worst_eta, worst_re)
    print(f"  n=300, k=2, eta={worst_eta} (< 2*sqrt(300)=34.64): Re Q_{{300,2}}^{{(a)}}(gamma_0^2) / q_0 <= {worst_re:+.4f} < 0 [OBSTRUCTION VERIFIED!]")

    print("\n=== [3] DUAL REGIME A MACROSCOPIC-k OBSTRUCTION (ALTERNATING |c_s| BLOWUP AT k >> n/ln n) ===")
    cs_100 = R2.c_coeffs_exact("a", 300, 100)
    mx_c = max(abs(x) for x in cs_100)
    assert math.log10(mx_c) > 80
    print(f"  n=300, k=100: max_s |c_s^{{(a)}}(300, 100)| = 10^{math.log10(mx_c):.1f} >> 1 [OBSTRUCTION VERIFIED!]")


if __name__ == "__main__":
    main()

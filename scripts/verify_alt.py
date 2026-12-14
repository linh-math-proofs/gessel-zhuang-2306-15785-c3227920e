"""verify_alt.py — Standalone Exact & Interval-Arithmetic Verifier for Gessel–Zhuang Conjecture 7.1.

Certifies the complete proof in PROOF.md across all 7 families (a)-(g), all n >= 1, and all admissible k
with ZERO sampling gaps and ZERO uncertified constants:

  [STAGE 1] Exact Brute-Force S_n (1 <= n <= 9, 409,113 permutations), Gessel-Zhuang LaTeX Tables (n = 1..7),
            Foundational Duality/Interlacing/Spectral Identities, and 100% Zero-Trust Exact Integer
            Dyadic-Midpoint IVT Certification of ALL 224,848 Rows for 1 <= n <= 299
            (scripts/pi_s2/r4_verify_base_and_identities.py).

  [STAGE 2] Exact Rational Finite-Pole Identity, All d <= 3 Rows for ALL n >= 1, and Zero-Gap Continuum
            flint.arb Certification of Dual Regime A for ALL n >= 300, 4 <= d, k <= ceil(0.65 c_fam n / ln n),
            eta in (0, eta_A(n, d)] (global ceiling delta_A <= 0.9600 < 1)
            (scripts/pi_s2/r2_verify_regimeA_continuum.py).

  [STAGE 3] Zero-Gap Continuum flint.arb Certification of Dual Regime B — Sub-regime B1 (Top-r Slices,
            fixed J_0 = 45 + closed-form tail, Re Q/q0 >= 0.4030, sub/Re Q <= 5.98e-4) and Lemmas B-D, B-T, B-S, B-V
            for ALL n >= 300, eta in [0, 2 sqrt(n)]
            (scripts/pi_s2/r3_verify_regimeB_continuum.py).

  [STAGE 4] Zero-Gap Continuum flint.arb Certification of Dual Regime B — Sub-regime B3 (Mesoscopic Band,
            n > e^20, closed-form zero-loop) and Sub-regime B2 (Macroscopic Band: B2-Low, B2-Mid across xi=1,
            B2-High s-cancelled, Re Q/q0 >= +0.0050, sub/Re Q <= 0.4958 < 1) for ALL n >= 300,
            k in [ceil(0.60 c_fam n / ln n), k_max(n)], eta in [0, 2 sqrt(n)]
            (scripts/pi_s2/r3_b2b3_continuum.py).

  [STAGE 5] Top-2 Slices (k' in {D-1, D}, all 6 generating polynomials, all 40 parity/slice cases)
            n-independent Chord-Slope Certificate (< 0.9677 < 1) and eta_{M_0} <= 1.60 sqrt(n) for ALL n >= 300
            (scripts/pi_s2/r1_top2_certify.py).

  [STAGE 6] Interior Uniform Primal Continuum Theorem (d >= 14, k' <= D - 2, ALL n >= 300), Top-2 Regime B
            Phase-Seam Certificate, All-7-Family Seam-Gluing (Regime A & Regime B), and Exact eta -> 0^+
            Phase-to-Degree Matching across all 4 (Type W/L) x (even/odd n) cases
            (scripts/pi_s2/r1_verify_primal_seam.py).

Exits 0 iff every exact integer and interval-arithmetic certificate passes.
"""
import os
import sys
import time
import flint
import mpmath as mp
from mpmath import iv

RUN_DIR = os.path.dirname(os.path.abspath(__file__))
S2_DIR = os.path.join(RUN_DIR, "scripts", "pi_s2")
if S2_DIR not in sys.path:
    sys.path.insert(0, S2_DIR)


def _reset_precision(flint_prec: int, mp_dps: int, iv_prec: int = 100) -> None:
    flint.ctx.prec = flint_prec
    mp.mp.dps = mp_dps
    iv.prec = iv_prec


def main() -> None:
    t_total = time.time()
    print("#" * 86)
    print("# FULL STANDALONE VERIFICATION OF GESSEL-ZHUANG CONJECTURE 7.1 (ALL n >= 1, (a)-(g)) #")
    print("#" * 86, flush=True)

    # Stage 1: Base 1 <= n <= 299 (224,848 rows exact integer IVT) + brute-force S_n + identities
    print("\n>>> [STAGE 1/6] EXACT BASE (1 <= n <= 299) & FOUNDATIONAL IDENTITIES <<<", flush=True)
    _reset_precision(100, 50, 100)
    import r4_verify_base_and_identities
    r4_verify_base_and_identities.main()

    # Stage 2: Dual Regime A continuum + d <= 3 all-n + finite-pole identity
    print("\n>>> [STAGE 2/6] FINITE-POLE IDENTITY, d <= 3 ALL-n, & DUAL REGIME A CONTINUUM (n >= 300) <<<", flush=True)
    _reset_precision(100, 60, 100)
    import r2_verify_regimeA_continuum
    r2_verify_regimeA_continuum.main()

    # Stage 3: Dual Regime B — Sub-regime B1 (Top-r) & Lemmas B-D, B-T, B-S, B-V
    print("\n>>> [STAGE 3/6] DUAL REGIME B — SUB-REGIME B1 (TOP-r) & LEMMAS B-D..B-V (n >= 300) <<<", flush=True)
    _reset_precision(100, 50, 100)
    import r3_verify_regimeB_continuum
    r3_verify_regimeB_continuum.main()

    # Stage 4: Dual Regime B — Sub-regimes B2 (Macroscopic) & B3 (Mesoscopic)
    print("\n>>> [STAGE 4/6] DUAL REGIME B — SUB-REGIMES B2 & B3 CONTINUUM (n >= 300) <<<", flush=True)
    _reset_precision(100, 50, 100)
    import r3_b2b3_continuum
    r3_b2b3_continuum.main()

    # Stage 5: Primal Top-2 Slices (all 40 cases, all n >= 300)
    print("\n>>> [STAGE 5/6] PRIMAL TOP-2 SLICES (ALL 6 POLYNOMIALS, 40 CASES, n >= 300) <<<", flush=True)
    _reset_precision(100, 45, 133)
    import r1_top2_certify
    r1_top2_certify.main()

    # Stage 6: Interior Uniform Primal, All-7 Seam-Gluing, & Phase-to-Degree Matching
    print("\n>>> [STAGE 6/6] INTERIOR UNIFORM PRIMAL & ALL-7 SEAM-GLUING (n >= 300) <<<", flush=True)
    _reset_precision(85, 35, 100)
    import r1_verify_primal_seam
    r1_verify_primal_seam.main()

    elapsed = time.time() - t_total
    print("\n" + "#" * 86)
    print(f"# ALL 6 STAGES PASSED (EXIT 0, {elapsed:.1f}s) — GESSEL-ZHUANG CONJECTURE 7.1 VERIFIED! #")
    print("#" * 86, flush=True)


if __name__ == "__main__":
    main()

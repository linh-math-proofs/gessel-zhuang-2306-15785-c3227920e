"""verify_simplified.py
Master end-to-end exact / flint.arb verification suite for REFACTORED_PROOF.md
(Gessel-Zhuang Conjecture 7.1, arXiv:2306.15785v3 / Forum Math. Sigma 12 (2024), e93).

Runs sequentially (single-threaded, zero external theorem gaps, zero sampling gaps):
  [Stage 1] Foundational upgrades & elementary lemmas:
            - pi_probe1_foundations.py: fiberwise udr theorem on fixed Des(pi^{-1}) = S & signed-word standardization std: A_e^n -> S_n
            - pi_probe2_elementary_lemmas.py: 4-line Herglotz sum-of-squares transfer Lemma H (eliminating [YZ17]) & Cauchy slit-contour Lemma B-D
            - t1_obstruction_audit.py: exact Arb-isolated finite counterexample witnesses for global interlacing & residue obstructions
  [Stage 2] Collapsed Dual Regime A (s1_verify_regimeA_collapsed.py):
            - 2 universal W/L envelopes via C_gf^*(n, d, mu), C_D = 7 (d >= 7 ln n symbolic), ~17x box reduction
  [Stage 3] Collapsed Dual Regime B (s3_verify_regimeB_collapsed.py):
            - Cauchy slit-contour Lemma B-D (no Aronszajn-Donoghue), Bessel-free & mode-free Lemma B-PB (no [BCV16]/[BMM22]/[Dar64]),
              exact Form-I identity Q^{(d)} === Q^{(a)} (6 distinct families), coarsened adaptive cell cover
  [Stage 4] Collapsed Primal & Phase Seams (s2_verify_primal_collapsed.py):
            - 0-box Bessel-free Lemma P2*, 14.6x Centered Mean-Value Form collapse of Lemma P4 (13,778 boxes vs 200,955),
              single unified D_* = 1.56 across all d >= 14, 3-band Branch 1A (vs 14 bands), 1-line y > 1 seam,
              and closed-form all-n >= 300 Top-2 seam (eliminating the 300..20,000 loop)
  [Stage 5] Exact Rational Sturm Base & Identities for 1 <= n <= 299 (r4_verify_base_and_identities.py, read-only)
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

SIMP_DIR = Path(__file__).resolve().parent
S2_DIR = SIMP_DIR

STAGES = [
    ("1A. Foundations (Fiberwise udr & Signed-Word Standardization)", SIMP_DIR / "pi_probe1_foundations.py"),
    ("1B. Elementary Lemmas (4-Line Herglotz SoS & Cauchy Slit-Contour)", SIMP_DIR / "pi_probe2_elementary_lemmas.py"),
    ("1C. Exact Finite Obstruction Witnesses", SIMP_DIR / "t1_obstruction_audit.py"),
    ("2.  Super-Collapsed Dual Regime A (2 W/L Envelopes, d >= 7 ln n)", SIMP_DIR / "s1_verify_regimeA_collapsed.py"),
    ("3.  Collapsed Dual Regime B (Zero External Theorems, Q^(d) === Q^(a))", SIMP_DIR / "s3_verify_regimeB_collapsed.py"),
    ("4.  Super-Collapsed Primal & Closed-Form Seams (MVF, Unified D_*=1.56)", SIMP_DIR / "s2_verify_primal_collapsed.py"),
    ("5.  Exact Rational Sturm Base 1 <= n <= 299", S2_DIR / "r4_verify_base_and_identities.py"),
]


def main() -> None:
    t_all = time.time()
    print("=" * 88)
    print("MASTER VERIFICATION SUITE FOR REFACTORED_PROOF.md — GESSEL-ZHUANG CONJECTURE 7.1")
    print("=" * 88, flush=True)
    for title, script in STAGES:
        t0 = time.time()
        print(f"\n>>> RUNNING STAGE {title}: {script.name} ...", flush=True)
        proc = subprocess.run([sys.executable, str(script)], check=False)
        dt = time.time() - t0
        if proc.returncode != 0:
            raise SystemExit(f"FAILED Stage {title} ({script}) with exit code {proc.returncode} after {dt:.1f}s")
        print(f">>> STAGE {title} PASSED in {dt:.1f}s (exit 0)!", flush=True)
    print("\n" + "=" * 88)
    print(f"ALL 7 STAGES OF verify_simplified.py PASSED (EXIT 0) IN {time.time() - t_all:.1f}s!")
    print("=" * 88, flush=True)


if __name__ == "__main__":
    main()

# Real-Rootedness of the Gessel–Zhuang Two-Sided Peak Slices

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25203430](https://doi.org/10.5281/zenodo.25203430)  
**Source Problem:** [arXiv:2306.15785](https://arxiv.org/abs/2306.15785)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/gessel-zhuang-2306-15785-c3227920e/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/gessel-zhuang-2306-15785-c3227920e/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25203430)

Gessel and Zhuang conjectured that the distributions of the inverse peak number and the inverse left peak number over permutations of [n] with a fixed number of peaks, left peaks, or up-down runs, and of the inverse peak number over permutations with a fixed number of biruns, are all real-rooted. We prove this for every n ≥ 1 and every slice. A quadratic change of variables turns the negative roots of each slice polynomial into the positive zeros of an alternating Dirichlet series whose coefficients are coefficient extractions from six families of signed-word polynomials. We show these signed-word polynomials are real-rooted and interlacing by a partial-fraction Herglotz argument. Two exact representations of the Dirichlet series, a finite residue sum and a Poisson–Laplace pole series, then force the required number of sign changes. For n ≥ 300 this is done by explicit analytic bounds, several of them certified by interval arithmetic. For n ≤ 299 all 224,848 slices are certified by exact integer sign alternation.

## Verification status

| check | result |
|---|---|
| Companion computational sanity check | PASS — [`scripts/pi_probe1_foundations.py`](scripts/pi_probe1_foundations.py), [`scripts/pi_probe2_elementary_lemmas.py`](scripts/pi_probe2_elementary_lemmas.py), [`scripts/r1_probe1_top2_moments.py`](scripts/r1_probe1_top2_moments.py), [`scripts/r1_top2_certify.py`](scripts/r1_top2_certify.py), [`scripts/r1_verify_primal_seam.py`](scripts/r1_verify_primal_seam.py), [`scripts/r2_gen.py`](scripts/r2_gen.py), [`scripts/r2_verify_regimeA_continuum.py`](scripts/r2_verify_regimeA_continuum.py), [`scripts/r3_b1_topr.py`](scripts/r3_b1_topr.py), [`scripts/r3_b2b3_continuum.py`](scripts/r3_b2b3_continuum.py), [`scripts/r3_probe1_groundtruth.py`](scripts/r3_probe1_groundtruth.py), [`scripts/r3_verify_regimeB_continuum.py`](scripts/r3_verify_regimeB_continuum.py), [`scripts/r4_gen.py`](scripts/r4_gen.py), [`scripts/r4_verify_base_and_identities.py`](scripts/r4_verify_base_and_identities.py), [`scripts/s1_r1_fastgen.py`](scripts/s1_r1_fastgen.py), [`scripts/s1_verify_regimeA_collapsed.py`](scripts/s1_verify_regimeA_collapsed.py), [`scripts/s2_verify_primal_collapsed.py`](scripts/s2_verify_primal_collapsed.py), [`scripts/s3_verify_regimeB_collapsed.py`](scripts/s3_verify_regimeB_collapsed.py), [`scripts/t1_obstruction_audit.py`](scripts/t1_obstruction_audit.py), [`scripts/verify_alt.py`](scripts/verify_alt.py), [`scripts/verify_simplified.py`](scripts/verify_simplified.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install mpmath numba numpy python-flint r1_probe15_verify_identities sympy w2_r1_probe5_real_rooted_in_x`). |

## How to verify

**Prerequisites:**
- **Python 3.10+:** Install required packages: `pip install mpmath numba numpy python-flint r1_probe15_verify_identities sympy w2_r1_probe5_real_rooted_in_x`.

```bash
git clone https://github.com/linh-math-proofs/gessel-zhuang-2306-15785-c3227920e
cd gessel-zhuang-2306-15785-c3227920e
python3 -m pip install mpmath numba numpy python-flint r1_probe15_verify_identities sympy w2_r1_probe5_real_rooted_in_x
python3 scripts/pi_probe1_foundations.py
python3 scripts/pi_probe2_elementary_lemmas.py
python3 scripts/r1_probe1_top2_moments.py
python3 scripts/r1_top2_certify.py
python3 scripts/r1_verify_primal_seam.py
python3 scripts/r2_gen.py
python3 scripts/r2_verify_regimeA_continuum.py
python3 scripts/r3_b1_topr.py
python3 scripts/r3_b2b3_continuum.py
python3 scripts/r3_probe1_groundtruth.py
python3 scripts/r3_verify_regimeB_continuum.py
python3 scripts/r4_gen.py
python3 scripts/r4_verify_base_and_identities.py
python3 scripts/s1_r1_fastgen.py
python3 scripts/s1_verify_regimeA_collapsed.py
python3 scripts/s2_verify_primal_collapsed.py
python3 scripts/s3_verify_regimeB_collapsed.py
python3 scripts/t1_obstruction_audit.py
python3 scripts/verify_alt.py
python3 scripts/verify_simplified.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`scripts/pi_probe1_foundations.py`](scripts/pi_probe1_foundations.py), [`scripts/pi_probe2_elementary_lemmas.py`](scripts/pi_probe2_elementary_lemmas.py), [`scripts/r1_probe1_top2_moments.py`](scripts/r1_probe1_top2_moments.py), [`scripts/r1_top2_certify.py`](scripts/r1_top2_certify.py), [`scripts/r1_verify_primal_seam.py`](scripts/r1_verify_primal_seam.py), [`scripts/r2_gen.py`](scripts/r2_gen.py), [`scripts/r2_verify_regimeA_continuum.py`](scripts/r2_verify_regimeA_continuum.py), [`scripts/r3_b1_topr.py`](scripts/r3_b1_topr.py), [`scripts/r3_b2b3_continuum.py`](scripts/r3_b2b3_continuum.py), [`scripts/r3_probe1_groundtruth.py`](scripts/r3_probe1_groundtruth.py), [`scripts/r3_verify_regimeB_continuum.py`](scripts/r3_verify_regimeB_continuum.py), [`scripts/r4_gen.py`](scripts/r4_gen.py), [`scripts/r4_verify_base_and_identities.py`](scripts/r4_verify_base_and_identities.py), [`scripts/s1_r1_fastgen.py`](scripts/s1_r1_fastgen.py), [`scripts/s1_verify_regimeA_collapsed.py`](scripts/s1_verify_regimeA_collapsed.py), [`scripts/s2_verify_primal_collapsed.py`](scripts/s2_verify_primal_collapsed.py), [`scripts/s3_verify_regimeB_collapsed.py`](scripts/s3_verify_regimeB_collapsed.py), [`scripts/t1_obstruction_audit.py`](scripts/t1_obstruction_audit.py), [`scripts/verify_alt.py`](scripts/verify_alt.py), [`scripts/verify_simplified.py`](scripts/verify_simplified.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Notes

- **AI assistance.** The proof search, computational verification, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_gessel_zhuang_2306_15785_c3227920e,
  author       = {Linh V. H. Le},
  title        = {Real-Rootedness of the Gessel–Zhuang Two-Sided Peak Slices},
  year         = {2026},
  doi          = {10.5281/zenodo.25203430},
  url          = {https://doi.org/10.5281/zenodo.25203430}
}
```

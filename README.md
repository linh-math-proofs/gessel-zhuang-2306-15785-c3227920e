# Real-Rootedness of the Gessel–Zhuang Two-Sided Peak Slices

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25203430](https://doi.org/10.5281/zenodo.25203430)  
**Source Problem:** [arXiv:2306.15785](https://arxiv.org/abs/2306.15785)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf)

Gessel and Zhuang conjectured that the distributions of the inverse peak number and the inverse left peak number over permutations of [n] with a fixed number of peaks, left peaks, or up-down runs, and of the inverse peak number over permutations with a fixed number of biruns, are all real-rooted. We prove this for every n ≥ 1 and every slice. A quadratic change of variables turns the negative roots of each slice polynomial into the positive zeros of an alternating Dirichlet series whose coefficients are coefficient extractions from six families of signed-word polynomials. We show these signed-word polynomials are real-rooted and interlacing by a partial-fraction Herglotz argument. Two exact representations of the Dirichlet series, a finite residue sum and a Poisson–Laplace pole series, then force the required number of sign changes. For n ≥ 300 this is done by explicit analytic bounds, several of them certified by interval arithmetic. For n ≤ 299 all 224,848 slices are certified by exact integer sign alternation.

## Verification status

| check | result |
|---|---|
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install mpmath python-flint r1_top2_certify r1_verify_primal_seam r2_verify_regimeA_continuum r3_b2b3_continuum r3_verify_regimeB_continuum r4_verify_base_and_identities`). |

## How to verify

**Prerequisites:**
- **Python 3.10+:** Install required packages: `pip install mpmath python-flint r1_top2_certify r1_verify_primal_seam r2_verify_regimeA_continuum r3_b2b3_continuum r3_verify_regimeB_continuum r4_verify_base_and_identities`.

```bash
git clone https://github.com/linh-math-proofs/gessel-zhuang-2306-15785-c3227920e
cd gessel-zhuang-2306-15785-c3227920e
python3 -m pip install mpmath python-flint r1_top2_certify r1_verify_primal_seam r2_verify_regimeA_continuum r3_b2b3_continuum r3_verify_regimeB_continuum r4_verify_base_and_identities
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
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

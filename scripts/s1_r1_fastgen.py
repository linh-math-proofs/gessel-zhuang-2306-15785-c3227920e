"""s1_r1_fastgen.py -- Local standalone re-export of families_fast via r4_gen.py (zero external imports)."""
from r4_gen import biv_all, families_from_biv


def families_fast(T, n, which="abcdefg"):
    fams = families_from_biv(biv_all(T, n), n)
    return {k: v for k, v in fams.items() if k in which}

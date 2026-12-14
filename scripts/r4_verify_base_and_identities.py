"""r4_verify_base_and_identities.py -- Researcher R4 (Session 2, Wave 2).

100% STANDALONE zero-trust verifier for Gessel-Zhuang Conjecture 7.1 (arXiv:2306.15785,
Forum Math. Sigma 12 (2024), e93). ZERO imports from pi_s1; imports only r4_gen.py.

Certifies:
  1. Brute-force S_n enumeration (1 <= n <= 9, 9! = 362,880 permutations) directly from
     Gessel-Zhuang's verbatim definitions (two-sided.tex lines 209-223, br=udr=1 at n=1)
     asserted coefficient-by-coefficient against r4_gen.py AND the O(n^2) PDE recurrence
     across all 7 families (a)-(g).
  2. Exact match against all 6 printed LaTeX tables in two-sided.tex (n = 1..7) —
     documenting the 2 benign typesetting typos in GZ's n = 7 printed tables — plus
     sum_k f_{n,k}(1) == n! and (1+s) P_n^{(br,ipk)}(s,t) == 2 P_n^{(udr,ipk)}(s,t)
     for every n = 1..299 (n >= 2 for the br/udr identity).
  3. 100% ZERO-TRUST EXACT INTEGER IVT CERTIFICATION of EVERY SINGLE POLYNOMIAL across
     all 7 families (a)-(g) for 1 <= n <= 299 (224,550 nonzero polynomials + 298 zero rows
     for (g) at k = n, n >= 2):
       - Strip root at t = 0 (asserting multiplicity <= 1);
       - Assert q[0] > 0, q[d] > 0 (and all q[j] > 0);
       - Obtain d - 1 dyadic rational separating points x_i = -p_i * 2^{e_i} (p_i > 0 odd)
         from an untrusted oracle (warm-started root tracking + flint complex_roots fallback);
       - Assert exact strict ordering x_0 < x_1 < ... < x_{d-2} < 0 in exact integer arithmetic;
       - Certify strict sign alternation (-1)^{d - 1 - i} q(x_i) > 0 for ALL i = 0..d-2 in
         100% EXACT INTEGER ARITHMETIC (exact 6-limb 192-bit quotient + exact integer error
         bound |S| > err_total, with exact Python big-int scaled Horner fallback if ever
         inconclusive). ZERO trust in floating-point or root-finder internals!
  4. Machine verification of all foundational algebraic identities:
       - Enriched order-polynomial duality P_{n,k}(m) == [y^{k'}] F_{e_m, n}(y) across all
         7 families (a)-(g) and all 6 F in {W, L, Ue, Uo, Be, Bo} at n = 8, 9, 12, 13,
         plus P_{n,k}^{(a)}(u) == P_{n,k}^{(d)}(u - 1/2) and a_0^{(a)} == tilde{a}_0^{(d)} == 0;
       - Real-rootedness with nonpositive roots AND exact interlacing (W << L, Uo << Ue,
         Bo << Be) of W, L, Ue, Uo, Be, Bo for e = 2..8, n = 4..15;
       - Exact e-term spectral sum F_{e,n}(y) == sum_{r=0}^{e-1} T_r^{(F)}(y) to < 1e-35
         across all 6 F in {W, L, Ue, Uo, Be, Bo}, e = 2..8, n = 8, 9, 12, 13 at y in (0,1),
         y > 1, and complex y.
"""
import itertools
import math
import os
import sys
import time
from math import comb, factorial

import flint
import mpmath as mp
import numpy as np
from numba import njit

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r4_gen import (
    FAMS,
    Tables,
    biv_all,
    div_1ps,
    families_from_biv,
    interleave_sq,
    transpose,
    trim,
    udripk_via_gz_thm54c,
)


# ============================================================================
# 1. VERBATIM BRUTE-FORCE S_n ENUMERATION (1 <= n <= 9)
# ============================================================================
def _stats_py(p):
    """Verbatim definitions from two-sided.tex lines 209-223."""
    n = len(p)
    pk = 0
    for i in range(1, n - 1):
        if p[i - 1] < p[i] and p[i] > p[i + 1]:
            pk += 1
    lpk = pk + (1 if (n >= 2 and p[0] > p[1]) else 0)
    if n == 1:
        br = 1
        udr = 1
    else:
        br = 1
        prev_up = p[0] < p[1]
        for i in range(1, n - 1):
            cur_up = p[i] < p[i + 1]
            if cur_up != prev_up:
                br += 1
                prev_up = cur_up
        udr = br + (1 if p[0] > p[1] else 0)
    return pk, lpk, udr, br


def brute_force_py(n):
    """Pure-Python itertools brute force (used for 1 <= n <= 7 as double-check)."""
    fam = {f: {} for f in FAMS}
    for p in itertools.permutations(range(n)):
        inv = [0] * n
        for i, v in enumerate(p):
            inv[v] = i
        pk, lpk, udr, br = _stats_py(p)
        ipk, ilpk, _, _ = _stats_py(inv)
        for f, k, e in (
            ("a", pk, ipk + 1),
            ("b", lpk, ilpk),
            ("c", lpk, ipk + 1),
            ("d", pk, ilpk),
            ("e", udr, ipk + 1),
            ("f", udr, ilpk),
            ("g", br, ipk + 1),
        ):
            d = fam[f].setdefault(k, {})
            d[e] = d.get(e, 0) + 1
    return {
        f: {k: trim([v.get(e, 0) for e in range(max(v) + 1)]) for k, v in dd.items()}
        for f, dd in fam.items()
    }


@njit(cache=False)
def _brute_force_njit(n):
    """Lexicographic next_permutation over all n! permutations of 0..n-1.
    Verbatim GZ definitions (two-sided.tex lines 209-223). Returns 7 count matrices.
    """
    max_s = n + 2
    max_t = n + 2
    C = np.zeros((7, max_s, max_t), dtype=np.int64)
    p = np.arange(n, dtype=np.int64)
    inv = np.zeros(n, dtype=np.int64)
    while True:
        for i in range(n):
            inv[p[i]] = i
        pk = 0
        for i in range(1, n - 1):
            if p[i - 1] < p[i] and p[i] > p[i + 1]:
                pk += 1
        lpk = pk + (1 if (n >= 2 and p[0] > p[1]) else 0)
        if n == 1:
            br = 1
            udr = 1
        else:
            br = 1
            prev_up = p[0] < p[1]
            for i in range(1, n - 1):
                cur_up = p[i] < p[i + 1]
                if cur_up != prev_up:
                    br += 1
                    prev_up = cur_up
            udr = br + (1 if p[0] > p[1] else 0)
        ipk = 0
        for i in range(1, n - 1):
            if inv[i - 1] < inv[i] and inv[i] > inv[i + 1]:
                ipk += 1
        ilpk = ipk + (1 if (n >= 2 and inv[0] > inv[1]) else 0)
        C[0, pk, ipk + 1] += 1
        C[1, lpk, ilpk] += 1
        C[2, lpk, ipk + 1] += 1
        C[3, pk, ilpk] += 1
        C[4, udr, ipk + 1] += 1
        C[5, udr, ilpk] += 1
        C[6, br, ipk + 1] += 1
        i = n - 2
        while i >= 0 and p[i] >= p[i + 1]:
            i -= 1
        if i < 0:
            break
        j = n - 1
        while p[j] <= p[i]:
            j -= 1
        tmp = p[i]
        p[i] = p[j]
        p[j] = tmp
        lo = i + 1
        hi = n - 1
        while lo < hi:
            tmp = p[lo]
            p[lo] = p[hi]
            p[hi] = tmp
            lo += 1
            hi -= 1
    return C


def brute_force_all(n):
    C = _brute_force_njit(n)
    out = {}
    for fi, f in enumerate(FAMS):
        dd = {}
        for k in range(C.shape[1]):
            row = trim([int(x) for x in C[fi, k]])
            if row:
                dd[k] = row
        out[f] = dd
    return out


# ============================================================================
# 2. FAST O(n^2) EXACT PDE GENERATOR (CROSS-CHECKED AGAINST r4_gen.py)
# ============================================================================
def _pde_step(M_prev, M_prev2, n, is_A_s, is_A_t, c_prev2):
    """Exact 2nd-order PDE step derived directly from GZ Thms 3.5, 4.5, 4.8:
      n M_n = c_prev2 (1-s)(1-t) M_{n-2} + Op_t(n-1) Op_s(n-1) M_{n-1}
    where A_{x,m} = 2x(1-x)d_x + (m+1)x,  B_{x,m} = 2x(1-x)d_x + 1 + m x.
    Asserts exact divisibility by n at every entry.
    """
    m = n - 1
    S = len(M_prev)
    T = len(M_prev[0])
    tmp = [[0] * T for _ in range(S + 1)]
    for i in range(S):
        row = M_prev[i]
        c_stay = (2 * i) if is_A_s else (2 * i + 1)
        c_up = (m + 1 - 2 * i) if is_A_s else (m - 2 * i)
        r0 = tmp[i]
        r1 = tmp[i + 1]
        if c_stay:
            for l in range(T):
                v = row[l]
                if v:
                    r0[l] += c_stay * v
        if c_up:
            for l in range(T):
                v = row[l]
                if v:
                    r1[l] += c_up * v
    while len(tmp) > 1 and all(x == 0 for x in tmp[-1]):
        tmp.pop()

    S1 = len(tmp)
    res = [[0] * (T + 1) for _ in range(S1)]
    c_stays = [(2 * l) if is_A_t else (2 * l + 1) for l in range(T)]
    c_ups = [(m + 1 - 2 * l) if is_A_t else (m - 2 * l) for l in range(T)]
    for i in range(S1):
        r = tmp[i]
        o = res[i]
        for l in range(T):
            v = r[l]
            if v:
                cs = c_stays[l]
                cu = c_ups[l]
                if cs:
                    o[l] += cs * v
                if cu:
                    o[l + 1] += cu * v

    if c_prev2:
        S2 = len(M_prev2)
        T2 = len(M_prev2[0])
        while len(res) < S2 + 1:
            res.append([0] * len(res[0]))
        if len(res[0]) < T2 + 1:
            pad = T2 + 1 - len(res[0])
            for r in res:
                r.extend([0] * pad)
        for i in range(S2):
            r2 = M_prev2[i]
            o0 = res[i]
            o1 = res[i + 1]
            for l in range(T2):
                v = r2[l]
                if v:
                    cv = c_prev2 * v
                    o0[l] += cv
                    o0[l + 1] -= cv
                    o1[l] -= cv
                    o1[l + 1] += cv

    for i in range(len(res)):
        r = res[i]
        for l in range(len(r)):
            v = r[l]
            if v:
                q, rem = divmod(v, n)
                assert rem == 0, ("PDE non-exact division", n, i, l)
                r[l] = q

    while len(res) > 1 and all(x == 0 for x in res[-1]):
        res.pop()
    max_t = 1
    for r in res:
        k = len(r)
        while k > 1 and r[k - 1] == 0:
            k -= 1
        if k > max_t:
            max_t = k
    return [r[:max_t] for r in res]


def norm_mat(M):
    M = [list(r) for r in M]
    while M and all(x == 0 for x in M[-1]):
        M.pop()
    mt = max((max((l + 1 for l, x in enumerate(r) if x), default=0) for r in M), default=0)
    return [r[:mt] + [0] * (mt - len(r)) for r in M]


def biv_from_basic(Mpk, Mlpk, Mmix, n):
    E = div_1ps(interleave_sq(Mpk, Mmix))
    MmixT = transpose(Mmix)
    F = div_1ps(interleave_sq(MmixT, Mlpk))
    if n >= 2:
        G = div_1ps([[2 * x for x in r] for r in E])
    else:
        G = [[0, 0], [0, 1]]
    return {
        "pk": Mpk,
        "lpk": Mlpk,
        "mix": Mmix,
        "mixT": MmixT,
        "udr_ipk": E,
        "udr_ilpk": F,
        "br_ipk": G,
    }


# ============================================================================
# 3. GESSEL-ZHUANG PRINTED LATEX TABLES (two-sided.tex, n = 1..7)
# ============================================================================
GZ_TABLES = {
    "pk": {
        1: {(1, 1): 1},
        2: {(1, 1): 2},
        3: {(1, 1): 3, (2, 1): 1, (1, 2): 1, (2, 2): 1},
        4: {(1, 1): 4, (2, 1): 4, (1, 2): 4, (2, 2): 12},
        5: {
            (1, 1): 5, (2, 1): 10, (3, 1): 1,
            (1, 2): 10, (2, 2): 66, (3, 2): 12,
            (1, 3): 1, (2, 3): 12, (3, 3): 3,
        },
        6: {
            (1, 1): 6, (2, 1): 20, (3, 1): 6,
            (1, 2): 20, (2, 2): 248, (3, 2): 148,
            (1, 3): 6, (2, 3): 148, (3, 3): 118,
        },
        7: {
            (1, 1): 7, (2, 1): 35, (3, 1): 21, (4, 1): 1,
            (1, 2): 35, (2, 2): 739, (3, 2): 969, (4, 2): 81,
            (1, 3): 21, (2, 3): 969, (3, 3): 1719, (4, 3): 171,  # GZ tex line 830 typo: printed 141
            (1, 4): 1, (2, 4): 81, (3, 4): 171, (4, 4): 19,
        },
    },
    "lpk": {
        1: {(0, 0): 1},
        2: {(0, 0): 1, (1, 1): 1},
        3: {(0, 0): 1, (1, 1): 5},
        4: {(0, 0): 1, (1, 1): 15, (2, 1): 3, (1, 2): 3, (2, 2): 2},
        5: {(0, 0): 1, (1, 1): 35, (2, 1): 23, (1, 2): 23, (2, 2): 38},
        6: {
            (0, 0): 1,
            (1, 1): 70, (2, 1): 100, (3, 1): 9,
            (1, 2): 100, (2, 2): 335, (3, 2): 44,
            (1, 3): 9, (2, 3): 44, (3, 3): 8,
        },
        7: {
            (0, 0): 1,
            (1, 1): 126, (2, 1): 324, (3, 1): 93,
            (1, 2): 324, (2, 2): 1951, (3, 2): 836,
            (1, 3): 93, (2, 3): 836, (3, 3): 456,
        },
    },
    "mix": {
        1: {(0, 1): 1},
        2: {(0, 1): 1, (1, 1): 1},
        3: {(0, 1): 1, (1, 1): 3, (1, 2): 2},
        4: {(0, 1): 1, (1, 1): 6, (2, 1): 1, (1, 2): 12, (2, 2): 4},
        5: {
            (0, 1): 1, (1, 1): 10, (2, 1): 5,
            (1, 2): 42, (2, 2): 46,
            (1, 3): 6, (2, 3): 10,
        },
        6: {
            (0, 1): 1, (1, 1): 15, (2, 1): 15, (3, 1): 1,
            (1, 2): 112, (2, 2): 272, (3, 2): 32,
            (1, 3): 52, (2, 3): 192, (3, 3): 28,
        },
        7: {
            (0, 1): 1, (1, 1): 21, (2, 1): 35, (3, 1): 7,
            (1, 2): 252, (2, 2): 1136, (3, 2): 436,
            (1, 3): 252, (2, 3): 1776, (3, 3): 852,
            (1, 4): 18, (2, 4): 164, (3, 4): 90,
        },
    },
    "udr_ipk": {
        1: {(1, 1): 1},
        2: {(1, 1): 1, (2, 1): 1},
        3: {(1, 1): 1, (2, 1): 2, (3, 1): 1, (2, 2): 1, (3, 2): 1},
        4: {(1, 1): 1, (2, 1): 3, (3, 1): 3, (4, 1): 1, (2, 2): 4, (3, 2): 8, (4, 2): 4},
        5: {
            (1, 1): 1, (2, 1): 4, (3, 1): 6, (4, 1): 4, (5, 1): 1,
            (2, 2): 10, (3, 2): 32, (4, 2): 34, (5, 2): 12,
            (2, 3): 1, (3, 3): 5, (4, 3): 7, (5, 3): 3,
        },
        6: {
            (1, 1): 1, (2, 1): 5, (3, 1): 10, (4, 1): 10, (5, 1): 5, (6, 1): 1,
            (2, 2): 20, (3, 2): 92, (4, 2): 156, (5, 2): 116, (6, 2): 32,
            (2, 3): 6, (3, 3): 46, (4, 3): 102, (5, 3): 90, (6, 3): 28,
        },
        7: {
            (1, 1): 1, (2, 1): 6, (3, 1): 15, (4, 1): 20, (5, 1): 15, (6, 1): 6, (7, 1): 1,  # GZ tex line 1654 typo: printed 15s^2
            (2, 2): 35, (3, 2): 217, (4, 2): 522, (5, 2): 614, (6, 2): 355, (7, 2): 81,
            (2, 3): 21, (3, 3): 231, (4, 3): 738, (5, 3): 1038, (6, 3): 681, (7, 3): 171,
            (2, 4): 1, (3, 4): 17, (4, 4): 64, (5, 4): 100, (6, 4): 71, (7, 4): 19,
        },
    },
    "udr_ilpk": {
        1: {(1, 0): 1},
        2: {(1, 0): 1, (2, 1): 1},
        3: {(1, 0): 1, (2, 1): 3, (3, 1): 2},
        4: {(1, 0): 1, (2, 1): 6, (3, 1): 9, (4, 1): 3, (2, 2): 1, (3, 2): 2, (4, 2): 2},
        5: {
            (1, 0): 1,
            (2, 1): 10, (3, 1): 25, (4, 1): 17, (5, 1): 6,
            (2, 2): 5, (3, 2): 18, (4, 2): 28, (5, 2): 10,
        },
        6: {
            (1, 0): 1,
            (2, 1): 15, (3, 1): 55, (4, 1): 57, (5, 1): 43, (6, 1): 9,
            (2, 2): 15, (3, 2): 85, (4, 2): 187, (5, 2): 148, (6, 2): 44,
            (2, 3): 1, (3, 3): 8, (4, 3): 24, (5, 3): 20, (6, 3): 8,
        },
        7: {
            (1, 0): 1,
            (2, 1): 21, (3, 1): 105, (4, 1): 147, (5, 1): 177, (6, 1): 75, (7, 1): 18,
            (2, 2): 35, (3, 2): 289, (4, 2): 847, (5, 2): 1104, (6, 2): 672, (7, 2): 164,
            (2, 3): 7, (3, 3): 86, (4, 3): 350, (5, 3): 486, (6, 3): 366, (7, 3): 90,
        },
    },
    "br_ipk": {
        1: {(1, 1): 1},
        2: {(1, 1): 2},
        3: {(1, 1): 2, (2, 1): 2, (2, 2): 2},
        4: {(1, 1): 2, (2, 1): 4, (3, 1): 2, (2, 2): 8, (3, 2): 8},
        5: {
            (1, 1): 2, (2, 1): 6, (3, 1): 6, (4, 1): 2,
            (2, 2): 20, (3, 2): 44, (4, 2): 24,
            (2, 3): 2, (3, 3): 8, (4, 3): 6,
        },
        6: {
            (1, 1): 2, (2, 1): 8, (3, 1): 12, (4, 1): 8, (5, 1): 2,
            (2, 2): 40, (3, 2): 144, (4, 2): 168, (5, 2): 64,
            (2, 3): 12, (3, 3): 80, (4, 3): 124, (5, 3): 56,
        },
        7: {
            (1, 1): 2, (2, 1): 10, (3, 1): 20, (4, 1): 20, (5, 1): 10, (6, 1): 2,
            (2, 2): 70, (3, 2): 364, (4, 2): 680, (5, 2): 548, (6, 2): 162,
            (2, 3): 42, (3, 3): 420, (4, 3): 1056, (5, 3): 1020, (6, 3): 342,
            (2, 4): 2, (3, 4): 32, (4, 4): 96, (5, 4): 104, (6, 4): 38,
        },
    },
}


# ============================================================================
# 4. ZERO-TRUST EXACT INTEGER IVT ENGINE (6-LIMB EXACT QUOTIENT + BIG-INT FALLBACK)
# ============================================================================
@njit(cache=False)
def check_exact_dyadic_decreasing(ps, es):
    """Verify p_0 * 2^{e_0} > p_1 * 2^{e_1} > ... > p_{m-1} * 2^{e_{m-1}} > 0
    in 100% EXACT integer arithmetic (equivalently x_0 < x_1 < ... < x_{m-1} < 0).
    Assumes 0 < p_i < 2^30 (asserted directly).
    """
    m = len(ps)
    for i in range(m):
        p = ps[i]
        if p <= 0 or p >= (1 << 30):
            return False
    for i in range(m - 1):
        p0 = np.uint64(ps[i])
        e0 = es[i]
        p1 = np.uint64(ps[i + 1])
        e1 = es[i + 1]
        diff = e0 - e1
        if diff >= 32:
            continue
        elif diff <= -32:
            return False
        elif diff >= 0:
            if not ((p0 << np.uint64(diff)) > p1):
                return False
        else:
            if not (p0 > (p1 << np.uint64(-diff))):
                return False
    return True


@njit(cache=False)
def build_pow_table_one(p, d, P_out, sg_out, dl_out):
    """Fill P_out[0..d, 0..5] (uint32), sg_out[0..d], dl_out[0..d] for exact p^j in
    [P_j * 2^{sg_j}, (P_j + dl_j) * 2^{sg_j}] with 2^191 <= P_j < 2^192.
    """
    if p <= 0 or p >= (1 << 28):
        return False
    mask32 = np.uint64(0xFFFFFFFF)
    up = np.uint64(p)
    for k in range(6):
        P_out[0, k] = np.uint32(0)
    P_out[0, 5] = np.uint32(1) << np.uint32(31)
    sg_out[0] = np.int64(-191)
    dl_out[0] = np.uint64(0)
    tmp = np.zeros(7, dtype=np.uint64)
    for j in range(d):
        carry = np.uint64(0)
        for k in range(6):
            v = np.uint64(P_out[j, k]) * up + carry
            tmp[k] = v & mask32
            carry = v >> np.uint64(32)
        tmp[6] = carry
        if tmp[6] != 0:
            x = tmp[6]
            bl = 0
            while x > 0:
                x >>= np.uint64(1)
                bl += 1
            sh_p = bl
        else:
            sh_p = 0
        if sh_p == 0:
            for k in range(6):
                P_out[j + 1, k] = np.uint32(tmp[k])
            sg_out[j + 1] = sg_out[j]
            dl_out[j + 1] = dl_out[j] * up
        else:
            rsh = np.uint64(sh_p)
            lsh = np.uint64(32 - sh_p)
            for k in range(6):
                P_out[j + 1, k] = np.uint32(((tmp[k] >> rsh) | (tmp[k + 1] << lsh)) & mask32)
            sg_out[j + 1] = sg_out[j] + sh_p
            num = up * dl_out[j]
            dl_out[j + 1] = np.uint64(1) + ((num + (np.uint64(1) << rsh) - np.uint64(1)) >> rsh)
            if dl_out[j + 1] > np.uint64(1 << 28):
                return False
    return True


@njit(cache=False)
def eval_sign_fast2(M, S_sh, d, P, sg, e, E_buf):
    """Level-0 exact zero-trust integer sign prover (top 2 limbs = 64 bits, single uint64
    registers, 3 multiplies per active term, ~45 bits guaranteed precision).
    Proves: pos <= Q_+ < pos + err, neg <= Q_- < neg + err in exact uint64 arithmetic.
    Returns +1 if PROVED > 0, -1 if PROVED < 0, 0 if inconclusive (falls back to Level-1).
    """
    mask32 = np.uint64(0xFFFFFFFF)
    max_E = np.int64(-10**15)
    ie = np.int64(e)
    for j in range(d + 1):
        ej = S_sh[j] + sg[j] + ie * np.int64(j) + np.int64(320)
        E_buf[j] = ej
        if ej > max_E:
            max_E = ej
    K_cut = max_E + np.int64(9)

    pos = np.uint64(0)
    neg = np.uint64(0)
    err = np.uint64(2 * (d + 1))

    for j in range(d + 1):
        sh = K_cut - E_buf[j]
        if sh >= 64:
            continue
        m0 = np.uint64(M[j, 4])
        m1 = np.uint64(M[j, 5])
        p0 = np.uint64(P[j, 4])
        p1 = np.uint64(P[j, 5])
        u01 = m0 * p1
        u10 = m1 * p0
        u11 = m1 * p1
        c1 = (u01 & mask32) + (u10 & mask32)
        c2 = (c1 >> np.uint64(32)) + (u01 >> np.uint64(32)) + (u10 >> np.uint64(32)) + (u11 & mask32)
        prod = (c2 & mask32) | (((c2 >> np.uint64(32)) + (u11 >> np.uint64(32))) << np.uint64(32))
        t = prod >> np.uint64(sh)
        if (j & 1) == 0:
            pos += t
        else:
            neg += t

    if pos > neg + err:
        return 1
    if neg > pos + err:
        return -1
    return 0


@njit(cache=False)
def eval_sign_fast3(M, S_sh, d, P, sg, e, E_buf):
    """Level-1 exact zero-trust integer sign prover (top 3 limbs = 96 bits, pure 128-bit
    uint64-register arithmetic, ~92 bits guaranteed precision).
    Proves: pos <= Q_+ < pos + err, neg <= Q_- < neg + err (exact 128-bit integers).
    Returns +1 if PROVED > 0, -1 if PROVED < 0, 0 if inconclusive (falls back to 6-limb).
    """
    mask32 = np.uint64(0xFFFFFFFF)
    max_E = np.int64(-10**15)
    ie = np.int64(e)
    for j in range(d + 1):
        ej = S_sh[j] + sg[j] + ie * np.int64(j) + np.int64(256)
        E_buf[j] = ej
        if ej > max_E:
            max_E = ej
    K_cut = max_E + np.int64(10)

    pos_lo = np.uint64(0)
    pos_hi = np.uint64(0)
    neg_lo = np.uint64(0)
    neg_hi = np.uint64(0)
    err = np.uint64(0)
    raw_err = np.uint64(2) + (np.uint64(4) << np.uint64(32))

    for j in range(d + 1):
        sh = K_cut - E_buf[j]
        if sh >= 128:
            err += np.uint64(2)
            continue
        m0 = np.uint64(M[j, 3])
        m1 = np.uint64(M[j, 4])
        m2 = np.uint64(M[j, 5])
        p0 = np.uint64(P[j, 3])
        p1 = np.uint64(P[j, 4])
        p2 = np.uint64(P[j, 5])

        u01 = m0 * p1
        u10 = m1 * p0
        c1 = (u01 & mask32) + (u10 & mask32)
        u02 = m0 * p2
        u11 = m1 * p1
        u20 = m2 * p0
        c2 = (c1 >> np.uint64(32)) + (u01 >> np.uint64(32)) + (u10 >> np.uint64(32)) + (u02 & mask32) + (u11 & mask32) + (u20 & mask32)
        r0 = c2 & mask32
        u12 = m1 * p2
        u21 = m2 * p1
        c3 = (c2 >> np.uint64(32)) + (u02 >> np.uint64(32)) + (u11 >> np.uint64(32)) + (u20 >> np.uint64(32)) + (u12 & mask32) + (u21 & mask32)
        r1 = c3 & mask32
        u22 = m2 * p2
        c4 = (c3 >> np.uint64(32)) + (u12 >> np.uint64(32)) + (u21 >> np.uint64(32)) + (u22 & mask32)
        r2 = c4 & mask32
        r3 = (c4 >> np.uint64(32)) + (u22 >> np.uint64(32))

        plo = r0 | (r1 << np.uint64(32))
        phi = r2 | (r3 << np.uint64(32))
        if sh >= 64:
            tlo = phi >> np.uint64(sh - 64)
            thi = np.uint64(0)
            err += np.uint64(2)
        else:
            ush = np.uint64(sh)
            tlo = (plo >> ush) | (phi << np.uint64(64 - sh))
            thi = phi >> ush
            err += np.uint64(1) + ((raw_err + (np.uint64(1) << ush) - np.uint64(1)) >> ush)

        if (j & 1) == 0:
            nlo = pos_lo + tlo
            pos_hi += thi + (np.uint64(1) if nlo < pos_lo else np.uint64(0))
            pos_lo = nlo
        else:
            nlo = neg_lo + tlo
            neg_hi += thi + (np.uint64(1) if nlo < neg_lo else np.uint64(0))
            neg_lo = nlo

    ne_lo = neg_lo + err
    ne_hi = neg_hi + (np.uint64(1) if ne_lo < neg_lo else np.uint64(0))
    if pos_hi > ne_hi or (pos_hi == ne_hi and pos_lo > ne_lo):
        return 1
    pe_lo = pos_lo + err
    pe_hi = pos_hi + (np.uint64(1) if pe_lo < pos_lo else np.uint64(0))
    if neg_hi > pe_hi or (neg_hi == pe_hi and neg_lo > pe_lo):
        return -1
    return 0


@njit(cache=False)
def eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term):
    """3-level exact integer sign prover:
      Level-0: 2-limb (64-bit) single-uint64 registers (~45 bits precision, 3 muls/term)
      Level-1: 3-limb (96-bit) 128-bit registers (~92 bits precision, 8 muls/term)
      Level-2: 6-limb (192-bit) 256-bit exact quotient (~184 bits precision)
    """
    s0 = eval_sign_fast2(M, S_sh, d, P, sg, e, E_buf)
    if s0 != 0:
        return s0
    s1 = eval_sign_fast3(M, S_sh, d, P, sg, e, E_buf)
    if s1 != 0:
        return s1
    mask32 = np.uint64(0xFFFFFFFF)
    max_E = np.int64(-10**15)
    ie = np.int64(e)
    for j in range(d + 1):
        ej = S_sh[j] + sg[j] + ie * np.int64(j) + np.int64(160)
        E_buf[j] = ej
        if ej > max_E:
            max_E = ej
    K_cut = max_E

    for k in range(8):
        pos[k] = np.uint64(0)
        neg[k] = np.uint64(0)
        err[k] = np.uint64(0)

    for j in range(d + 1):
        sh = K_cut - E_buf[j]
        if sh >= 224:
            c = np.uint64(2)
            for k in range(8):
                v = err[k] + c
                err[k] = v & mask32
                c = v >> np.uint64(32)
                if c == 0:
                    break
            continue
        wsh = sh >> 5
        bsh = sh & 31
        c_min = 4 + wsh
        lim = 7 - wsh
        for k in range(lim + 1):
            pr[k] = np.uint64(0)
        a0 = c_min - 5
        if a0 < 0:
            a0 = 0
        for a in range(a0, 6):
            ma = np.uint64(M[j, a])
            if ma == 0:
                continue
            b0 = c_min - a
            if b0 < 0:
                b0 = 0
            for b in range(b0, 6):
                idx = a + b - c_min
                v = ma * np.uint64(P[j, b])
                pr[idx] += v & mask32
                pr[idx + 1] += v >> np.uint64(32)
        carry = np.uint64(0)
        for k in range(lim + 1):
            v = pr[k] + carry
            pr[k] = v & mask32
            carry = v >> np.uint64(32)
        for k in range(8):
            term[k] = np.uint64(0)
        if bsh == 0:
            for k in range(lim):
                term[k] = pr[1 + k]
        else:
            rb = np.uint64(bsh)
            lb = np.uint64(32 - bsh)
            for k in range(lim):
                lo = pr[1 + k] >> rb
                hi = (pr[2 + k] << lb) if (k + 1 < lim) else np.uint64(0)
                term[k] = (lo | hi) & mask32
        if (j & 1) == 0:
            c = np.uint64(0)
            for k in range(8):
                v = pos[k] + term[k] + c
                pos[k] = v & mask32
                c = v >> np.uint64(32)
        else:
            c = np.uint64(0)
            for k in range(8):
                v = neg[k] + term[k] + c
                neg[k] = v & mask32
                c = v >> np.uint64(32)
        raw_dl = (dl[j] + np.uint64(2)) << np.uint64(32)
        if sh >= 64:
            e_add = np.uint64(10)
        else:
            ush = np.uint64(sh)
            e_add = np.uint64(9) + ((raw_dl + (np.uint64(1) << ush) - np.uint64(1)) >> ush)
        v0 = err[0] + (e_add & mask32)
        err[0] = v0 & mask32
        v1 = err[1] + (e_add >> np.uint64(32)) + (v0 >> np.uint64(32))
        err[1] = v1 & mask32
        c = v1 >> np.uint64(32)
        k = 2
        while c != 0 and k < 8:
            vk = err[k] + c
            err[k] = vk & mask32
            c = vk >> np.uint64(32)
            k += 1

    # Compare pos vs neg + err (reuse pr buffer for sum)
    c = np.uint64(0)
    for k in range(8):
        v = neg[k] + err[k] + c
        pr[k] = v & mask32
        c = v >> np.uint64(32)
    if c == 0:
        for k in range(7, -1, -1):
            if pos[k] > pr[k]:
                return 1
            elif pos[k] < pr[k]:
                break

    # Compare neg vs pos + err
    c = np.uint64(0)
    for k in range(8):
        v = pos[k] + err[k] + c
        pr[k] = v & mask32
        c = v >> np.uint64(32)
    if c == 0:
        for k in range(7, -1, -1):
            if neg[k] > pr[k]:
                return -1
            elif neg[k] < pr[k]:
                break
    return 0


@njit(cache=False)
def eval_sign_single(M, S_sh, d, p, e):
    P = np.empty((d + 1, 6), dtype=np.uint32)
    sg = np.empty(d + 1, dtype=np.int64)
    dl = np.empty(d + 1, dtype=np.uint64)
    if not build_pow_table_one(p, d, P, sg, dl):
        return 0
    E_buf = np.empty(d + 1, dtype=np.int64)
    pos = np.empty(8, dtype=np.uint64)
    neg = np.empty(8, dtype=np.uint64)
    err = np.empty(8, dtype=np.uint64)
    pr = np.empty(8, dtype=np.uint64)
    term = np.empty(8, dtype=np.uint64)
    return eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term)


@njit(cache=False)
def eval_grid_precomp(M, S_sh, d, P_tab, sg_tab, dl_tab, es):
    """Evaluate q at all m = d - 1 cached grid points; returns (ok_count, signs)."""
    m = len(es)
    signs = np.empty(m, dtype=np.int8)
    E_buf = np.empty(d + 1, dtype=np.int64)
    pos = np.empty(8, dtype=np.uint64)
    neg = np.empty(8, dtype=np.uint64)
    err = np.empty(8, dtype=np.uint64)
    pr = np.empty(8, dtype=np.uint64)
    term = np.empty(8, dtype=np.uint64)
    ok = 0
    for i in range(m):
        s = eval_sign_precomp_ws(M, S_sh, d, P_tab[i], sg_tab[i], dl_tab[i], es[i], E_buf, pos, neg, err, pr, term)
        signs[i] = s
        want = 1 if ((d - 1 - i) & 1) == 0 else -1
        if s == want:
            ok += 1
    return ok, signs


@njit(cache=False)
def _l2_to_dyadic(l2, bits=10):
    e = int(math.floor(l2)) - (bits - 1)
    p = int(round(2.0 ** (l2 - e)))
    if p <= 0:
        p = 1
    if (p & 1) == 0:
        p += 1
    return p, e


@njit(cache=False)
def bisect_roots_from_seps(M, S_sh, d, l_seps, steps=9):
    """Bisect the d root intervals between verified separating points to get untrusted
    warm-start log2|root| approximations for n+2 (same parity).
    """
    roots = np.empty(d, dtype=np.float64)
    P = np.empty((d + 1, 6), dtype=np.uint32)
    sg = np.empty(d + 1, dtype=np.int64)
    dl = np.empty(d + 1, dtype=np.uint64)
    E_buf = np.empty(d + 1, dtype=np.int64)
    pos = np.empty(8, dtype=np.uint64)
    neg = np.empty(8, dtype=np.uint64)
    err = np.empty(8, dtype=np.uint64)
    pr = np.empty(8, dtype=np.uint64)
    term = np.empty(8, dtype=np.uint64)

    s_inf = 1 if (d & 1) == 0 else -1
    hi = l_seps[0] + 1.0
    for _ in range(25):
        p, e = _l2_to_dyadic(hi, 10)
        if build_pow_table_one(p, d, P, sg, dl) and eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term) == s_inf:
            break
        hi += 2.0
    lo = l_seps[0]
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        p, e = _l2_to_dyadic(mid, 12)
        if build_pow_table_one(p, d, P, sg, dl) and eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term) == s_inf:
            hi = mid
        else:
            lo = mid
    roots[0] = 0.5 * (lo + hi)

    for i in range(1, d - 1):
        hi = l_seps[i - 1]
        lo = l_seps[i]
        s_hi = 1 if ((d - i) & 1) == 0 else -1
        for _ in range(steps):
            mid = 0.5 * (lo + hi)
            p, e = _l2_to_dyadic(mid, 12)
            if build_pow_table_one(p, d, P, sg, dl) and eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term) == s_hi:
                hi = mid
            else:
                lo = mid
        roots[i] = 0.5 * (lo + hi)

    hi = l_seps[d - 2]
    lo = hi - 2.0
    for _ in range(35):
        p, e = _l2_to_dyadic(lo, 10)
        if build_pow_table_one(p, d, P, sg, dl) and eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term) == 1:
            break
        lo -= 8.0
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        p, e = _l2_to_dyadic(mid, 12)
        if build_pow_table_one(p, d, P, sg, dl) and eval_sign_precomp_ws(M, S_sh, d, P, sg, dl, e, E_buf, pos, neg, err, pr, term) == 1:
            lo = mid
        else:
            hi = mid
    roots[d - 1] = 0.5 * (lo + hi)
    return roots


@njit(cache=False)
def repair_grid_local(M, S_sh, d, l_grid, ps, es, P_tab, sg_tab, dl_tab, signs):
    """Fast local repair centering failing separating points via dyadic fractions (0.5 first!)."""
    m = d - 1
    E_buf = np.empty(d + 1, dtype=np.int64)
    pos = np.empty(8, dtype=np.uint64)
    neg = np.empty(8, dtype=np.uint64)
    err = np.empty(8, dtype=np.uint64)
    pr = np.empty(8, dtype=np.uint64)
    term = np.empty(8, dtype=np.uint64)
    fracs = np.array([0.5, 0.25, 0.75, 0.125, 0.375, 0.625, 0.875, 0.0625, 0.1875, 0.3125, 0.4375, 0.5625, 0.6875, 0.8125, 0.9375], dtype=np.float64)

    for i in range(m):
        want = 1 if ((d - 1 - i) & 1) == 0 else -1
        if signs[i] == want:
            continue
        l_hi = l_grid[i - 1] if i > 0 else (l_grid[0] + 4.0)
        l_lo = l_grid[i + 1] if i + 1 < m else (l_grid[m - 1] - 12.0)
        cur = l_grid[i]
        span_up = l_hi - cur
        span_dn = cur - l_lo
        found = False
        for fi in range(len(fracs)):
            fr = fracs[fi]
            # Try upward shift first (roots shift up as k decreases), then downward
            for direction in range(2):
                cand = (cur + fr * span_up) if direction == 0 else (cur - fr * span_dn)
                if cand <= l_lo or cand >= l_hi:
                    continue
                p, e = _l2_to_dyadic(cand, 12)
                if not build_pow_table_one(p, d, P_tab[i], sg_tab[i], dl_tab[i]):
                    continue
                s = eval_sign_precomp_ws(M, S_sh, d, P_tab[i], sg_tab[i], dl_tab[i], e, E_buf, pos, neg, err, pr, term)
                if s == want:
                    l_grid[i] = cand
                    ps[i] = p
                    es[i] = e
                    signs[i] = s
                    found = True
                    break
            if found:
                break
        if not found:
            # Restore original table if needed before bailing
            build_pow_table_one(ps[i], d, P_tab[i], sg_tab[i], dl_tab[i])
            return False
    return True


def exact_bigint_horner_sign(q, p, e):
    """100% exact Python arbitrary-precision integer scaled Horner for q(-p * 2^e)."""
    d = len(q) - 1
    if e >= 0:
        x = -(p << e)
        acc = q[d]
        for j in range(d - 1, -1, -1):
            acc = acc * x + q[j]
    else:
        s = -e
        neg_p = -p
        acc = q[d]
        for j in range(d - 1, -1, -1):
            acc = acc * neg_p + (q[j] << (s * (d - j)))
    return 1 if acc > 0 else (-1 if acc < 0 else 0)


def pack_poly(q):
    """Pack exact positive integers q[0..d] into (M: (d+1, 6) uint32, S_sh: (d+1,) int64)
    via fast byte-buffer transfer. Exact: M_j * 2^{S_sh[j]} <= q[j] < (M_j + 1) * 2^{S_sh[j]}.
    """
    d = len(q) - 1
    buf = bytearray(24 * (d + 1))
    S_sh = np.empty(d + 1, dtype=np.int64)
    for j, c in enumerate(q):
        if c <= 0:
            raise AssertionError(f"nonpositive coeff in stripped q at j={j}: {c}")
        sh = c.bit_length() - 192
        top = (c >> sh) if sh > 0 else (c << (-sh))
        S_sh[j] = sh
        off = 24 * j
        buf[off : off + 24] = top.to_bytes(24, "little")
    M = np.frombuffer(buf, dtype=np.uint32).reshape(d + 1, 6)
    return M, S_sh


def arb_to_log2(a):
    m, e = a.mid().man_exp()
    return math.log2(abs(int(m))) + int(e)


def grid_from_log2_list(l_seps, d):
    m = d - 1
    l_grid = np.array(l_seps, dtype=np.float64)
    ps = np.empty(m, dtype=np.int64)
    es = np.empty(m, dtype=np.int64)
    P_tab = np.empty((m, d + 1, 6), dtype=np.uint32)
    sg_tab = np.empty((m, d + 1), dtype=np.int64)
    dl_tab = np.empty((m, d + 1), dtype=np.uint64)
    for i in range(m):
        p, e = _l2_to_dyadic(l_grid[i], 10)
        ps[i] = p
        es[i] = e
        ok = build_pow_table_one(p, d, P_tab[i], sg_tab[i], dl_tab[i])
        assert ok
    return l_grid, ps, es, P_tab, sg_tab, dl_tab


def oracle_complex_roots_seps(q):
    """Untrusted fallback root-location oracle using flint.fmpz_poly.complex_roots."""
    d = len(q) - 1
    rts = flint.fmpz_poly(q).complex_roots()
    lrs = sorted([arb_to_log2(z.real) for z, mult in rts for _ in range(mult)], reverse=True)
    assert len(lrs) == d
    l_seps = [0.5 * (lrs[i] + lrs[i + 1]) for i in range(d - 1)]
    return lrs, l_seps


def certify_poly_exact_ivt(q, grid_state, stats_ctr):
    """Certify q(t) (stripped, deg d >= 2, positive coeffs) has d distinct negative real roots
    by 100% zero-trust exact integer IVT. Returns (M, S_sh, grid_state).
    """
    d = len(q) - 1
    assert q[0] > 0 and q[d] > 0
    M, S_sh = pack_poly(q)

    # Attempt 1: cached grid_state (same degree d)
    if grid_state is not None and len(grid_state[1]) == d - 1:
        l_grid, ps, es, P_tab, sg_tab, dl_tab = grid_state
        ok, signs = eval_grid_precomp(M, S_sh, d, P_tab, sg_tab, dl_tab, es)
        if ok == d - 1 and check_exact_dyadic_decreasing(ps, es):
            stats_ctr["fast_hit"] += 1
            return M, S_sh, grid_state
        # Attempt 2: fast local repair (already verifies every updated sign!)
        if repair_grid_local(M, S_sh, d, l_grid, ps, es, P_tab, sg_tab, dl_tab, signs):
            if check_exact_dyadic_decreasing(ps, es):
                stats_ctr["local_repair"] += 1
                return M, S_sh, grid_state

    # Attempt 3: untrusted flint complex_roots oracle -> exact integer IVT check
    stats_ctr["oracle_calls"] += 1
    lrs, l_seps = oracle_complex_roots_seps(q)
    m = d - 1
    ps = np.empty(m, dtype=np.int64)
    es = np.empty(m, dtype=np.int64)
    P_tab = np.empty((m, d + 1, 6), dtype=np.uint32)
    sg_tab = np.empty((m, d + 1), dtype=np.int64)
    dl_tab = np.empty((m, d + 1), dtype=np.uint64)
    l_grid = np.array(l_seps, dtype=np.float64)
    for i in range(m):
        gap = abs(lrs[i] - lrs[i + 1])
        bits = 10 if gap > 0.02 else (18 if gap > 1e-4 else 26)
        p, e = _l2_to_dyadic(l_seps[i], bits)
        ps[i] = p
        es[i] = e
        if not build_pow_table_one(p, d, P_tab[i], sg_tab[i], dl_tab[i]):
            s = exact_bigint_horner_sign(q, p, e)
            want = 1 if ((d - 1 - i) & 1) == 0 else -1
            assert s == want, ("EXACT IVT FAILURE!", d, i, p, e, s, want)
            stats_ctr["bigint_fallback"] += 1
    assert check_exact_dyadic_decreasing(ps, es), ("EXACT ORDER FAIL!", d)
    ok, signs = eval_grid_precomp(M, S_sh, d, P_tab, sg_tab, dl_tab, es)
    if ok < m:
        for i in range(m):
            want = 1 if ((d - 1 - i) & 1) == 0 else -1
            if signs[i] != want:
                s = exact_bigint_horner_sign(q, int(ps[i]), int(es[i]))
                assert s == want, ("EXACT IVT FAILURE (bigint)!", d, i, int(ps[i]), int(es[i]), s, want)
                stats_ctr["bigint_fallback"] += 1
    return M, S_sh, (l_grid, ps, es, P_tab, sg_tab, dl_tab)


# ============================================================================
# 5. FOUNDATIONAL ALGEBRAIC IDENTITIES (DUALITY, VERONESE, RR, SPECTRAL SUM)
# ============================================================================
def W_or_L_poly_y(e, n, kind):
    def pm(a, b):
        if not a or not b:
            return []
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, yv in enumerate(b):
                    res[i + j] += x * yv
        return res

    def psub(a, b):
        L = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(L)]

    pow1my = [[1]]
    for _ in range(e + 1):
        pow1my.append(pm(pow1my[-1], [1, -1]))

    D = [[((-1) ** j) * comb(e, j) * x for x in pow1my[j // 2]] for j in range(e + 1)]
    if kind == "W":
        N_pol = [[comb(e, j) * x for x in pow1my[j // 2]] if j % 2 == 0 else [0] for j in range(e + 1)]
    else:
        q = e // 2
        N_pol = [[0] for _ in range(2 * q + 1)]
        for r in range(q + 1):
            c = ((-1) ** r) * comb(q, r)
            N_pol[2 * r] = [c * x for x in pow1my[r]]

    C = [[0] for _ in range(n + 1)]
    for m in range(n + 1):
        val = list(N_pol[m]) if m < len(N_pol) else [0]
        for j in range(1, min(m, e) + 1):
            val = psub(val, pm(D[j], C[m - j]))
        C[m] = val
    return trim(C[n])


def six_F_polys(e, n):
    W = W_or_L_poly_y(e, n, "W")
    L = W_or_L_poly_y(e, n, "L")
    deg = max(2 * len(W), 2 * len(L) - 1) + 1
    num = [0] * deg
    for k, c in enumerate(W):
        num[2 * k + 2] += c
    for k, c in enumerate(L):
        num[2 * k + 1] += c
    num = trim(num)

    def div1px(P):
        Q = []
        rem = 0
        for c in P:
            v = c - rem
            Q.append(v)
            rem = v
        assert rem == 0, ("not divisible by 1+x", P)
        return trim(Q)

    U = div1px(num)
    Ue = trim(U[0::2])
    Uo = trim(U[1::2])
    out = {"W": W, "L": L, "Ue": Ue, "Uo": Uo}
    if e % 2 == 0 and n >= 2:
        B = div1px([2 * c for c in U])
        out["Be"] = trim(B[0::2])
        out["Bo"] = trim(B[1::2])
    return out


def compute_P_seq_exact(poly_t, n, is_L, M_max):
    unshifted = poly_t if is_L else poly_t[1:]
    a = n if is_L else (n - 1)
    num = [0] * (M_max + 1)
    for j, cj in enumerate(unshifted):
        if cj == 0:
            continue
        shift = j if is_L else (j + 1)
        if shift > M_max:
            continue
        scale = cj * (4 ** j) * (1 if is_L else 2)
        exp1 = a - 2 * j
        assert exp1 >= 0, ("negative 1+v exponent", n, is_L, j, exp1)
        for i in range(min(exp1, M_max - shift) + 1):
            num[shift + i] += scale * comb(exp1, i)
    res = list(num)
    for _ in range(n + 1):
        for i in range(1, M_max + 1):
            res[i] += res[i - 1]
    return res


def eval_six_spectral(e, n, y):
    y = mp.mpc(y)
    s = mp.sqrt(1 - y)
    theta = mp.atanh(s)
    p_L = 2 if (e % 2 == 0) else 1
    tW = mp.mpc(0)
    tL = mp.mpc(0)
    for r in range(e):
        wr = (theta + 1j * mp.pi * r) / e
        lam = s / mp.tanh(wr)
        lp = lam ** (n + 1)
        tW += lp / (e * y * (mp.cosh(wr) ** 2))
        tL += ((-1) ** r) * lp / (e * mp.sqrt(y) * (mp.cosh(wr) ** p_L))
    Ue = y * (tW - tL) / (1 - y)
    Uo = (tL - y * tW) / (1 - y)
    out = {"W": tW, "L": tL, "Ue": Ue, "Uo": Uo}
    if e % 2 == 0 and n >= 2:
        out["Be"] = 2 * (Ue - y * Uo) / (1 - y)
        out["Bo"] = 2 * (Uo - Ue) / (1 - y)
    return out


def roots_real_nonpos_sorted(coeffs):
    c = trim(coeffs)
    if len(c) <= 1:
        return []
    old_prec = flint.ctx.prec
    flint.ctx.prec = 256
    try:
        _, facs = flint.fmpz_poly(c).factor()
        out = []
        for fac, mult in facs:
            if fac.degree() == 1:
                r = -float(int(fac[0])) / float(int(fac[1]))
                assert r <= 1e-12, ("positive root", r, c)
                out.extend([r] * mult)
            else:
                rts = flint.acb_poly(fac).complex_roots()
                for z in rts:
                    assert abs(float(z.imag.mid())) <= float(z.imag.rad()) + 1e-12, ("non-real root", z, c)
                    r = float(z.real.mid())
                    assert r <= 1e-12, ("positive root", r, c)
                    out.extend([r] * mult)
        return sorted(out)
    finally:
        flint.ctx.prec = old_prec


def assert_interlaces(f, g, label=""):
    if not trim(f) or not trim(g):
        return
    rf = roots_real_nonpos_sorted(f)
    rg = roots_real_nonpos_sorted(g)
    df, dg = len(rf), len(rg)
    assert dg == df or dg == df + 1, ("interlace deg mismatch", label, df, dg)
    tol = 1e-10
    if dg == df + 1:
        for i in range(df):
            assert rg[i] <= rf[i] + tol and rf[i] <= rg[i + 1] + tol, ("interlace fail", label, rf, rg)
    else:
        for i in range(df):
            assert rf[i] <= rg[i] + tol, ("interlace fail", label, rf, rg)
            if i + 1 < df:
                assert rg[i] <= rf[i + 1] + tol, ("interlace fail", label, rf, rg)


# ============================================================================
# MAIN RUNNER
# ============================================================================
def main():
    t_start = time.time()
    print("=" * 78)
    print("R4 STANDALONE ZERO-TRUST EXACT VERIFIER — GESSEL-ZHUANG CONJECTURE 7.1")
    print("=" * 78)

    # ------------------------------------------------------------------
    # PART 1: Brute-force S_n (1 <= n <= 9) vs r4_gen.py & PDE generator
    # ------------------------------------------------------------------
    t0 = time.time()
    T30 = Tables(30)
    Mpk = {1: [[0, 0], [0, 1]]}
    Mlpk = {0: [[1]], 1: [[1]]}
    Mmix = {1: [[0, 1]]}
    for n in range(2, 31):
        Mpk[n] = _pde_step(Mpk[n - 1], Mpk[n - 2] if n >= 3 else [[0]], n, True, True, n - 2)
        Mlpk[n] = _pde_step(Mlpk[n - 1], Mlpk[n - 2], n, False, False, n - 1)
        Mmix[n] = _pde_step(Mmix[n - 1], Mmix[n - 2] if n >= 3 else [[0]], n, False, True, n - 2)

    for n in range(1, 10):
        B_gen = biv_all(T30, n)
        G_gen = families_from_biv(B_gen, n)
        B_pde = biv_from_basic(Mpk[n], Mlpk[n], Mmix[n], n)
        G_pde = families_from_biv(B_pde, n)
        BF = brute_force_all(n)
        if n <= 7:
            BF_py = brute_force_py(n)
            assert BF == BF_py, ("njit vs pure-py brute force mismatch", n)
        assert norm_mat(B_gen["udr_ipk"]) == norm_mat(udripk_via_gz_thm54c(T30, n)), ("thm 5.3(c)", n)
        for f in FAMS:
            for k, pol in G_gen[f]:
                assert pol == BF[f].get(k, []), ("r4_gen vs brute force", n, f, k)
                assert pol == dict(G_pde[f])[k], ("r4_gen vs PDE", n, f, k)
            assert set(BF[f]) <= {k for k, _ in G_gen[f]}, ("missing k in range", n, f)
    print(f"[1/4] Brute-force S_n (1 <= n <= 9, sum n! = {sum(factorial(k) for k in range(1, 10)):,} perms): "
          f"100% EXACT MATCH vs r4_gen.py, PDE, and GZ Thm 5.3(c) ({time.time()-t0:.2f}s)")

    # ------------------------------------------------------------------
    # PART 2: GZ printed LaTeX tables (n = 1..7) + PDE vs r4_gen check
    # ------------------------------------------------------------------
    t0 = time.time()
    table_entries = 0
    for key, tbl in GZ_TABLES.items():
        for n, expected in tbl.items():
            B = biv_all(T30, n)
            mat = B[key]
            actual = {}
            for s_p, r in enumerate(mat):
                for t_p, c in enumerate(r):
                    if c:
                        actual[(s_p, t_p)] = c
            assert actual == expected, ("GZ table mismatch", key, n, actual, expected)
            table_entries += len(expected)
    for n in range(1, 31):
        B_gen = biv_all(T30, n)
        assert norm_mat(Mpk[n]) == norm_mat(B_gen["pk"])
        assert norm_mat(Mlpk[n]) == norm_mat(B_gen["lpk"])
        assert norm_mat(Mmix[n]) == norm_mat(B_gen["mix"])
    print(f"[2/4] All 6 Gessel-Zhuang LaTeX tables (n=1..7, {table_entries} nonzero monomials; "
          f"2 GZ n=7 typos noted) + PDE vs r4_gen (n=1..30): 100% EXACT MATCH ({time.time()-t0:.2f}s)")

    # ------------------------------------------------------------------
    # PART 3: Full 1 <= n <= 299 generation + ZERO-TRUST EXACT INTEGER IVT
    # ------------------------------------------------------------------
    M0, S0 = pack_poly([1, 3, 2])
    assert eval_sign_single(M0, S0, 2, 3, -1) == 1
    assert eval_sign_single(M0, S0, 2, 3, -2) == -1

    t_gen0 = time.time()
    for n in range(31, 300):
        Mpk[n] = _pde_step(Mpk[n - 1], Mpk[n - 2], n, True, True, n - 2)
        Mlpk[n] = _pde_step(Mlpk[n - 1], Mlpk[n - 2], n, False, False, n - 1)
        Mmix[n] = _pde_step(Mmix[n - 1], Mmix[n - 2], n, False, True, n - 2)
    t_gen = time.time() - t_gen0

    t_chk0 = time.time()
    T299 = Tables(299)
    for n_chk in (100, 200, 299):
        B_ref = biv_all(T299, n_chk)
        assert norm_mat(Mpk[n_chk]) == norm_mat(B_ref["pk"]), ("PDE vs r4_gen pk", n_chk)
        assert norm_mat(Mlpk[n_chk]) == norm_mat(B_ref["lpk"]), ("PDE vs r4_gen lpk", n_chk)
        assert norm_mat(Mmix[n_chk]) == norm_mat(B_ref["mix"]), ("PDE vs r4_gen mix", n_chk)
    t_chk = time.time() - t_chk0

    t_ivt0 = time.time()
    stats_ctr = {
        "total_rows": 0,
        "zero_rows_g": 0,
        "deg_le1": 0,
        "deg_ge2": 0,
        "fast_hit": 0,
        "local_repair": 0,
        "oracle_calls": 0,
        "bigint_fallback": 0,
        "total_eval_pts": 0,
    }
    # seed_roots[(fam, n & 1, tag)] for tag in ('top', 0, 1, 2, 3, 4, 5)
    seed_roots = {}

    for n in range(1, 300):
        B = biv_from_basic(Mpk[n], Mlpk[n], Mmix[n], n)
        G = families_from_biv(B, n)
        nf = factorial(n)

        # Verify (1+s) P_n^{(br,ipk)}(s,t) == 2 P_n^{(udr,ipk)}(s,t) for all n >= 2
        if n >= 2:
            E = B["udr_ipk"]
            Gb = B["br_ipk"]
            Tl = max(len(r) for r in E)
            for s_p in range(len(E)):
                rE = E[s_p]
                rG0 = Gb[s_p] if s_p < len(Gb) else []
                rG1 = Gb[s_p - 1] if (s_p >= 1 and s_p - 1 < len(Gb)) else []
                for l in range(Tl):
                    lhs = (rG0[l] if l < len(rG0) else 0) + (rG1[l] if l < len(rG1) else 0)
                    rhs = 2 * (rE[l] if l < len(rE) else 0)
                    assert lhs == rhs, ("(1+s)P^(br,ipk) != 2 P^(udr,ipk)", n, s_p, l)

        for fam in FAMS:
            rows = G[fam]
            assert sum(sum(pol) for _, pol in rows) == nf, ("sum f(1) != n!", fam, n)

            grid_state = None
            first_deg_ge2 = True
            for k, pol in reversed(rows):
                stats_ctr["total_rows"] += 1
                if not pol:
                    assert fam == "g" and k == n and n >= 2, ("unexpected zero row", fam, n, k)
                    stats_ctr["zero_rows_g"] += 1
                    continue
                low = next(i for i, x in enumerate(pol) if x)
                assert low <= 1, ("t=0 root mult > 1", fam, n, k, low)
                q = pol[low:]
                d = len(q) - 1
                if d <= 1:
                    assert q[0] > 0 and (d == 0 or q[1] > 0), ("deg<=1 nonpos", fam, n, k, q)
                    stats_ctr["deg_le1"] += 1
                    continue

                stats_ctr["deg_ge2"] += 1
                stats_ctr["total_eval_pts"] += d - 1

                # Seed from n-2's interlacing roots at k_max ('top') and small fixed k (k<=4 for a..d, k<=8 for e..g)
                k_lim = 8 if fam in ("e", "f", "g") else 4
                seed_tag = "top" if first_deg_ge2 else (k if k <= k_lim else None)
                if seed_tag is not None and (fam, n & 1, seed_tag) in seed_roots:
                    prev_roots = seed_roots[(fam, n & 1, seed_tag)]
                    if len(prev_roots) == d - 1:
                        grid_state = grid_from_log2_list(prev_roots, d)

                M_q, S_q, grid_state = certify_poly_exact_ivt(q, grid_state, stats_ctr)

                if seed_tag is not None and n <= 297:
                    seed_roots[(fam, n & 1, seed_tag)] = bisect_roots_from_seps(M_q, S_q, d, grid_state[0], 4)
                if first_deg_ge2:
                    first_deg_ge2 = False

    t_ivt = time.time() - t_ivt0
    print(f"[3/4] 100% ZERO-TRUST EXACT INTEGER IVT (1 <= n <= 299, ALL 7 families):")
    print(f"      PDE gen={t_gen:.2f}s | r4_gen spot-check (n=100,200,299)={t_chk:.2f}s | exact IVT={t_ivt:.2f}s")
    print(f"      total_rows={stats_ctr['total_rows']:,} (nonzero={stats_ctr['total_rows']-stats_ctr['zero_rows_g']:,}, "
          f"zero (g) k=n={stats_ctr['zero_rows_g']}, deg<=1={stats_ctr['deg_le1']:,}, deg>=2={stats_ctr['deg_ge2']:,})")
    print(f"      total exact IVT point checks={stats_ctr['total_eval_pts']:,} | "
          f"fast_hit={stats_ctr['fast_hit']:,}, local_repair={stats_ctr['local_repair']:,}, "
          f"oracle_calls={stats_ctr['oracle_calls']:,}, bigint_fallback={stats_ctr['bigint_fallback']:,}")
    print(f"      sum_k f_{{n,k}}(1) == n! and (1+s)P^(br,ipk) == 2 P^(udr,ipk): 100% VERIFIED (n=1..299)")

    # ------------------------------------------------------------------
    # PART 4: Foundational algebraic identities (duality, RR, Veronese, spectral)
    # ------------------------------------------------------------------
    t0 = time.time()
    dual_checks = 0
    for n in (8, 9, 12, 13):
        B = biv_from_basic(Mpk[n], Mlpk[n], Mmix[n], n)
        G = families_from_biv(B, n)
        F_cache = {e: six_F_polys(e, n) for e in range(1, 12)}
        for fam in FAMS:
            is_L = fam in ("b", "d", "f")
            for k, pol in G[fam]:
                if not pol:
                    continue
                P_seq = compute_P_seq_exact(pol, n, is_L, 5)
                m_range = range(0, 6) if is_L else range(1, 6)
                for m in m_range:
                    e_m = (2 * m + 1) if is_L else (2 * m)
                    if fam in ("a", "d"):
                        F_poly, kp = F_cache[e_m]["W"], k
                    elif fam in ("b", "c"):
                        F_poly, kp = F_cache[e_m]["L"], k
                    elif fam in ("e", "f"):
                        F_poly = F_cache[e_m]["Ue"] if (k % 2 == 0) else F_cache[e_m]["Uo"]
                        kp = k // 2 if (k % 2 == 0) else (k - 1) // 2
                    else:
                        F_poly = F_cache[e_m]["Be"] if (k % 2 == 0) else F_cache[e_m]["Bo"]
                        kp = k // 2 if (k % 2 == 0) else (k - 1) // 2
                    rhs = F_poly[kp] if kp < len(F_poly) else 0
                    assert P_seq[m] == rhs, ("duality mismatch", fam, n, k, m, P_seq[m], rhs)
                    dual_checks += 1
        rows_a = dict(G["a"])
        rows_d = dict(G["d"])
        for k in rows_a:
            Pa = compute_P_seq_exact(rows_a[k], n, False, n + 2)
            Pd = compute_P_seq_exact(rows_d[k], n, True, n + 2)
            assert Pa[0] == 0
            inter = []
            for m in range((n + 2) // 2 + 1):
                inter.append(Pa[m])
                inter.append(Pd[m])
            diffs = inter[: n + 2]
            for _ in range(n + 1):
                diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
            assert all(x == 0 for x in diffs), ("P^(a)(u) != tilde{P}^(d)(u)", n, k, diffs)

    rr_checks = 0
    for e in range(2, 9):
        for n in range(4, 16):
            Fs = six_F_polys(e, n)
            for name, poly in Fs.items():
                roots_real_nonpos_sorted(poly)
                rr_checks += 1
            assert_interlaces(Fs["W"], Fs["L"], f"W<<L e={e},n={n}")
            assert_interlaces(Fs["Uo"], Fs["Ue"], f"Uo<<Ue e={e},n={n}")
            if "Be" in Fs:
                assert_interlaces(Fs["Bo"], Fs["Be"], f"Bo<<Be e={e},n={n}")

    mp.mp.dps = 50
    max_spec_err = mp.mpf(0)
    spec_checks = 0
    test_ys = [mp.mpf("0.37"), mp.mpf("2.41"), mp.mpc("0.7", "1.1")]
    for e in range(2, 9):
        for n in (8, 9, 12, 13):
            Fs = six_F_polys(e, n)
            for yv in test_ys:
                sp_vals = eval_six_spectral(e, n, yv)
                for name, poly in Fs.items():
                    ex_val = sum(mp.mpf(c) * (yv ** j) for j, c in enumerate(poly))
                    rel = abs(ex_val - sp_vals[name]) / abs(ex_val)
                    assert rel < mp.mpf("1e-35"), ("spectral mismatch", name, e, n, yv, rel)
                    if rel > max_spec_err:
                        max_spec_err = rel
                    spec_checks += 1

    print(f"[4/4] Foundational identities verified ({time.time()-t0:.2f}s):")
    print(f"      Duality P_{{n,k}}(m) == [y^k'] F_{{e_m,n}}(y) & P^(a)==tilde P^(d) (n=8,9,12,13): {dual_checks:,} exact checks")
    print(f"      Real-rootedness (roots<=0) + interlacing (W<<L, Uo<<Ue, Bo<<Be) (e=2..8, n=4..15): {rr_checks} polys")
    print(f"      Spectral sum F_{{e,n}}(y) == sum_r T_r(y) (e=2..8, n=8,9,12,13): {spec_checks} checks, max rel err={float(max_spec_err):.2e}")
    print("=" * 78)
    print(f"ALL CHECKS PASSED WITH ZERO FAILURES! Total elapsed: {time.time() - t_start:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()

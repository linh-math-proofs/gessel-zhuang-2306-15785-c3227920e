"""r4_gen.py -- Researcher R4 (Session 2). STANDALONE exact generator for all 7 families (a)-(g)
of Gessel-Zhuang Conjecture 7.1 (arXiv:2306.15785, FMS 12 (2024) e93).  ZERO imports from pi_s1.

Conventions (verbatim from two-sided.tex, Section 7, label c-rr):
  (a) [s^{k+1}] P^{(pk,ipk)}(s,t)   = sum_{pk=k}  t^{ipk+1},   0 <= k <= floor((n-1)/2)
  (b) [s^k]     P^{(lpk,ilpk)}(s,t) = sum_{lpk=k} t^{ilpk},    0 <= k <= floor(n/2)
  (c) [s^k]     P^{(pk,ilpk)}(t,s)  = sum_{lpk=k} t^{ipk+1},   0 <= k <= floor(n/2)
  (d) [s^{k+1}] P^{(pk,ilpk)}(s,t)  = sum_{pk=k}  t^{ilpk},    0 <= k <= floor((n-1)/2)
  (e) [s^k]     P^{(udr,ipk)}(s,t)  = sum_{udr=k} t^{ipk+1},   1 <= k <= n
  (f) [s^k]     P^{(udr,ilpk)}(s,t) = sum_{udr=k} t^{ilpk},    1 <= k <= n
  (g) [s^k]     P^{(br,ipk)}(s,t)   = sum_{br=k}  t^{ipk+1},   1 <= k <= n
with P^{(pk,ipk)} = sum s^{pk+1} t^{ipk+1}, P^{(lpk,ilpk)} = sum s^{lpk} t^{ilpk},
P^{(lpk,ipk)} = sum s^{lpk} t^{ipk+1}, P^{(pk,ilpk)}(s,t) := sum s^{pk+1} t^{ilpk} = P^{(lpk,ipk)}(t,s)
(inversion pi -> pi^{-1}), P^{(udr,ipk)} = sum s^{udr} t^{ipk+1}, P^{(udr,ilpk)} = sum s^{udr} t^{ilpk},
P^{(br,ipk)} = sum s^{br} t^{ipk+1}.

Generation (all exact integer arithmetic, flint.fmpz_mat rank-J products, exact division asserted):
  M_pk   := P^{(pk,ipk)}(s,t)   = (1/n!) sum_j d(n,j) [(1-s)^{(n-j)/2} P_j^pk(s)] [(1-t)^{(n-j)/2} P_j^pk(t)]   [GZ Thm 3.4 t-pkprod]
  M_lpk  := P^{(lpk,ilpk)}(s,t) = (1/n!) sum_j e(n,j) [(1-s)^{(n-j)/2} P_j^lpk(s)] [(1-t)^{(n-j)/2} P_j^lpk(t)] [GZ Thm 4.4 t-lpkilpkprod]
  M_mix  := P^{(lpk,ipk)}(s,t)  = (1/n!) sum_j d(n,j) [(1-s)^{(n-j)/2} P_j^lpk(s)] [(1-t)^{(n-j)/2} P_j^pk(t)]  [GZ Thm 4.8 (unlabelled)]
  E := P^{(udr,ipk)}  = [M_pk(s^2,t)  + s M_mix(s^2,t)] / (1+s)          (Lemma U2 of r4_proof_foundations.md)
  F := P^{(udr,ilpk)} = [M_mixT(s^2,t) + s M_lpk(s^2,t)] / (1+s),  M_mixT(s,t) = M_mix(t,s) = P^{(pk,ilpk)}(s,t)
  G := P^{(br,ipk)}   = 2E/(1+s)  for n >= 2,  G = s t for n = 1                 (Lemma U3)
E is ALSO cross-checked against GZ Thm 5.4(c) (t-udripk) with the independent udr polynomials.
"""
from math import comb, factorial
import flint

FAMS = "abcdefg"


# ---------------------------------------------------------------- small poly helpers (lists, low->high)
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pmul(a, b):
    if not a or not b:
        return []
    return [int(c) for c in (flint.fmpz_poly(a) * flint.fmpz_poly(b)).coeffs()]


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def one_minus_pow(m, sq=False):
    """(1-x)^m, or (1-x^2)^m if sq."""
    c = [(-1) ** i * comb(m, i) for i in range(m + 1)]
    if not sq:
        return c
    r = [0] * (2 * m + 1)
    for i, x in enumerate(c):
        r[2 * i] = x
    return r


# ---------------------------------------------------------------- univariate tables
class Tables:
    """d(n,k), e(n,k) (GZ Sec. 2.5), Eulerian A_n(t)=sum t^{des+1} (A_0=1), type-B Eulerian B_n(t)=sum t^{des_B},
    peak P_n^pk(t)=sum t^{pk+1}, left peak P_n^lpk(t)=sum t^{lpk}, up-down runs P_n^udr(t)=sum t^{udr}."""

    def __init__(self, N):
        self.N = N
        d = [[0] * (N + 2) for _ in range(N + 2)]
        e = [[0] * (N + 2) for _ in range(N + 2)]
        d[0][0] = e[0][0] = 1
        d[1][1] = e[1][1] = 1
        for n in range(1, N):
            for k in range(0, n + 2):
                d[n + 1][k] = (d[n][k - 1] if k else 0) + n * (n - 1) * d[n - 1][k]
                e[n + 1][k] = (e[n][k - 1] if k else 0) + n * e[n - 1][k] + n * (n - 1) * e[n - 1][k]
        self.d, self.e = d, e
        # peak counts P(n,k)=(2k+2)P(n-1,k)+(n-2k)P(n-1,k-1)
        pk = {1: [1]}
        for n in range(2, N + 1):
            prev = pk[n - 1]
            cur = [0] * (len(prev) + 1)
            for k in range(len(cur)):
                cur[k] = (2 * k + 2) * (prev[k] if k < len(prev) else 0) + \
                         ((n - 2 * k) * prev[k - 1] if 1 <= k <= len(prev) else 0)
            pk[n] = trim(cur)
        self.Ppk = {n: [0] + v for n, v in pk.items()}
        # left peak counts L(n,k)=(2k+1)L(n-1,k)+(n-2k+1)L(n-1,k-1)
        lp = {0: [1]}
        for n in range(1, N + 1):
            prev = lp[n - 1]
            cur = [0] * (len(prev) + 1)
            for k in range(len(cur)):
                cur[k] = (2 * k + 1) * (prev[k] if k < len(prev) else 0) + \
                         ((n - 2 * k + 1) * prev[k - 1] if 1 <= k <= len(prev) else 0)
            lp[n] = trim(cur)
        self.Plpk = lp
        # Eulerian
        A = {0: [1]}
        Eu = [1]
        A[1] = [0, 1]
        for n in range(2, N + 1):
            new = [0] * n
            for j in range(n):
                new[j] = (j + 1) * (Eu[j] if j < len(Eu) else 0) + ((n - j) * Eu[j - 1] if j >= 1 else 0)
            Eu = new
            A[n] = [0] + Eu
        self.A = A
        B = {0: [1]}
        Bc = [1]
        for n in range(1, N + 1):
            new = [0] * (n + 1)
            for k in range(n + 1):
                new[k] = (2 * k + 1) * (Bc[k] if k < len(Bc) else 0) + ((2 * n - 2 * k + 1) * Bc[k - 1] if k >= 1 else 0)
            Bc = new
            B[n] = Bc
        self.B = B
        # udr counts u(n,k) = k u(n-1,k) + u(n-1,k-1) + (n-k+1) u(n-1,k-2)
        U = {1: [0, 1]}
        for n in range(2, N + 1):
            prev = U[n - 1]
            cur = [0] * (n + 1)
            for k in range(1, n + 1):
                cur[k] = k * (prev[k] if k < len(prev) else 0) + (prev[k - 1] if k - 1 < len(prev) else 0) + \
                         ((n - k + 1) * prev[k - 2] if 0 <= k - 2 < len(prev) else 0)
            U[n] = trim(cur)
        self.Pudr = U


# ---------------------------------------------------------------- bivariate generation
def _rank_sum(n, terms, rows=None):
    """(1/n!) * sum_j a_j(s) b_j(t) with integer weights folded into a_j; returns list of rows (coeff lists in t)."""
    S = max(len(a) for a, _ in terms)
    if rows is not None:
        S = min(S, rows)
    T = max(len(b) for _, b in terms)
    M = len(terms)
    Ae = [0] * (S * M)
    Be = [0] * (M * T)
    for j, (a, b) in enumerate(terms):
        for i in range(min(S, len(a))):
            if a[i]:
                Ae[i * M + j] = a[i]
        for l, y in enumerate(b):
            if y:
                Be[j * T + l] = y
    C = flint.fmpz_mat(S, M, Ae) * flint.fmpz_mat(M, T, Be)
    f = factorial(n)
    out = []
    for i in range(S):
        row = []
        for l in range(T):
            q, r = divmod(int(C[i, l]), f)
            assert r == 0, ("non-integral product formula", n, i, l)
            row.append(q)
        out.append(row)
    return out


def biv_basic(T, n):
    """Return (M_pk, M_lpk, M_mix) as lists of rows; row index = power of s, entries = coeffs in t."""
    ap = {}  # (1-x)^{(n-j)/2} P_j^pk(x)
    al = {}  # (1-x)^{(n-j)/2} P_j^lpk(x)
    for j in range(0, n + 1):
        if (n - j) % 2:
            continue
        h = (n - j) // 2
        if j >= 1:
            ap[j] = pmul(one_minus_pow(h), T.Ppk[j])
        al[j] = pmul(one_minus_pow(h), T.Plpk[j])
    t_pk = [([T.d[n][j] * x for x in ap[j]], ap[j]) for j in ap if T.d[n][j]]
    t_lpk = [([T.e[n][j] * x for x in al[j]], al[j]) for j in al if T.e[n][j]]
    t_mix = [([T.d[n][j] * x for x in al[j]], ap[j]) for j in ap if T.d[n][j]]
    return _rank_sum(n, t_pk), _rank_sum(n, t_lpk), _rank_sum(n, t_mix)


def transpose(M):
    if not M:
        return []
    T = max(len(r) for r in M)
    return [[(M[i][l] if l < len(M[i]) else 0) for i in range(len(M))] for l in range(T)]


def div_1ps(N):
    """Exact division of N(s,t) = sum_k N[k](t) s^k by (1+s). Asserts zero remainder."""
    Tl = max(len(r) for r in N)
    rows = [list(r) + [0] * (Tl - len(r)) for r in N]
    Q = []
    prev = [0] * Tl
    for r in rows:
        cur = [x - y for x, y in zip(r, prev)]
        Q.append(cur)
        prev = cur
    assert all(x == 0 for x in prev), "1+s does not divide"
    return Q[:-1]


def interleave_sq(Meven, Modd):
    """Rows of Meven(s^2,t) + s*Modd(s^2,t)."""
    K = max(2 * len(Meven) - 1, 2 * len(Modd))
    Tl = max([len(r) for r in Meven] + [len(r) for r in Modd])
    out = [[0] * Tl for _ in range(K)]
    for i, r in enumerate(Meven):
        for l, x in enumerate(r):
            out[2 * i][l] += x
    for i, r in enumerate(Modd):
        for l, x in enumerate(r):
            out[2 * i + 1][l] += x
    return out


def biv_all(T, n):
    """Exact bivariate matrices for all needed two-sided distributions at n (rows indexed by power of s)."""
    Mpk, Mlpk, Mmix = biv_basic(T, n)
    E = div_1ps(interleave_sq(Mpk, Mmix))           # P^{(udr,ipk)}
    MmixT = transpose(Mmix)                          # P^{(pk,ilpk)}(s,t)
    F = div_1ps(interleave_sq(MmixT, Mlpk))         # P^{(udr,ilpk)}
    if n >= 2:
        G = div_1ps([[2 * x for x in r] for r in E])  # P^{(br,ipk)}
    else:
        G = [[0, 0], [0, 1]]
    return {"pk": Mpk, "lpk": Mlpk, "mix": Mmix, "mixT": MmixT, "udr_ipk": E, "udr_ilpk": F, "br_ipk": G}


def row(M, i):
    return trim(M[i]) if 0 <= i < len(M) else []


def families_from_biv(B, n):
    """Return {fam: [(k, coeff list in t), ...]} for all admissible k (verbatim ranges)."""
    out = {}
    out["a"] = [(k, row(B["pk"], k + 1)) for k in range(0, (n - 1) // 2 + 1)]
    out["b"] = [(k, row(B["lpk"], k)) for k in range(0, n // 2 + 1)]
    out["c"] = [(k, row(B["mix"], k)) for k in range(0, n // 2 + 1)]
    out["d"] = [(k, row(B["mixT"], k + 1)) for k in range(0, (n - 1) // 2 + 1)]
    out["e"] = [(k, row(B["udr_ipk"], k)) for k in range(1, n + 1)]
    out["f"] = [(k, row(B["udr_ilpk"], k)) for k in range(1, n + 1)]
    out["g"] = [(k, row(B["br_ipk"], k)) for k in range(1, n + 1)]
    return out


def udripk_via_gz_thm54c(T, n):
    """Independent cross-check: GZ Thm 5.4(c): P^{(udr,ipk)} = (1/n!) sum_j d(n,j) ((1-s^2)(1-t))^{(n-j)/2} P_j^udr(s) P_j^pk(t)."""
    terms = []
    for j in range(1, n + 1):
        if (n - j) % 2 or not T.d[n][j]:
            continue
        h = (n - j) // 2
        a = pmul(one_minus_pow(h, sq=True), T.Pudr[j])
        b = pmul(one_minus_pow(h), T.Ppk[j])
        terms.append(([T.d[n][j] * x for x in a], b))
    return _rank_sum(n, terms)

"""r1_probe1_top2_moments.py
Derive (sympy) the exact top-2 coefficients of all 6 kinds F in {W,L,Ue,Uo,Be,Bo} as explicit
linear combinations of the exact finite trigonometric moments
    A_j = sum_{r=0}^{e-1} h_W^{(j)}(x_r),      h_W(b) = cos(b)^(n-1) / sin(b)^(n+1)
    B_j = sum_{r=0}^{e-1} (-1)^r h_L^{(j)}(x_r), h_L(b) = cos(b)^(n+1-p) / sin(b)^(n+1), p = 2 (e even), 1 (e odd)
    x_r = (2r+1) pi / (2e),
and verify numerically against exact integer polynomials for n = 30, 31 and e = 2..13.
"""
import os, sys, math
import sympy as sp
import mpmath as mp

W1 = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "pi_s1"))
if W1 not in sys.path:
    sys.path.insert(0, W1)
from r1_probe15_verify_identities import W_or_L_poly_x
from w2_r1_probe5_real_rooted_in_x import U_and_B_poly_x

DEG = {"W": lambda n: (n - 1) // 2, "L": lambda n: n // 2, "Ue": lambda n: n // 2,
       "Uo": lambda n: (n - 1) // 2, "Be": lambda n: (n - 1) // 2, "Bo": lambda n: (n - 2) // 2}


def derive(parity):
    """parity = 1 (n odd) or 0 (n even). Returns dict kind -> (c_top, c_top1) sympy exprs in A0..A3,B0..B3,nn,e."""
    nn, e, s = sp.symbols("n e s", positive=True)
    A = sp.symbols("A0:4"); B = sp.symbols("B0:4")
    dl = sp.asin(s)
    ORD = 7
    SW = sum(A[j] * (-dl / e) ** j / sp.factorial(j) for j in range(4))
    SL = sum(B[j] * (-dl / e) ** j / sp.factorial(j) for j in range(4))
    if parity == 1:  # n odd: A_odd = B_even = 0
        SW = SW.subs({A[1]: 0, A[3]: 0}); SL = SL.subs({B[0]: 0, B[2]: 0})
    else:
        SW = SW.subs({A[0]: 0, A[2]: 0}); SL = SL.subs({B[1]: 0, B[3]: 0})
    z = s ** 2
    pref = sp.series((1 - z) ** ((nn + 1) / 2), s, 0, ORD).removeO()
    # W(1/z) = (1/e) pref * s^(1-n) SW ; L(1/z) = (1/e) pref * s^(-n) SL.
    # Factor s^(-n): write s^(1-n) = s^(-n) * s.  Work with Wt = s^n W, Lt = s^n L (Laurent-free).
    Wt = sp.expand(sp.series(pref * s * SW / e, s, 0, ORD).removeO())
    Lt = sp.expand(sp.series(pref * SL / e, s, 0, ORD).removeO())
    inv1mz = sum(z ** i for i in range(4))
    kinds = {}
    kinds["W"] = Wt
    kinds["L"] = Lt
    Ue = sp.expand(sp.series((Lt - Wt) * inv1mz, s, 0, ORD).removeO())
    Uo = sp.expand(sp.series((Wt - z * Lt) * inv1mz, s, 0, ORD).removeO())
    Be = sp.expand(sp.series(2 * (Uo - z * Ue) * inv1mz, s, 0, ORD).removeO())
    Bo = sp.expand(sp.series(2 * z * (Ue - Uo) * inv1mz, s, 0, ORD).removeO())
    kinds.update({"Ue": Ue, "Uo": Uo, "Be": Be, "Bo": Bo})
    out = {}
    for kind, ex in kinds.items():
        # F(1/z) = s^(-n) * ex ;  F(y) = sum_i f_i y^i = sum_i f_i z^(-i) = sum_i f_i s^(-2i)
        # so s^(-n) ex has terms s^(j - n); coefficient of z^(-D) is coeff of s^(n - 2D) in ex.
        nval = 31 if parity == 1 else 30
        D = DEG[kind](nval)
        p0 = nval - 2 * D  # power of s for top coefficient
        c0 = sp.simplify(ex.coeff(s, p0))
        c1 = sp.simplify(ex.coeff(s, p0 + 2))
        # sanity: lower powers vanish
        for q in range(0, p0):
            assert sp.simplify(ex.coeff(s, q)) == 0, (kind, parity, q, ex.coeff(s, q))
        out[kind] = (c0, c1, p0)
    return out, (nn, e, A, B)


def h_derivs(n, e, which):
    """mpmath exact moments A_j (which='W') or B_j (which='L'), j = 0..3."""
    p = 2 if e % 2 == 0 else 1
    def hW(b): return mp.cos(b) ** (n - 1) / mp.sin(b) ** (n + 1)
    def hL(b): return mp.cos(b) ** (n + 1 - p) / mp.sin(b) ** (n + 1)
    res = []
    for j in range(4):
        acc = mp.mpf(0)
        for r in range(e):
            xr = (2 * r + 1) * mp.pi / (2 * e)
            if which == "W":
                acc += mp.diff(hW, xr, j)
            else:
                acc += ((-1) ** r) * mp.diff(hL, xr, j)
        res.append(acc)
    return res


def exact_top2(kind, e, n):
    W = W_or_L_poly_x(e, n, "W"); L = W_or_L_poly_x(e, n, "L")
    if kind == "W": P = W
    elif kind == "L": P = L
    else:
        U, B = U_and_B_poly_x(e, n)
        if kind in ("Ue", "Uo"):
            P = [U[i] for i in range(0 if kind == "Ue" else 1, len(U), 2)]
        else:
            if B is None: return None
            P = [B[i] for i in range(0 if kind == "Be" else 1, len(B), 2)]
    while len(P) > 1 and P[-1] == 0: P.pop()
    D = DEG[kind](n)
    assert len(P) - 1 == D, (kind, e, n, len(P) - 1, D)
    return P[D], P[D - 1]


def main():
    mp.mp.dps = 40
    for parity in (1, 0):
        out, (nn, e_s, A, B) = derive(parity)
        n = 31 if parity == 1 else 30
        print(f"=== n {'odd' if parity else 'even'} ===")
        for kind, (c0, c1, p0) in out.items():
            print(f"  {kind}: c_D   = {c0}")
            print(f"  {kind}: c_D-1 = {c1}")
        maxrel = 0.0
        for e in range(2, 14):
            Aj = h_derivs(n, e, "W"); Bj = h_derivs(n, e, "L")
            sub = {nn: n, e_s: e}
            sub.update({A[j]: Aj[j] for j in range(4)}); sub.update({B[j]: Bj[j] for j in range(4)})
            for kind, (c0, c1, p0) in out.items():
                if kind in ("Be", "Bo") and e % 2 == 1:
                    continue
                ex = exact_top2(kind, e, n)
                if ex is None: continue
                v0 = mp.mpf(sp.N(c0.subs(sub), 40)); v1 = mp.mpf(sp.N(c1.subs(sub), 40))
                r0 = abs(v0 - ex[0]) / abs(ex[0]); r1 = abs(v1 - ex[1]) / abs(ex[1])
                maxrel = max(maxrel, float(r0), float(r1))
                if r0 > 1e-20 or r1 > 1e-20:
                    print("   MISMATCH", kind, e, n, ex, float(v0), float(v1))
        print(f"  max rel err vs exact integer top-2 coefficients (e=2..13): {maxrel:.2e}")


if __name__ == "__main__":
    main()

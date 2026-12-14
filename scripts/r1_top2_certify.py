"""r1_top2_certify.py  --  Track R1, Session 2, Deliverable 2.

RIGOROUS ALL-n >= 300 PRIMAL CERTIFICATE ON THE TOP-2 SLICES k' in {D-1, D} FOR ALL 6 KINDS
(W, L, Ue, Uo, Be, Bo), BOTH e-parities (e_off = 0, 1), BOTH n-parities  ==> all 7 families (a)-(g).

Pipeline (every numerical step below is interval arithmetic, mpmath.iv, outward rounded):
  1. Exact identity (Lemma T0): c_F(e) := [y^{k'}] F_{e,n}(y) = explicit linear combination of the finite moments
         A_j = sum_r h_W^{(j)}(x_r),  B_j = sum_r (-1)^r h_L^{(j)}(x_r),  x_r = (2r+1)pi/(2e)
     (formulas derived by sympy in r1_probe1_top2_moments.py and re-derived here; checked vs exact integers).
  2. Pair approximation:  A_j -> 2 h_W^{(j)}(x_0), B_j -> 2 h_L^{(j)}(x_0) gives c_pair(e) = 2 h_L(x_0) Q(n,e,x_0),
     Q = Laurent polynomial in (e, t = tan x_0, sec x_0) with polynomial-in-n coefficients.
     Remainder (Lemma T2): |c - c_pair| <= eps * c_pair, eps <= Omega n^d 3^{-(n+1)}  (all e >= 4; eps = 0 for e <= 3).
  3. Write L(e) = log c_pair(e) = (n+1) phi(e) + psi(e), phi(e) = log cot(pi/(2e)), psi = log 2 - p log cos x0 + log Q.
     Lemma T1: -e^2 phi''(e) = G(pi/e) >= 1.  Lemma T3 (monomial-weights): |D psi| <= B, (D^2 - D) psi <= C
     with D = e d/de, uniformly in e >= e_min, n >= 300.  Hence -L''(e) >= nu/e^2, nu := n + 1 - C.
  4. Lemma T4 (chord-slope certificate): if nu/(e_m+2)^2 >= lam* then the odd-pairing sum is
         <= (1+eps)/(1-eps) * [ sum_{j odd} e^{-2 lam* j^2} + sum_{j odd} e^{-2 lam* R_j(4)} ] < 1.
  5. M_0^top(n) := max{m : e_m + 2 <= sqrt(nu/lam*)}; eta_{M_0} <= 1.6 sqrt(n) for all n >= 300 (interval sweep in
     tau = n^{-1/2} on the compact [0, 300^{-1/2}]).
"""
import os, sys, math, time
import sympy as sp
import mpmath as mp
from mpmath import iv

S2 = os.path.dirname(os.path.abspath(__file__))
if S2 not in sys.path:
    sys.path.insert(0, S2)
from r1_probe1_top2_moments import derive, h_derivs, exact_top2, DEG

iv.prec = 120
mp.mp.dps = 40
N_MIN = 300
LAM_STAR = mp.mpf("0.37")

KINDS = [("W", 0, "a"), ("W", 1, "d"), ("L", 0, "c"), ("L", 1, "b"),
         ("Ue", 0, "e"), ("Uo", 0, "e"), ("Ue", 1, "f"), ("Uo", 1, "f"), ("Be", 0, "g"), ("Bo", 0, "g")]

nS, eS, tS, secS = sp.symbols("n e t sec", positive=True)


def q_list(alpha, beta, jmax=3):
    """q_j = h^{(j)}/h for h = cos^alpha / sin^beta, as polynomials in t = tan x and 1/t."""
    q1 = -alpha * tS - beta / tS
    qs = [sp.Integer(1)]
    for _ in range(jmax):
        qj = qs[-1]
        qs.append(sp.expand(q1 * qj + sp.diff(qj, tS) * (1 + tS ** 2)))
    return qs


def build_cases():
    cases = []
    for parity in (1, 0):
        out, (nn, e_s, A, B) = derive(parity)
        for kind, e_off, fam in KINDS:
            p = 2 if e_off == 0 else 1
            qW = q_list(nS - 1, nS + 1)
            qL = q_list(nS + 1 - p, nS + 1)
            secfac = secS ** (2 - p)
            for sl, idx in (("D", 0), ("D-1", 1)):
                cexpr = out[kind][idx]
                cexpr = cexpr.subs({nn: nS, e_s: eS})
                # linear coefficients a_j, b_j
                a = [sp.expand(sp.diff(cexpr, A[j])) for j in range(4)]
                b = [sp.expand(sp.diff(cexpr, B[j])) for j in range(4)]
                Q = sp.expand(sum(a[j] * secfac * qW[j] + b[j] * qL[j] for j in range(4)))
                cases.append(dict(kind=kind, e_off=e_off, fam=fam, parity=parity, slice=sl, p=p,
                                  Q=Q, a=a, b=b))
    return cases


def monomials(Q):
    """Return list of (w(n) sympy poly expr, beta, gamma, eps) with Q = sum w * e^beta t^gamma sec^eps."""
    d = {}
    for term in sp.Add.make_args(sp.expand(Q)):
        c, rest = term.as_independent(eS, tS, secS)
        pw = sp.Poly(rest * eS ** 20 * tS ** 20, eS, tS, secS)  # shift to make powers nonneg
        assert len(pw.terms()) == 1
        (be, ga, ep), cc = pw.terms()[0]
        key = (be - 20, ga - 20, ep)
        d[key] = sp.expand(d.get(key, 0) + c * cc)
    res = []
    for (be, ga, ep), w in d.items():
        w = sp.expand(w)
        if w != 0:
            res.append((w, be, ga, ep))
    return res


def poly_tau_interval(w, deg_ref):
    """Interval of w(n)/n^deg_ref over n >= N_MIN, via tau = 1/n in [0, 1/N_MIN]."""
    P = sp.Poly(w, nS)
    assert P.degree() <= deg_ref, (w, deg_ref)
    tau = iv.mpf([0, mp.mpf(1) / N_MIN])
    acc = iv.mpf(0)
    for (k,), c in P.terms():
        acc += iv.mpf(sp.Rational(c).p) / iv.mpf(sp.Rational(c).q) * tau ** (deg_ref - k)
    return acc


def x_consts(e_min):
    x = iv.pi / (2 * e_min)
    g1max = 2 * x / iv.sin(2 * x)
    dg1max = g1max * (1 - 2 * x * iv.cos(2 * x) / iv.sin(2 * x))
    xt = x * iv.tan(x)
    dxt = x * iv.tan(x) + x * x / iv.cos(x) ** 2
    tx = iv.tan(x) / x
    sec = 1 / iv.cos(x)
    return dict(x=x, G1=g1max, DG1=dg1max, XT=xt, DXT=dxt, TX=tx, SEC=sec)


def ivhull(vals):
    lo = min(v.a for v in vals); hi = max(v.b for v in vals)
    return iv.mpf([lo, hi])


def classify(case, X, pos_to_rest=True):
    """Split monomials of Q into Q_+ (positive, kept exactly) and Rest (|Rest| <= theta Q_+)."""
    mons = monomials(case["Q"])
    allm = []
    for (w, be, ga, ep) in mons:
        dg = sp.Poly(w, nS).degree()
        lead = poly_tau_interval(w, dg)
        assert lead.a > 0 or lead.b < 0, ("sign undetermined", case["kind"], w)
        allm.append((w, be, ga, ep, dg, lead.a > 0))
    posm = [m for m in allm if m[5]]
    ref = min(posm, key=lambda m: (m[2] - m[1], -m[4]))
    wr_, br_, gr_, er_, dr_, _ = ref
    plus, rest = [], []
    theta = iv.mpf(0)
    for m in allm:
        w, be, ga, ep, dg, ispos = m
        if m is ref:
            plus.append(m); continue
        dB, dGm, dE = be - br_, ga - gr_, ep - er_
        xpow = dGm - dB
        dominated = xpow >= 0 and dg <= dr_ and not (xpow == 0 and dg == dr_)
        if dominated and (pos_to_rest or not ispos):
            wr = abs(poly_tau_interval(w, dr_)) / poly_tau_interval(wr_, dr_)
            fx = (iv.pi / 2) ** dB * (X["x"] ** xpow if xpow > 0 else iv.mpf(1))
            fx *= (X["TX"] ** dGm if dGm >= 0 else iv.mpf(1))
            fx *= (X["SEC"] ** dE if dE >= 0 else iv.mpf(1))
            theta += iv.mpf(wr.b) * fx
            rest.append(m)
        else:
            assert ispos, ("negative monomial not dominated", case["kind"], case["slice"], m)
            plus.append(m)
    return plus, rest, iv.mpf(theta.b), ref


def psi_bounds(case, e_thr=None):
    """Lemma T3: rigorous bounds on D psi and (D^2 - D) psi for all real e >= e_thr, n >= N_MIN.
    Both assignments of dominated positive monomials (to Q_+ or to Rest) are valid; keep the smaller C."""
    best = None
    for ptr in (False, True):
        try:
            r = psi_bounds_1(case, e_thr, ptr)
        except AssertionError:
            continue
        if best is None or r["C"] < best["C"]:
            best = r
    assert best is not None, (case["kind"], case["slice"], e_thr)
    return best


def psi_bounds_1(case, e_thr, pos_to_rest):
    e_min = 2 if case["e_off"] == 0 else 3
    if e_thr is None:
        e_thr = e_min
    X = x_consts(e_thr)
    plus, rest, theta, ref = classify(case, X, pos_to_rest)
    pos = [m[:5] for m in plus]
    neg = [m[:5] for m in rest]

    def D1(be, ga, ep):  # D log u = be - ga*g1 - ep*x tan x
        g1 = iv.mpf([1, X["G1"].b]); xt = iv.mpf([0, X["XT"].b])
        return be - ga * g1 - ep * xt

    def D2(be, ga, ep):  # D^2 log u = -ga*Dg1 - ep*D(xtan)
        dg1 = iv.mpf([-X["DG1"].b, 0]); dxt = iv.mpf([-X["DXT"].b, 0])
        return -ga * dg1 - ep * dxt

    def group(lst):
        d1 = ivhull([D1(be, ga, ep) for (_, be, ga, ep, _) in lst])
        d2 = ivhull([D2(be, ga, ep) for (_, be, ga, ep, _) in lst])
        spread = d1.b - d1.a
        d2 = iv.mpf([d2.a, d2.b + spread ** 2 / 4])  # variance lemma
        return d1, d2

    d1p, d2p = group(pos)
    if neg:
        assert theta.b < 0.5, (case["kind"], case["slice"], theta)
        def mx(v): return max(abs(v.a), abs(v.b))
        b1 = mx(d1p)
        b2p = mx(d2p) + b1 ** 2
        B1r = max(mx(D1(be, ga, ep)) for (_, be, ga, ep, _) in neg)
        B2r = max(mx(D2(be, ga, ep)) + mx(D1(be, ga, ep)) ** 2 for (_, be, ga, ep, _) in neg)
        cc1 = B1r + b1
        cc2 = B2r + 2 * B1r * b1 + b2p + 2 * b1 ** 2
        c1 = theta * cc1 / (1 - theta)
        c2 = theta * cc2 / (1 - theta) + theta ** 2 * cc1 ** 2 / (1 - theta) ** 2
        dlogQ = iv.mpf([d1p.a - c1.b, d1p.b + c1.b])
        d2logQ = iv.mpf([d2p.a - c2.b, d2p.b + c2.b])
    else:
        dlogQ, d2logQ = d1p, d2p
    p = case["p"]
    Dpsi = dlogQ + iv.mpf([-p * X["XT"].b, 0])
    D2psi = d2logQ + iv.mpf([0, p * X["DXT"].b])
    C = mp.mpf((D2psi.b - Dpsi.a).b)  # upper bound of (D^2 - D) psi
    Bp = max(mp.mpf(Dpsi.b), mp.mpf(0))
    return dict(C=C, B=Bp, theta=theta, Dpsi=Dpsi, D2psi=D2psi, npos=len(pos), nneg=len(neg))


def eps_bound(case, theta):
    """Lemma T2: eps(n,e) <= Omega * n^d * 3^{-(n+1)} for all e >= 4 and n >= N_MIN. Returns (Omega, d, log10 eps at 300)."""
    # |Delta Q| <= sum_j (|a_j|+|b_j|) * 4.01 * K_j (2e)^j 3^{-(n+1+j)},  K_j = prod_{i<j}(2n+2+2i)
    # 1/Q <= 1/((1-theta) w_* u_*),  u_* >= e^{beta*} * tfac * secfac
    mons = monomials(case["Q"])
    pos = [(w, be, ga, ep, sp.Poly(w, nS).degree()) for (w, be, ga, ep) in mons if poly_tau_interval(w, sp.Poly(w, nS).degree()).a > 0]
    star = min(pos, key=lambda m: (m[2] - m[1], -m[4]))
    ws, bs, gs, es, ds = star
    # 1/u_*: e^{-bs} * (1/t^gs) ; 1/t^g <= (2e/pi)^g (g>=0) or (2/e)^{-g} (g<0); sec^{-es} <= 1 if es>=0
    # all coefficients are made nonnegative termwise in (n, e) -> valid upper bound for n, e > 0
    tot_n = sp.Integer(0)
    for j in range(4):
        Kj = sp.Integer(1)
        for i in range(j):
            Kj *= (2 * nS + 2 + 2 * i)
        for coef in (case["a"][j], case["b"][j]):
            if coef == 0:
                continue
            base = sp.expand(coef * eS ** 40)
            Pc = sp.Poly(base, nS, eS)
            absc = sum(abs(c) * nS ** kn * eS ** (ke - 40) for (kn, ke), c in Pc.terms())
            tinv_k = gs if gs >= 0 else gs  # exponent of e contributed by 1/t^gs bound
            tfac_c = (2 / sp.pi) ** gs if gs >= 0 else sp.Integer(2) ** (-gs)
            secinv = 1 if es >= 0 else sp.sqrt(2) ** (-es)
            term = sp.expand(absc * sp.Rational(401, 100) * Kj * (2 * eS) ** j / sp.Integer(3) ** j
                             * eS ** (-bs) * eS ** tinv_k * tfac_c * secinv)
            Pt = sp.Poly(sp.expand(term * eS ** 60), nS, eS)
            for (kn, ke), c in Pt.terms():
                k = ke - 60
                assert k <= 0, ("eps ratio grows in e", case["kind"], case["slice"], k)
                tot_n += abs(c) * nS ** kn * sp.Integer(4) ** k
    Pn = sp.Poly(sp.expand(tot_n), nS)
    d = Pn.degree() - ds
    wsr = poly_tau_interval(ws, ds)
    # Omega = sup_{n>=300} Pn(n)/n^{deg} / (w_*(n)/n^{ds}) / (1-theta)
    num_iv = iv.mpf(0)
    tau = iv.mpf([0, mp.mpf(1) / N_MIN])
    for (k,), c in Pn.terms():
        num_iv += iv.mpf(mp.mpf(sp.N(abs(c), 30)) * mp.mpf("1.000001")) * tau ** (Pn.degree() - k)
    Omega = mp.mpf((num_iv.b / wsr.a / (1 - theta.b)).b)
    # n^d 3^{-n} is decreasing for n >= d/ln 3
    assert d <= 50
    lg = math.log10(float(Omega)) + max(d, 0) * math.log10(300) - 301 * math.log10(3)
    return float(Omega), d, lg


def verify_T0_formulas():
    print("=== [T0] EXACT TOP-2 MOMENT FORMULAS vs EXACT INTEGER COEFFICIENTS (n = 30, 31; e = 2..13; all 6 kinds) ===")
    for parity in (1, 0):
        out, (nn, e_s, A, B) = derive(parity)
        n = 31 if parity == 1 else 30
        mx = 0.0
        cnt = 0
        for e in range(2, 14):
            Aj = h_derivs(n, e, "W"); Bj = h_derivs(n, e, "L")
            sub = {nn: n, e_s: e}
            sub.update({A[j]: Aj[j] for j in range(4)}); sub.update({B[j]: Bj[j] for j in range(4)})
            for kind, (c0, c1, _) in out.items():
                if kind in ("Be", "Bo") and e % 2 == 1:
                    continue
                ex = exact_top2(kind, e, n)
                for cc, exv in ((c0, ex[0]), (c1, ex[1])):
                    v = mp.mpf(sp.N(cc.subs(sub), 40))
                    mx = max(mx, float(abs(v - exv) / abs(exv)))
                    cnt += 1
        assert mx < 1e-30
        print(f"  n={n}: {cnt}/{cnt} exact top-2 coefficients reproduced, max rel err = {mx:.2e}")


def verify_T1_G():
    print("\n=== [T1] G(v) = (v/sin^2 v)(2 sin v - v cos v) >= 1 on (0, pi/2]  (k(v)=2v sin v - v^2 cos v - sin^2 v, k' = 2 sin v (1-cos v) + v^2 sin v >= 0) ===")
    mn = min(float((v / mp.sin(v) ** 2) * (2 * mp.sin(v) - v * mp.cos(v))) for v in [mp.mpf(i) / 200 * mp.pi / 2 for i in range(1, 201)])
    assert mn >= 1.0
    print(f"  sanity: min G on grid = {mn:.6f} >= 1 (analytic proof in r1_proof_section.md)")


def chord_certificate(eps):
    """Lemma T4: n-independent bound on the odd-pairing sum when lam_m >= LAM_STAR and e_m >= 4."""
    lam = iv.mpf(LAM_STAR)
    left = iv.mpf(0)
    for j in range(1, 60, 2):
        left += iv.exp(-2 * lam * j * j)
    right = iv.mpf(0)
    e = 4
    for j in range(1, 60, 2):
        Rj = iv.mpf(0)
        for i in range(1, j + 1):
            sig = iv.mpf(0)
            for i2 in range(2, i + 1):
                sig += (iv.mpf(e + 2) / (e + 2 * i2)) ** 2
            Rj += 1 + 2 * sig
        right += iv.exp(-2 * lam * Rj)
    # tails j >= 61: each term <= e^{-2 lam j}; geometric
    tail = 2 * iv.exp(-2 * lam * 61) / (1 - iv.exp(-4 * lam))
    tot = (left + right + tail) * (1 + eps) / (1 - eps)
    return tot


def eta_bound_sweep(C, B, tmax):
    """sup over n >= tmax^{-2} of eta_{M_0}/sqrt(n) via interval sweep in tau = n^{-1/2} in [0, tmax].
    Valid when e_{M0} >= E := sqrt((n+1-C)/lam*) - 4 (lattice step 2):
    eta_{M0} <= (n+1)(phi(e+2)-phi(e-2))/2 + (B/2) log((e+2)/(e-2)) <= [2(n+1) g(pi/(e-2)) + 2B]/(e-2),
    phi' = g(pi/e)/e decreasing,  g(v) = v/sin v."""
    NB = 400
    worst = mp.mpf(0)
    lam = iv.mpf(LAM_STAR)
    for i in range(NB):
        tau = iv.mpf([tmax * i / NB, tmax * (i + 1) / NB])
        # (e-2) >= sqrt((n+1-C)/lam) - 6 = den/tau, den = sqrt((1 + tau^2 (1 - C))/lam) - 6 tau
        den = iv.sqrt((1 + tau ** 2 * (1 - iv.mpf(C))) / lam) - 6 * tau
        assert den.a > 0
        v = iv.pi * tau / den  # >= pi/(e-2)
        vb = iv.mpf(v.b)
        gub = vb / iv.sin(vb) if v.b > 0 else iv.mpf(1)
        # eta/sqrt(n) <= [2(n+1) g + 2B] tau / (den/tau)... = (2(1+tau^2) g + 2 B tau^2)/den
        val = (2 * (1 + tau ** 2) * gub + 2 * iv.mpf(B) * tau ** 2) / den
        worst = max(worst, mp.mpf(val.b))
    return worst


THR = [6, 10, 14, 18, 22, 26, 34, 50, 100]


def step_const(table, s):
    """table: list of (E, C) sorted by E (first entry E = e_min-type 0); value valid for all e >= s."""
    val = None
    for E, c in table:
        if E <= s:
            val = c
    return val


def M0_top(n, e_off, Ctab):
    """Explicit M_0^top(n): largest m with (n+1-C(e'-2))/(e'+2)^2 >= lam* for every lattice e' in [e_1+2, e_m]."""
    m = 1
    while True:
        e = 2 * (m + 1) + e_off
        if (n + 1 - step_const(Ctab, e - 2)) / mp.mpf(e + 2) ** 2 >= LAM_STAR:
            m += 1
        else:
            return m


def eta_exact_bound(n, e, Btab):
    """Rigorous interval upper bound of eta_m at lattice point e = e_m (e >= 6)."""
    E = iv.mpf(e)
    phi = lambda s: iv.log(iv.cos(iv.pi / (2 * s)) / iv.sin(iv.pi / (2 * s)))
    val = (n + 1) * (phi(E + 2) - phi(E - 2)) / 2 + iv.mpf(step_const(Btab, e - 2)) / 2 * iv.log((E + 2) / (E - 2))
    return mp.mpf(val.b)


def main():
    t0 = time.time()
    verify_T0_formulas()
    verify_T1_G()
    print("\n=== [T3] MONOMIAL-WEIGHTS BOUNDS ON psi FOR ALL 40 CASES (kind x e_off x n-parity x slice), valid for all e >= e_min ===")
    cases = build_cases()
    Cmax, Bmax, eps_lg_max = mp.mpf(-100), mp.mpf(0), -1e9
    for cs in cases:
        r = psi_bounds(cs)
        Om, d, lg = eps_bound(cs, r["theta"])
        cs.update(r)
        Cmax = max(Cmax, r["C"]); Bmax = max(Bmax, r["B"])
        eps_lg_max = max(eps_lg_max, lg)
        print(f"  ({cs['fam']}) {cs['kind']:2s} e_off={cs['e_off']} n {'odd ' if cs['parity'] else 'even'} k'={cs['slice']:3s}: "
              f"#mon +{r['npos']}/rest {r['nneg']} theta<={float(r['theta'].b):.4f} Dpsi in [{float(r['Dpsi'].a):+.3f},{float(r['Dpsi'].b):+.3f}] "
              f"(D^2-D)psi <= {float(r['C']):.3f} | eps <= 10^{lg:.1f}")
    eps = mp.mpf(10) ** (eps_lg_max)
    print(f"  e >= e_min: C = {float(Cmax):.4f}, B = {float(Bmax):.4f}; eps <= 10^{eps_lg_max:.1f} for all n >= 300, e >= 4 (eps = 0 for e <= 3)")
    Ctab, Btab = [(0, Cmax)], [(0, Bmax)]
    for E in THR:
        cE = max(psi_bounds(cs, E)["C"] for cs in cases)
        bE = max(psi_bounds(cs, E)["B"] for cs in cases)
        cE = min(cE, Ctab[-1][1]); bE = min(bE, Btab[-1][1])
        Ctab.append((E, cE)); Btab.append((E, bE))
    print("  threshold constants (valid for all real e >= E, all 40 cases): " +
          ", ".join(f"E={E}: C={float(c):.2f},B={float(b):.2f}" for (E, c), (_, b) in zip(Ctab, Btab)))

    print("\n=== [T4] CHORD-SLOPE CERTIFICATE (n-independent) ===")
    T = chord_certificate(iv.mpf(eps))
    print(f"  lam* = {LAM_STAR}: odd-pairing sum <= {float(T.b):.6f} < 1  [{'PASS' if T.b < 1 else 'FAIL'}]")
    assert T.b < 1

    print("\n=== [T5] EXPLICIT M_0^top(n) AND eta_{M_0} <= 1.6 sqrt(n) FOR ALL n >= 300 ===")
    N1 = 20000
    worst, worst_at = mp.mpf(0), None
    for n in range(N_MIN, N1 + 1):
        for e_off in (0, 1):
            M0 = M0_top(n, e_off, Ctab)
            e = 2 * M0 + e_off
            assert e >= 8
            r = eta_exact_bound(n, e, Btab) / mp.sqrt(n)
            if r > worst:
                worst, worst_at = r, (n, e_off, M0)
    assert worst <= 1.6, (worst, worst_at)
    print(f"  exhaustive 300 <= n <= {N1}, both lattices: max eta_(M_0)/sqrt(n) <= {float(worst):.4f} at (n, e_off, M_0) = {worst_at}  [PASS <= 1.60]")
    Ebig = THR[-1]
    CB = step_const(Ctab, Ebig); BB = step_const(Btab, Ebig)
    # for n >= N1: lattice e' < Ebig satisfy condition automatically; then e_M0 >= sqrt((n+1-CB)/lam*) - 4
    assert (N1 + 1 - Cmax) / mp.mpf(Ebig + 4) ** 2 >= LAM_STAR
    assert mp.sqrt((N1 + 1 - CB) / LAM_STAR) - 4 >= Ebig + 2
    w = eta_bound_sweep(CB, BB, 1 / mp.sqrt(N1))
    assert w <= 1.6
    print(f"  n >= {N1} (interval sweep in tau = n^(-1/2)): eta_(M_0)/sqrt(n) <= {float(w):.4f}  [PASS]  (asymptote 2 sqrt(lam*) = {float(2*mp.sqrt(LAM_STAR)):.4f})")
    for n in [300, 301, 1000, 10**4, 10**6, 10**12]:
        row = []
        for e_off in (0, 1):
            M0 = M0_top(n, e_off, Ctab) if n <= 10**6 else None
            if M0 is None:
                M0 = int(mp.floor((mp.sqrt((n + 1 - CB) / LAM_STAR) - 4 - e_off) / 2))
            row.append(f"e_off={e_off}: M_0={M0}, eta_M0/sqrt(n)<={float(eta_exact_bound(n, 2*M0+e_off, Btab)/mp.sqrt(n)):.3f}")
        print(f"    n={n:>14d}: " + " | ".join(row))
    print(f"\nTOP-2 SLICE THEOREM CERTIFIED FOR ALL n >= {N_MIN}, ALL 6 KINDS, BOTH PARITIES  ({time.time() - t0:.1f}s)")
    return dict(Ctab=Ctab, Btab=Btab, eps_lg=eps_lg_max, T=T)


if __name__ == "__main__":
    main()

"""r3_b1_topr.py  (R3, Session 2) -- Sub-regime B1 (top-r slices), uniform for ALL n >= 300.

Rigorous flint.arb certificate.  Notation (see r3_proof_section.md, Section 4):
  k = k_max(n) - r,  0 <= r <= r_cut (4 for a-d, 6 for e-g),  s = 1 (a-d), s = 2 (e,f,g).
  qhat_j / qhat_0 = (-1)^j Delta_j (pi/4)^{2j} V_j / c_n,
  Q(gamma0^2)/qhat_0 = sum_j A_j omega^j / j!,
     omega = -(pi^2/48) (tau - i eps)^2,  tau = eta/sqrt(n) in [0, 2],  eps = pi/sqrt(n) = pi sqrt(x),
     A_j  = [(3n)^j j! Delta_j] * [V_j / c_n]      (A_0 = 1),
  where x = 1/n in (0, 1/300].  For j <= J0 = 45 every A_j is a rational/polynomial expression in x
  plus an exponentially small Cauchy remainder, so an arb enclosure over an x-interval is valid for
  EVERY integer n with 1/n in that interval.  The tail j > 45 is bounded in closed form (Lemma B1-T).
"""
import math, time
import flint
from flint import arb, acb

flint.ctx.prec = 120
PI = arb.pi()
J0 = 45

# ------------------------------------------------------------------------------------------------
# g(s) = sqrt(1-s^2)/((2/pi) acos s) ;  h_k(M) = [s^k] g(s)^M  as polynomials in M (arb coefficients)
# ------------------------------------------------------------------------------------------------

def g_series(deg):
    a = [arb(0)] * (deg + 1)
    a[0] = arb(1)
    for j in range((deg - 1) // 2 + 1):
        c_asin = arb(math.factorial(2 * j)) / (arb(4) ** j * arb(math.factorial(j)) ** 2 * (2 * j + 1))
        if 2 * j + 1 <= deg:
            a[2 * j + 1] = -(2 / PI) * c_asin
    b = [arb(0)] * (deg + 1)
    b[0] = arb(1)
    cur = arb(1)
    for j in range(1, deg // 2 + 1):
        cur = cur * (arb(1) / 2 - (j - 1)) / j * (-1)
        b[2 * j] = cur
    g = [arb(0)] * (deg + 1)
    for i in range(deg + 1):
        sv = b[i]
        for j in range(1, i + 1):
            sv -= a[j] * g[i - j]
        g[i] = sv
    L = [arb(0)] * (deg + 1)
    for k in range(1, deg + 1):
        acc = arb(0)
        for j in range(1, k):
            acc += j * L[j] * g[k - j]
        L[k] = g[k] - acc / k
    return L


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else arb(0)) + (q[i] if i < len(q) else arb(0)) for i in range(n)]


def poly_scale(p, c):
    return [c * x for x in p]


def h_polys(deg):
    """h[k] = list of arb coefficients in M (h[k](M) = sum_e h[k][e] M^e)."""
    L = g_series(deg)
    h = [[arb(1)]]
    for k in range(1, deg + 1):
        acc = [arb(0)]
        for j in range(1, k + 1):
            acc = poly_add(acc, poly_scale(h[k - j], j * L[j]))
        # multiply by M/k
        h.append([arb(0)] + [c / k for c in acc])
    return h


H = h_polys(16)


def pos_parity(bt, m_par):
    return (bt == "pk" and m_par == 1) or (bt == "lpk" and m_par == 0)


def c_poly(bt, d, m_par):
    """c_m[d] as polynomial in M = m+1 (m parity m_par)."""
    if bt in ("pk", "lpk"):
        return list(H[2 * d]) if pos_parity(bt, m_par) else list(H[2 * d + 1])
    if bt == "udr":
        acc = [arb(0)]
        for i in range(d + 1):
            acc = poly_add(acc, poly_scale(H[i], arb((-1) ** (d - i))))
        return acc
    acc = [arb(0)]
    for i in range(d + 1):
        acc = poly_add(acc, poly_scale(H[i], arb(2 * (-1) ** (d - i) * (d - i + 1))))
    return acc


def deg_c(bt, d, m_par):
    if bt in ("pk", "lpk"):
        return 2 * d + (0 if pos_parity(bt, m_par) else 1)
    return d


def err_top(m_lo, d):
    """|ctilde_m[d] - c_m[d]| <= 10 * 3^{2d+1} * 2^{-(m+1)}  (Lemma B5), for m >= m_lo."""
    return arb(10) * arb(3) ** (2 * d + 1) * arb(2) ** (-(m_lo + 1))


def poly_eval(p, X):
    acc = arb(0)
    for c in reversed(p):
        acc = acc * X + c
    return acc


BT = {"a": "pk", "d": "pk", "b": "lpk", "c": "lpk", "e": "udr", "f": "udr", "g": "br"}
STEP = {"a": 1, "b": 1, "c": 1, "d": 1, "e": 2, "f": 2, "g": 2}
RCUT = {"a": 4, "b": 4, "c": 4, "d": 4, "e": 6, "f": 6, "g": 6}

# ------------------------------------------------------------------------------------------------
# Delta-ratios: (3n)^j j! * {D_lb, D_ub, E_ub, (E-D)_ub}(n, j) as functions of x = 1/n (Lemma B2)
# ------------------------------------------------------------------------------------------------

def delta_ratios(j, X):
    one = arb(1)
    den = arb(1)
    for i in range(2 * j):
        den *= (one - i * X)
    lo = arb(1)
    up = arb(1)
    eu = arb(1)
    for i in range(j):
        lo *= (one - (2 * j - arb(12) / 5 * i) * X)
        up *= (one - (2 * j - 3 * i) * X)
        eu *= (one - (2 * j - arb(3) / 2 - 3 * i) * X)
    ed = arb(3) / 2 * j * X
    for i in range(1, j):
        ed *= (one - (2 * j - arb(9) / 2 - 3 * i) * X)
    return lo / den, up / den, eu / den, (ed / den if j >= 1 else arb(0))


def hull(a, b):
    lo = min(a.lower(), b.lower()) if hasattr(a, "lower") else None
    return arb.union(a, b)


def interval(lo, hi):
    """arb ball covering [lo, hi] (lo, hi arb)."""
    return arb.union(lo, hi)


# ------------------------------------------------------------------------------------------------
# A_j enclosures over an x-cell
# ------------------------------------------------------------------------------------------------

def k_max_of(bt, n_par_dummy=None):
    pass


def A_enclosures(fam, r, n_par, X, n_min):
    """Enclosures of A_j (j=0..J0) valid for all n >= n_min with n = n_par (mod 2) and 1/n in X."""
    bt = BT[fam]
    s = STEP[fam]
    m_par = n_par
    degr = deg_c(bt, r, m_par)
    one = arb(1)
    # denominator c_n[r] * x^{degr}, with N+1 = (1 + x)/x
    cr = c_poly(bt, r, m_par)
    den = arb(0)
    for e, coef in enumerate(cr):
        den += coef * (one + X) ** e * X ** (degr - e)
    den_err = err_top(n_min, r) * X ** degr
    den = den + arb(0, 1) * den_err  # ball widening
    assert den > 0, (fam, r, n_par, den)
    out = [arb(1)]
    for j in range(1, J0 + 1):
        lo, up, eu, edu = delta_ratios(j, X)
        Mx = one + (1 - 2 * j) * X  # = M * x, M = m + 1 = n + 1 - 2j
        m_min = n_min - 2 * j
        num = arb(0)
        for i in range(0, r // s + 1):
            if i > j:
                break
            d = r - s * i
            cd = c_poly(bt, d, m_par)
            val = arb(0)
            for e, coef in enumerate(cd):
                val += coef * Mx ** e * X ** (degr - e)
            val = val + arb(0, 1) * err_top(m_min, d) * X ** degr
            num += arb((-1) ** i * math.comb(j, i)) * val
        ratio = num / den
        if fam == "b":
            dl = interval(lo, eu)
        else:
            dl = interval(lo, up)
        Aj = dl * ratio
        if fam == "f":
            # extra term: (E-D)(n,j) * (pi/4)^{2j} * (-1)^j * Vf_j / c_n ; Vf_j from x(1-x)(1-x^2)^{j-1} P^lpk_m(x^2)
            Df = r if n_par == 0 else r - 1
            vf = arb(0)
            if Df >= 0:
                lpar = m_par
                # exact signed sum: [x^{top - Df}] x(1-x)(1-x^2)^{j-1} P(x^2), top = 2j + 2*(m//2)
                # (1-x) = 1 - x : choose eps in {0 (factor 1), 1 (factor -x)} ; (1-x^2)^{j-1}: choose t, coeff (-1)^t C(j-1,t)
                # degree drop: from (1-x) picking '1' drops 1 relative to top (top uses -x): eps_drop
                for eps_drop, sg in ((0, -1), (1, 1)):
                    for t_drop in range(0, j):
                        rem = Df - eps_drop - 2 * t_drop
                        if rem < 0 or rem % 2:
                            continue
                        dl_ = rem // 2
                        cd = c_poly("lpk", dl_, lpar)
                        degl = deg_c("lpk", dl_, lpar)
                        assert degl <= degr, (fam, r, n_par, dl_, degl, degr)
                        val = arb(0)
                        for e, coef in enumerate(cd):
                            val += coef * Mx ** e * X ** (degr - e)
                        val = val + arb(0, 1) * err_top(m_min, dl_) * X ** degr
                        # sign: top term of (1-x^2)^{j-1} is (-1)^{j-1} x^{2(j-1)}; dropping t_drop -> (-1)^{j-1-t_drop} C(j-1,t_drop)
                        # overall (-1)^j normalisation factored out like the main term
                        sgn = sg * (-1) ** (j - 1 - t_drop) * (-1) ** j
                        vf += arb(sgn * math.comb(j - 1, t_drop)) * val
            Aj = Aj + interval(arb(0), edu) * (vf / den)
        out.append(Aj)
    return out


def x_cells():
    cells = [(arb(0), arb(10) ** -6), (arb(10) ** -6, arb(10) ** -5), (arb(10) ** -5, arb(10) ** -4)]
    lo = 1e-4
    w = 1.0e-4
    while lo < 1.0 / 300:
        hi = min(lo + w, 1.0 / 300)
        cells.append((arb(repr(lo)) if False else arb(lo), arb(1) / 300 if hi >= 1.0 / 300 else arb(hi)))
        lo = hi
    return cells


def cell_ball(lo, hi):
    return arb.union(lo, hi)


def tail_constants(fam, r, n_par):
    """K = 1.002 * 2 * Hmax / kappa_r  bounds (|V_j| + |Vf_j|) / c_n  for all j with m >= 40 (Lemma B1-T)."""
    bt = BT[fam]
    s = STEP[fam]
    m_par = n_par
    degr = deg_c(bt, r, m_par)
    # kappa_r: lower bound of c_n[r] / (n+1)^{degr} for n >= 300 via y = 1/(n+1) in [0, 1/301]
    Y = arb.union(arb(0), arb(1) / 301)
    cr = c_poly(bt, r, m_par)
    val = arb(0)
    for e, coef in enumerate(cr):
        val += coef * Y ** (degr - e)
    kappa = val.lower() - (err_top(300, r) * arb(301) ** 0).upper()  # err/(n+1)^deg <= err
    kappa = arb(kappa)
    assert kappa > 0
    Hmax = arb(0)
    for d in range(0, r + 1):
        for bb, par in ((bt, m_par), ("lpk", m_par)):
            cd = c_poly(bb, d, par)
            dg = deg_c(bb, d, par)
            Hd = arb(0)
            for e, coef in enumerate(cd):
                Hd += abs(coef) * arb(41) ** (e - dg)
            Hd += err_top(40, d) / arb(41) ** dg
            if Hd > Hmax:
                Hmax = arb(Hd.upper())
    K = arb("1.002") * 2 * Hmax / kappa
    return K, kappa, degr


def tail_bounds(fam, r, n_par, n0=300):
    """Closed-form bounds (valid for all n >= n0) on
       T_re   >= sum_{j > 45} |qhat_j| |gamma0|^{2j} / qhat_0
       T_dual >= sum_{j > 45} |qhat_j| |gamma0|^{2j} Sr(eta, n+1-2j) / qhat_0
    Lemma B1-T (three ranges).  Each range bound is decreasing in n (proved in r3_proof_section.md),
    so evaluating at n = n0 suffices."""
    K, kappa, degr = tail_constants(fam, r, n_par)
    n = arb(n0)
    om = PI ** 2 / 48 * (4 + PI ** 2 / n)          # |omega| upper bound
    # T1: 46 <= j <= n/4 : |a_j||w|^j <= K * (5 |omega|)^j / j!
    z = 5 * om
    t1 = arb(0)
    term = arb(1)
    for j in range(1, 46):
        term = term * z / j
    jj = 46
    term = term * z / jj
    acc = arb(0)
    while True:
        acc += term
        jj += 1
        term = term * z / jj
        if term < arb(10) ** -60 * acc and jj > 80:
            acc += term * 2
            break
    t1 = K * acc
    # Sr(eta, p) for p >= n/2 + 1, tau <= 2 :  <= exp(-2 pi^2 /(4 + 9 pi^2/n)) * (1 + (4/pi^2 + 9/n)/(6(1/2 - 2/n)))
    sr_half = (-(2 * PI ** 2) / (4 + 9 * PI ** 2 / n)).exp() * (1 + (4 / PI ** 2 + 9 / n) / (6 * (arb(1) / 2 - 2 / n)))
    # T2: n/4 < j, m >= 40 : <= (n/4) * K * sqrt(2) * 0.3857^{n/4}   [2^{m/3} (9.96/41)^j <= (2^{2/3} 9.96/41)^{n/4}]
    #     (4|w|/n <= 4 (pi^2/16)(4 + pi^2/n) <= 9.8696 + 24.36/n <= 9.96 for n >= 300)
    base2 = arb(2) ** (arb(2) / 3) * arb("9.96") / 41
    assert base2 < arb("0.386")
    t2 = n / 4 * K * arb(2).sqrt() * base2 ** (n / 4)
    # T3: m < 40 : <= 20 * 2 * 2^{13 + n/2 + 1/2} (2n+5)^{n/2} 39! (pi/2)^{n+1} / (sqrt(2 pi n)(n/e)^n * 2 kappa)
    lt3 = (math.log(40) + (13.5 + n0 / 2) * math.log(2) + (n0 / 2) * math.log(2 * n0 + 5) + math.lgamma(40)
           + (n0 + 1) * math.log(math.pi / 2) - 0.5 * math.log(2 * math.pi * n0) - n0 * (math.log(n0) - 1)
           - math.log(2 * float(kappa.lower())))
    t3 = arb(lt3 + 1e-9).exp()
    srmax = 1 + (4 * n / PI ** 2 + 1) / 6           # Sr(eta, p) <= Sr(eta, 2) <= 0.07 n + 1.2 (n=n0 value; mult by n is
    # absorbed: n * 0.385^{n/4} and n * exp(lt3(n)) are both decreasing in n)
    T_re = t1 + t2 + t3
    T_dual = t1 * sr_half + (t2 + t3) * srmax
    return T_re, T_dual, K, kappa, lt3


def a0_bound(fam, r, n_par, kappa, degr, n0=300):
    """Families (b),(f), n even: Wallis term / qhat_0 <= exp(g(n)), g decreasing for n >= 300."""
    if fam not in ("b", "f") or n_par == 1:
        return arb(0)
    n = n0
    g = ((n / 2) * math.log(2) - 0.5 * math.log(math.pi * n / 2) + ((n + 1) / 2) * math.log(4 * n + math.pi ** 2)
         - math.log(4) - n * math.log(2) - (0.5 * math.log(2 * math.pi * n) + n * (math.log(n) - 1))
         - math.log(2) + (n + 1) * math.log(math.pi / 2) - math.log(float(kappa.lower())) - degr * math.log(n + 1))
    return arb(g + 1e-9).exp()


def certify_B1(fam, r, n_par, ntau=24, verbose=False):
    """Return (min Re lower bound of Q/qhat0, max (sub/qhat0)/(Re lb)) over all n >= 300 (parity n_par),
    all tau in [0,2]."""
    T_re, T_dual, K, kappa, lt3 = tail_bounds(fam, r, n_par)
    degr = deg_c(BT[fam], r, n_par)
    a0 = a0_bound(fam, r, n_par, kappa, degr)
    worst_re = None
    worst_d = arb(0)
    for (xlo, xhi) in x_cells():
        X = cell_ball(xlo, xhi)
        n_min = int(math.ceil(float((1 / xhi).lower()) - 1e-9)) if xhi > 0 else 10 ** 9
        n_min = max(300, n_min)
        A = A_enclosures(fam, r, n_par, X, n_min)
        EPS = PI * X.sqrt() if xlo > 0 else PI * arb.union(arb(0), xhi.sqrt())
        if xlo == 0:
            EPS = arb.union(arb(0), PI * xhi.sqrt())
        for it in range(ntau):
            TAU = arb.union(arb(2 * it) / ntau, arb(2 * (it + 1)) / ntau)
            z = acb(TAU, -EPS)
            om = -(PI ** 2 / 48) * z * z
            # Horner with factorials: sum A_j om^j / j!
            # Horner: S_J = A_J ; S_j = A_j + om/(j+1) * S_{j+1}
            S = acb(A[J0])
            for j in range(J0 - 1, -1, -1):
                S = A[j] + om / (j + 1) * S
            re_lb = arb(S.real.lower()) - T_re
            # dual
            sub = arb(0)
            absom = abs(om)
            pw = arb(1)
            for j in range(0, J0 + 1):
                if j > 0:
                    pw = pw * absom / j
                ex = -4 * PI ** 2 * (1 - (2 * j - 1) * X) / (TAU * TAU + 9 * PI ** 2 * X)
                srj = arb(ex.upper()).exp() * (1 + (TAU * TAU + 9 * PI ** 2 * X) / (6 * PI ** 2 * (1 - (2 * j + 1) * X)))
                sub += abs(A[j]) * pw * srj
            sub = sub + T_dual + a0
            if worst_re is None or re_lb < worst_re:
                worst_re = re_lb
            if not (re_lb > 0):
                return re_lb, arb("inf"), (float(xlo), float(xhi), it)
            dd = sub / re_lb
            if dd > worst_d:
                worst_d = arb(dd.upper())
    return worst_re, worst_d, (float(T_re.upper()), float(T_dual.upper()), float(a0.upper()), float(K.upper()))


if __name__ == "__main__":
    t0 = time.time()
    for fam in "abcdefg":
        for n_par in (0, 1):
            for r in range(RCUT[fam] + 1):
                wre, wd, info = certify_B1(fam, r, n_par)
                print(f"({fam}) n%2={n_par} r={r}: min Re(Q)/q0 >= {float(wre.lower()):+.4f}  max sub/Re <= {float(wd.upper()):.3e}  tails={info}  [{time.time()-t0:.1f}s]", flush=True)

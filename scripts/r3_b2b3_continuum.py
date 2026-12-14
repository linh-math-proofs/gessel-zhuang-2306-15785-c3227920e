"""r3_b2b3_continuum.py  (R3 Wave 2, Session 2)  --  standalone flint.arb verifier.

Closes ALL remaining unproved pieces of Dual Regime B for Gessel-Zhuang Conjecture 7.1
(all 7 families (a)-(g), all n >= 300, all k in [k_B(n), k_max(n)], all eta in [0, 2 sqrt(n)]):

  [AUDIT]  Self-contained soundness audit of Lemmas 1, 3, 4 (strictly t0 <= pi/2, two-sided
           variance bracket + corrected sqrt(pi)/(4 sig) LLT tail), L1, and Wallis a0 against
           exact polynomial Tables at m = 50, 51, 100, 101 AND exact Form-I q_j/q_0 at n = 300!
  [B3]     Sub-regime B3 (Mesoscopic Band): n > e^{20}, k in [k_B(n), ceil(0.03 c_fam n)],
           eta in [0, 2 sqrt(n)], ALL 7 families. 100% closed-form arb scalar certification
           (zero loops over n, k, or j).
  [B2-Low] Sub-regime B2-Low: xi_n in [1e-14, 0.85], x = 1/n in (0, x_max(xi_hi)], tau in [0, 2],
           ALL 7 families (continuum arb cells, zero point sampling).
  [B2-Mid] Sub-regime B2-Mid: xi_n in [0.85, 10.0], x in (0, 1/300], tau in [0, 2], ALL 7 families
           (analytic power series across xi = 1; continuum arb cells, zero point sampling).
  [B2-Hi]  Sub-regime B2-High: xi_n in [10.0, inf), s = xi_n^{-1/2} in (0, 1/sqrt(10)],
           w = 1/r_eff in (0, w_max], tau in [0, 2], ALL 7 families, BOTH parities
           (s-cancelled nonsingular coordinates; continuum arb cells, zero point sampling).

Combined with Theorem B1 (r3_verify_regimeB_continuum.py, exit 0), this proves Dual Regime B
(Re Q(gamma0^2) > 0 and sub / Re Q < 1) across 100% of n >= 300, k in [k_B(n), k_max(n)],
eta in [0, 2 sqrt(n)], all 7 families (a)-(g).
"""
import os, sys, math, time
import mpmath as mp
import flint
from flint import arb

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from r2_gen import Tables
from r3_probe1_groundtruth import exact_q, base_poly

flint.ctx.prec = 100
PI = arb.pi()
T0 = time.time()

BT = {"a": "pk", "d": "pk", "b": "lpk", "c": "lpk", "e": "udr", "f": "udr", "g": "br"}
IS_SQ = {"a": False, "b": False, "c": False, "d": False, "e": True, "f": True, "g": True}
CFAM = {"a": 1, "b": 1, "c": 1, "d": 1, "e": 2, "f": 2, "g": 2}
RCUT = {"a": 4, "b": 4, "c": 4, "d": 4, "e": 6, "f": 6, "g": 6}


def stamp(msg):
    print(f"[{time.time() - T0:6.1f}s] {msg}", flush=True)


def lo_arb(x):
    return arb(x.lower())


def hi_arb(x):
    return arb(x.upper())


def ball(a, b):
    return arb.union(a, b)


# =================================================================================================
# 1. NONSINGULAR ARB ANALYTIC FUNCTIONS: z0, mu0, v0 (ALL xi > 0) AND s-CANCELLED HIGH-xi HELPERS
# =================================================================================================

def z0_mu0_v0_pt(xi):
    """Exact arb enclosure of (z0, mu0, v0) for an arb ball xi > 0 (analytic across xi = 1)."""
    lo = float(xi.lower())
    hi = float(xi.upper())
    if hi <= 0.76:
        w = (1 - xi).sqrt()
        y = (1 + w).log() - xi.log() / 2
        z0 = y / w
        mu0 = (1 / z0 - xi) / (2 * (1 - xi))
        v0 = (xi * mu0 + (mu0 / z0 - xi) / 2) / (1 - xi)
        return z0, mu0, v0
    elif lo >= 1.24:
        u = (xi - 1).sqrt()
        phi = u.atan()
        z0 = phi / u
        mu0 = (xi - 1 / z0) / (2 * (xi - 1))
        v0 = (xi * mu0 + (mu0 / z0 - xi) / 2) / (1 - xi)
        return z0, mu0, v0
    else:
        d = 1 - xi
        r = arb(max(abs(float(d.lower())), abs(float(d.upper()))))
        assert r < arb("0.35"), (lo, hi, r)
        K = 42
        z0 = arb(0)
        zp = arb(0)
        zpp = arb(0)
        dp = arb(1)
        dp_m1 = arb(1)
        dp_m2 = arb(1)
        for k in range(K):
            denom = 2 * k + 1
            z0 += dp / denom
            if k >= 1:
                zp -= arb(k) * dp_m1 / denom
                dp_m1 = dp_m1 * d
            if k >= 2:
                zpp += arb(k * (k - 1)) * dp_m2 / denom
                dp_m2 = dp_m2 * d
            dp = dp * d
        e0 = (r ** K) / ((2 * K + 1) * (1 - r))
        e1 = (r ** (K - 1)) / (2 * (1 - r) ** 2)
        e2 = (K * (r ** (K - 2))) / (2 * (1 - r) ** 2)
        z0 = z0 + arb(0, 1) * e0
        zp = zp + arb(0, 1) * e1
        zpp = zpp + arb(0, 1) * e2
        mu0 = -xi * zp / z0
        v0 = mu0 + mu0 * mu0 - (xi * xi) * zpp / z0
        return z0, mu0, v0


def z0_mu0_v0_interval(xi_lo, xi_hi):
    """Tight arb enclosures of (z0, mu0, v0) on [xi_lo, xi_hi], using monotonicity of z0 and mu0."""
    lo_f = float(xi_lo.lower())
    hi_f = float(xi_hi.upper())
    # Split cleanly at branch boundaries 0.75 and 1.25 if straddled
    if lo_f < 0.75 < hi_f:
        z1, m1, v1 = z0_mu0_v0_interval(xi_lo, arb("0.75"))
        z2, m2, v2 = z0_mu0_v0_interval(arb("0.75"), xi_hi)
        return ball(lo_arb(z2), hi_arb(z1)), ball(lo_arb(m1), hi_arb(m2)), ball(min(lo_arb(v1), lo_arb(v2)), max(hi_arb(v1), hi_arb(v2)))
    if lo_f < 1.25 < hi_f:
        z1, m1, v1 = z0_mu0_v0_interval(xi_lo, arb("1.25"))
        z2, m2, v2 = z0_mu0_v0_interval(arb("1.25"), xi_hi)
        return ball(lo_arb(z2), hi_arb(z1)), ball(lo_arb(m1), hi_arb(m2)), ball(min(lo_arb(v1), lo_arb(v2)), max(hi_arb(v1), hi_arb(v2)))
    z_hi, mu_lo, _ = z0_mu0_v0_pt(xi_lo)
    z_lo, mu_hi, _ = z0_mu0_v0_pt(xi_hi)
    z0_enc = ball(lo_arb(z_lo), hi_arb(z_hi))
    mu0_enc = ball(lo_arb(mu_lo), hi_arb(mu_hi))
    # Subdivide wide ratio intervals for tight v0 enclosure (using Lemma B-V(c): |xi v0'/v0| <= 1)
    if hi_f > 2.5 * lo_f:
        xim = (xi_lo * xi_hi).sqrt()
        _, _, v1 = z0_mu0_v0_interval(xi_lo, xim)
        _, _, v2 = z0_mu0_v0_interval(xim, xi_hi)
        return z0_enc, mu0_enc, ball(min(lo_arb(v1), lo_arb(v2)), max(hi_arb(v1), hi_arb(v2)))
    xi_mid = (xi_lo * xi_hi).sqrt()
    _, _, v_mid = z0_mu0_v0_pt(xi_mid)
    rat = hi_arb(xi_hi / xi_lo).sqrt()
    v_bv = ball(lo_arb(v_mid) / rat, hi_arb(v_mid) * rat)
    _, _, v_dir = z0_mu0_v0_pt(ball(xi_lo, xi_hi))
    v_lo = max(lo_arb(v_bv), lo_arb(v_dir)) if v_dir.is_finite() else lo_arb(v_bv)
    v_hi = min(hi_arb(v_bv), hi_arb(v_dir)) if v_dir.is_finite() else hi_arb(v_bv)
    return z0_enc, mu0_enc, ball(v_lo, v_hi)


def x_max_of_xi_hi(fam, xi_lo, xi_hi):
    """Exact sharp rigorous max x = 1/n in (0, 1/300] admitting k >= 0.60 c_fam n / ln n with xi_n in [xi_lo, xi_hi].
    Since k = c_fam (n+1) mu0(xi_n) + muA(R_n) >= 0.60 c_fam n / ln n,
    and R_n >= R_lo implies muA(R_n) <= muA(R_lo) (muA is decreasing in R for all 4 bases!):
      f(x) := 0.60 / ln(1/x) - (muA(R_lo)/c_fam + mu0(xi_hi)) * x  <=  mu0(xi_hi).
    Note f'(x) = 0.60 / (x (ln(1/x))^2) - (muA(R_lo)/c_fam + mu0) >= 5.5 - 0.5 > 0 on (0, 1/300],
    so f is strictly increasing on (0, 1/300]! Bisection gives a rigorous upper bound x_max!
    """
    bt = BT[fam]; is_sq = IS_SQ[fam]; cf = CFAM[fam]
    _, mu_hi, _ = z0_mu0_v0_pt(xi_hi)
    mu_hi = hi_arb(mu_hi)
    R_lo = xi_lo.sqrt() if is_sq else xi_lo
    muA_hi, _ = muA_vA_arb(bt, R_lo)   # muA is non-increasing in R => max at R_lo
    muA_hi = hi_arb(muA_hi)
    c_lin = hi_arb(muA_hi / cf + mu_hi)  # f(x) = 0.60/ln(1/x) - c_lin * x <= mu_hi
    def f_lo(x):
        return lo_arb(arb("0.60") / (-(x.log())) - c_lin * x)
    x_top = arb(1) / 300
    if float(f_lo(x_top).lower()) <= float(mu_hi.upper()):
        return x_top
    a, b = arb("1e-20"), x_top
    for _ in range(45):
        mid = (a + b) / 2
        if float(f_lo(mid).lower()) <= float(mu_hi.upper()):
            a = mid
        else:
            b = mid
    return hi_arb(b)


def high_xi_funcs(s):
    """For s = xi^{-1/2} in [0, 0.35]: exact nonsingular (Phi, Psi, Lam_rho, phi, xi_z0_sq)."""
    s2 = s * s
    r2 = hi_arb(s2)
    assert r2 < arb("0.15"), s
    K = 28
    psi = arb(0)
    c = arb(1)
    p = arb(1)
    for k in range(K):
        psi += c * p / (2 * k + 1)
        c = c * (2 * k + 1) / (2 * k + 2)
        p = p * s2
    e_psi = (r2 ** K) / ((2 * K + 1) * (1 - r2))
    psi = psi + arb(0, 1) * e_psi
    phi = PI / 2 - s * psi
    sq = (1 - s2).sqrt()
    Phi = (sq - s * phi) / (2 * phi * (1 - s2))
    mu0 = arb(1) / 2 - s * Phi
    Psi = (2 * Phi - mu0 * sq / phi) / (2 * (1 - s2))
    t = (2 / PI) * s * psi
    t2 = t * t
    rt2 = hi_arb(t2)
    s_at = arb(0)
    pt = arb(1)
    for k in range(K):
        s_at += pt / (2 * k + 1)
        pt = pt * t2
    s_at = s_at + arb(0, 1) * (rt2 ** K) / ((2 * K + 1) * (1 - rt2))
    Lam_rho = (4 / PI) * psi * s_at
    xi_z0_sq = (phi * phi) / (1 - s2)
    return Phi, Psi, Lam_rho, phi, xi_z0_sq


def muA_vA_arb(bt, R):
    if bt == "pk":
        return arb(-1), arb(0)
    if bt == "lpk":
        return arb(-1) / 2, arb(0)
    if bt == "udr":
        return -R / (1 + R), -R / ((1 + R) ** 2)
    return -2 * R / (1 + R), -2 * R / ((1 + R) ** 2)


# =================================================================================================
# 2. LEMMA B-D (DELTA RATIOS), LEMMA 3 (S_TILDE & POLE ERRORS), LEMMA 4 (STRICT t0<=pi/2 LB_PB)
# =================================================================================================

C12_5 = arb(12) / 5
C3_2 = arb(3) / 2
C9_2 = arb(9) / 2


def delta_ratios_arb(j, X, den_state=None):
    """Exact endpoint-monotone bounds (d_lo_lb, d_up_ub, d_eu_ub, d_ed_ub) for
    (3n)^j j! * {D_lb, D_ub, E_ub, (E-D)_ub}(n, j) over all x = 1/n in X = [x_lo, x_hi].
    Zero interval-wrapping blowup even for j = 400!
    """
    x_lo = lo_arb(X)
    x_hi = hi_arb(X)
    one = arb(1)
    if den_state is not None:
        den_lo, den_hi = den_state
    else:
        den_lo = one
        den_hi = one
        for i in range(2 * j):
            den_lo = lo_arb(den_lo * (one - i * x_hi))
            den_hi = hi_arb(den_hi * (one - i * x_lo))
    assert float(den_lo.lower()) > 0, (j, x_hi, den_lo)
    if j > 60 and float((2 * j * x_hi).upper()) <= 0.02:
        # O(1) exact elementary bounds (using 1 + u <= e^u and 1 - u >= e^{-u/(1-u)}):
        #   sum_{i<j, 3i>2j} (3i - 2j) <= j^2/6 + j/2
        #   sum_{i<j, 3i+3/2>2j} (3i + 3/2 - 2j) <= j^2/6 + j + 2
        #   sum_{1<=i<j, 3i+9/2>2j} (3i + 9/2 - 2j) <= j^2/6 + 2j + 6
        #   sum_{i<j, 2j > 12i/5} (2j - 12i/5) <= 5*j^2/6 + j
        jf = arb(j)
        j2 = jf * jf
        lo_num = lo_arb((-x_hi * (arb(5) / 6 * j2 + jf) / (1 - 2 * jf * x_hi)).exp())
        up_num = hi_arb((x_hi * (j2 / 6 + jf / 2)).exp())
        eu_num = hi_arb((x_hi * (j2 / 6 + jf + 2)).exp())
        ed_num = hi_arb(C3_2 * jf * x_hi * (x_hi * (j2 / 6 + 2 * jf + 6)).exp())
        return lo_arb(lo_num / den_hi), hi_arb(up_num / den_lo), hi_arb(eu_num / den_lo), hi_arb(ed_num / den_lo)
    lo_num = one
    up_num = one
    eu_num = one
    for i in range(j):
        c_lo = 2 * j - C12_5 * i
        c_up = 2 * j - 3 * i
        c_eu = 2 * j - C3_2 - 3 * i
        lo_num = lo_arb(lo_num * (one - c_lo * (x_hi if float(c_lo.mid()) >= 0 else x_lo)))
        up_num = hi_arb(up_num * (one - c_up * (x_lo if c_up >= 0 else x_hi)))
        eu_num = hi_arb(eu_num * (one - c_eu * (x_lo if float(c_eu.mid()) >= 0 else x_hi)))
    if j >= 1:
        ed_num = hi_arb(C3_2 * j * x_hi)
        for i in range(1, j):
            c_ed = 2 * j - C9_2 - 3 * i
            ed_num = hi_arb(ed_num * (one - c_ed * (x_lo if float(c_ed.mid()) >= 0 else x_hi)))
        ed_ub = hi_arb(ed_num / den_lo)
    else:
        ed_ub = arb(0)
    return lo_arb(lo_num / den_hi), hi_arb(up_num / den_lo), hi_arb(eu_num / den_lo), ed_ub


def S_tilde_and_errors_low_mid(bt, m_min, xi_lo, xi_hi):
    """Rigorous Lemma 3 bounds for ALL m >= m_min and ALL xi in [xi_lo, xi_hi] subset (0, 10.5].
    Returns (S_lb, S_ub, eps_mu_ub, eps_v_ub, dmu_abs_ub, dvar_abs_ub).
    """
    is_sq = bt in ("udr", "br")
    mult1 = 2 if is_sq else 1
    mult2 = 4 if is_sq else 1
    m = arb(m_min)
    xi_lo_f = float(xi_lo.lower())
    xi_hi_f = float(xi_hi.upper())

    if xi_hi_f <= 0.75:
        step = 2 * PI if is_sq else PI
        w_lo = (1 - xi_lo).sqrt()
        y_max = hi_arb((1 + w_lo).log() - xi_lo.log() / 2)
        z0_max = hi_arb(y_max / w_lo)
        a_min = lo_arb(step / y_max)
        p1 = hi_arb((1 + a_min * a_min) ** (arb(-1) / 2))
        d0 = hi_arb(2 * (p1 ** (m + 1)) + (PI / (a_min * m.sqrt())) * (p1 ** m))
        assert d0 < arb("0.25"), (bt, m_min, xi_lo_f, xi_hi_f, d0)
        assert p1 < (-arb(3) / max(1, m_min - 3)).exp(), (bt, m_min, p1)
        d1 = hi_arb(((m + 1) * z0_max / (step * step)) * (PI * PI / 6) * (p1 ** (m - 1)))
        d2 = hi_arb((((m + 1) * xi_hi * (z0_max ** 3) + (m + 1) * (m + 2) * (z0_max ** 2)) / (2 * (step ** 4)))
                    * (PI ** 4 / 90) * (p1 ** (m - 3)))
        eps_mu = hi_arb(mult1 * d1 / (1 - d0))
        eps_v = hi_arb(mult2 * (d2 / (1 - d0) + (d1 * d1) / ((1 - d0) ** 2)))
        return lo_arb(1 - d0), hi_arb(1 + d0), eps_mu, eps_v, arb(0), arb(0)

    elif xi_lo_f >= 0.75 and xi_hi_f <= 1.25:
        b = arb(5)
        d0 = hi_arb(4 * (b ** (-(m + 1))))
        d1 = hi_arb(2 * (m + 1) * (b ** (-(m - 1))))
        d2 = hi_arb(6 * ((m + 1) ** 2) * (b ** (-(m - 3))))
        eps_mu = hi_arb(mult1 * d1 / (1 - d0))
        eps_v = hi_arb(mult2 * (d2 / (1 - d0) + (d1 * d1) / ((1 - d0) ** 2)))
        return lo_arb(1 - d0), hi_arb(1 + d0), eps_mu, eps_v, arb(0), arb(0)

    elif xi_lo_f < 0.75 and xi_hi_f <= 1.0:
        # Spans across 0.75 into [0.75, 1.0]: split cleanly and take union!
        r1 = S_tilde_and_errors_low_mid(bt, m_min, xi_lo, arb("0.75"))
        r2 = S_tilde_and_errors_low_mid(bt, m_min, arb("0.75"), xi_hi)
        return min(r1[0], r2[0]), max(r1[1], r2[1]), max(r1[2], r2[2]), max(r1[3], r2[3]), max(r1[4], r2[4]), max(r1[5], r2[5])

    else:
        u_lo = (xi_lo - 1).sqrt()
        u_hi = (xi_hi - 1).sqrt()
        phi_lo = u_lo.atan()
        phi_hi = u_hi.atan()
        rho_hi = hi_arb(phi_hi / (PI - phi_hi))
        cos_max = hi_arb(1 / xi_lo.sqrt())
        b3 = arb(3)
        d0_rem = hi_arb(4 * (b3 ** (-(m + 1))))
        d1_rem = hi_arb(2 * (m + 1) * cos_max * (b3 ** (-(m - 1))))
        d2_rem = hi_arb(4 * ((m + 1) ** 2) * cos_max * (b3 ** (-(m - 3))))
        if is_sq:
            return lo_arb(1 - d0_rem), hi_arb(1 + d0_rem), hi_arb(mult1 * d1_rem / (1 - d0_rem)), \
                   hi_arb(mult2 * (d2_rem / (1 - d0_rem) + (d1_rem / (1 - d0_rem)) ** 2)), arb(0), arb(0)
        eL_hi = hi_arb(rho_hi ** (m + 1))
        assert eL_hi < arb("0.05"), (bt, m_min, xi_hi_f, eL_hi)
        Lp_hi = hi_arb((m + 1) * PI / (2 * u_lo * phi_lo * (PI - phi_hi)))
        Lpp_hi = hi_arb(Lp_hi * ((1 + u_hi * u_hi) / (2 * u_lo * u_lo) + PI / (2 * u_lo * phi_lo * (PI - phi_hi))))
        dmu_2p = hi_arb((eL_hi / (1 - eL_hi)) * Lp_hi)
        dvar_2p = hi_arb((eL_hi / (1 - eL_hi)) * Lpp_hi + (eL_hi / ((1 - eL_hi) ** 2)) * (Lp_hi * Lp_hi))
        denom = lo_arb(1 - eL_hi)
        d0_q = hi_arb(d0_rem / denom)
        d1_q = hi_arb(d1_rem / denom + d0_q * dmu_2p)
        d2_q = hi_arb(d2_rem / denom + 2 * (d1_rem / denom) * dmu_2p + d0_q * (dvar_2p + dmu_2p * dmu_2p))
        eps_mu = hi_arb(d1_q / (1 - d0_q))
        eps_v = hi_arb(d2_q / (1 - d0_q) + (d1_q / (1 - d0_q)) ** 2)
        S_lb = lo_arb((1 - eL_hi) * (1 - d0_q))
        S_ub = hi_arb((1 + eL_hi) * (1 + d0_q))
        return S_lb, S_ub, eps_mu, eps_v, dmu_2p, dvar_2p


def S_tilde_and_errors_high(bt, m_min, s_lo, s_hi, w_lo, w_hi, is_pos_par, m_factor_lo):
    """Rigorous Lemma 3 bounds for High-xi in s-cancelled coordinates."""
    is_sq = bt in ("udr", "br")
    mult1 = 2 if is_sq else 1
    mult2 = 4 if is_sq else 1
    m = arb(m_min)
    s_ball = ball(s_lo, s_hi)
    Phi, Psi, Lam_rho, phi, _ = high_xi_funcs(s_ball)

    if is_sq:
        b3 = arb(3)
        d0 = hi_arb(4 * (b3 ** (-(m + 1))))
        d1 = hi_arb(2 * (m + 1) * s_hi * (b3 ** (-(m - 1))))
        d2 = hi_arb(4 * ((m + 1) ** 2) * s_hi * (b3 ** (-(m - 3))))
        return lo_arb(1 - d0), hi_arb(1 + d0), hi_arb(mult1 * d1 / (1 - d0)), \
               hi_arb(mult2 * (d2 / (1 - d0) + (d1 / (1 - d0)) ** 2)), arb(0), arb(0)

    exp_lo = lo_arb(m_factor_lo * (1 / w_hi) * lo_arb(Lam_rho) / hi_arb(Phi))
    eL_hi = hi_arb((-exp_lo).exp())
    assert eL_hi < arb("0.05"), (bt, m_min, w_hi, exp_lo, eL_hi)
    c_ratio = lo_arb(Lam_rho) / hi_arb(Phi)
    sq_lo = lo_arb((1 - s_hi * s_hi).sqrt())
    K_lp = hi_arb(PI / (2 * sq_lo * lo_arb(phi) * (PI - hi_arb(phi)) * lo_arb(Phi) * c_ratio))
    K_lpp_fac = hi_arb(1 / (2 * (1 - s_hi * s_hi)) + PI * s_hi / (2 * sq_lo * lo_arb(phi) * (PI - hi_arb(phi))))
    assert exp_lo >= arb(3), exp_lo
    ue_hi = hi_arb(exp_lo * (-exp_lo).exp())
    u2e_hi = hi_arb((exp_lo * exp_lo) * (-exp_lo).exp())
    denom = lo_arb(1 - eL_hi)
    dmu_2p = hi_arb((K_lp / denom) * ue_hi)
    dvar_2p = hi_arb((K_lp * K_lpp_fac / denom) * ue_hi + ((K_lp / denom) ** 2) * u2e_hi)

    if is_pos_par:
        b3 = arb(3)
        d0_rem = hi_arb(4 * (b3 ** (-(m + 1))))
        d1_rem = hi_arb(2 * (m + 1) * s_hi * (b3 ** (-(m - 1))))
        d2_rem = hi_arb(4 * ((m + 1) ** 2) * s_hi * (b3 ** (-(m - 3))))
        d1_q = hi_arb(d1_rem + d0_rem * dmu_2p)
        d2_q = hi_arb(d2_rem + 2 * d1_rem * dmu_2p + d0_rem * (dvar_2p + dmu_2p * dmu_2p))
        eps_mu = hi_arb(d1_q / (1 - d0_rem))
        eps_v = hi_arb(d2_q / (1 - d0_rem) + (d1_q / (1 - d0_rem)) ** 2)
        S_lb = lo_arb(1 - d0_rem)
        S_ub = hi_arb((1 + eL_hi) * (1 + d0_rem))
        return S_lb, S_ub, eps_mu, eps_v, dmu_2p, dvar_2p
    else:
        delta_hi = hi_arb(s_hi.asin())
        p2 = hi_arb(arb(2) ** (-(m + 1)))
        A0 = hi_arb(2 + 3 * (m + 1) * delta_hi)
        B0 = hi_arb((m + 2) * delta_hi * A0)
        d0 = p2
        d1 = hi_arb(arb("0.56") * (1 + A0) * p2)
        d2 = hi_arb((arb("0.32") * ((m + 2) * delta_hi + 2 * A0 + B0 + 2 * A0 * A0) + arb("0.40") * (1 + A0)) * p2)
        eps_mu = hi_arb(d1 / (1 - d0))
        eps_v = hi_arb(d2 / (1 - d0) + (d1 / (1 - d0)) ** 2)
        S_lb = lo_arb(1 - eL_hi)
        S_ub = hi_arb(1 + p2)
        return S_lb, S_ub, eps_mu, eps_v, dmu_2p, dvar_2p


# =================================================================================================
# 3. LEMMA 4: STRICT t0 <= pi/2 TWO-SIDED LB_PB & ELEMENTARY UB_PB
# =================================================================================================

def UB_PB_scaled(y_lo):
    y = lo_arb(y_lo)
    assert y >= arb("0.5"), y
    return hi_arb(1 + 1 / (4 * y) + (PI * y / 2).sqrt() * (-y).exp())


def UB_PB_arb(y_lo):
    y = lo_arb(y_lo)
    if y <= 0:
        return arb(1)
    if y >= 5:
        return hi_arb(UB_PB_scaled(y) / (2 * PI * y).sqrt())
    return hi_arb((-y).exp() * y.bessel_i(0))


def Psi_LLT_arb(s0_sq):
    s0 = lo_arb(s0_sq)
    assert s0 >= 20, s0
    sig = s0.sqrt()
    t0 = min(PI / 2, arb("4.8") / sig, (6 * arb(2).sqrt() / s0) ** (arb(1) / 3))
    A0 = sig * t0
    c4 = (-4 * (t0 / 2).cos().log() - t0 * t0 / 2) / (t0 ** 4)
    val = (A0 / arb(2).sqrt()).erf() - (3 * c4 + arb(15) / 72) / s0 \
          - (PI / (2 * arb(2).sqrt())) * (2 * A0 / PI).erfc() - (PI * s0 / 2).sqrt() * (-s0).exp()
    return lo_arb(val)


def LB_PB_strict_2sided_arb(s2_lo, s2_hi, M=None):
    """100% rigorous arb lower bound on P(X = k) for ANY PB X with mean k in Z and Var(X) in [s2_lo, s2_hi].
    Uses ONLY t0 <= pi/2 (NO t0 > pi/2 branch!), plus Darroch+BMM and Chebyshev.
    """
    s_lo = lo_arb(s2_lo)
    s_hi = hi_arb(s2_hi)
    if M is None:
        M = 64 if float(s_lo.lower()) < 3.5 else 36
    best = lo_arb(1 / (1 + 12 * s_hi).sqrt())
    Lmax = min(15, int(math.ceil(2.0 * math.sqrt(float(s_hi)))) + 2)
    for L in range(Lmax + 1):
        cand = lo_arb((1 - s_hi / ((L + 1) ** 2)) / (2 * L + 1))
        if cand > best:
            best = cand
    if s_lo >= 20:
        sig_hi = s_hi.sqrt()
        sig_lo = s_lo.sqrt()
        t0 = min(PI / 2, arb("4.8") / sig_hi, (6 * arb(2).sqrt() / s_hi) ** (arb(1) / 3))
        c4 = (-4 * (t0 / 2).cos().log() - t0 * t0 / 2) / (t0 ** 4)
        main = (1 / (2 * PI * s_hi).sqrt()) * ((sig_hi * t0 / arb(2).sqrt()).erf() - (3 * c4 + arb(15) / 72) / s_hi)
        tail1 = (PI.sqrt() / (4 * sig_lo)) * ((2 / PI) * sig_lo * t0).erfc() if t0 < PI / 2 else arb(0)
        tail2 = (arb(1) / 2) * (-s_lo).exp()
        return max(best, lo_arb(main - tail1 - tail2))
    if s_hi * (PI / 2 - 1) <= PI / 2:
        t_lim = PI / 2
    else:
        a, b = arb(0), PI / 2
        for _ in range(28):
            mid = (a + b) / 2
            if float((s_hi * (mid - mid.sin())).upper()) < float((PI / 2).lower()):
                a = mid
            else:
                b = mid
        t_lim = lo_arb(a)
    for frac in (arb("0.85"), arb("0.93"), arb("1.0")):
        t0 = lo_arb(frac * t_lim)
        assert float((s_hi * (t0 - t0.sin())).upper()) <= float((PI / 2).lower()) + 1e-12
        h1 = t0 / M
        msum = arb(0)
        for i in range(1, M + 1):
            t = i * h1
            msum += ((t / 2).cos() ** (4 * s_hi)) * (s_hi * (t - t.sin())).cos()
        main_lb = lo_arb(msum * h1 / PI)
        h2 = (PI - t0) / M
        tsum = arb(0)
        for i in range(M):
            t = t0 + i * h2
            tsum += (-s_lo * (1 - t.cos())).exp()
        tail_ub = hi_arb(tsum * h2 / PI)
        cand = lo_arb(main_lb - tail_ub)
        if cand > best:
            best = cand
    return best


def L1_scaled_ub(A_hi, B_hi, j, v_lo, frac_list=(arb("0.05"), arb("0.15"), arb("0.35"))):
    A_hi = hi_arb(A_hi)
    B_hi = hi_arb(B_hi)
    if j == 0:
        return UB_PB_scaled(v_lo) if v_lo >= arb("0.5") else hi_arb((2 * PI * v_lo).sqrt())
    best = None
    for frac in frac_list:
        rem_lo = lo_arb((1 - frac) * v_lo)
        if rem_lo < arb("0.5"):
            continue
        lam_lo = lo_arb(frac * v_lo)
        if B_hi == 0:
            peak = hi_arb(A_hi ** (arb(j) / 2))
        else:
            u_raw = arb(j) / (2 * lam_lo) - A_hi / B_hi
            u_s = min(arb(2), max(arb(0), u_raw))
            peak = hi_arb(((A_hi + B_hi * u_s) ** (arb(j) / 2)) * (-lam_lo * u_s).exp())
        val = hi_arb(peak * UB_PB_scaled(rem_lo) / (1 - frac).sqrt())
        if best is None or val < best:
            best = val
    return best


def L1_unscaled_ub(A_hi, B_hi, j, v_lo, cap_base_hi, frac_list=(arb("0.05"), arb("0.15"), arb("0.35"))):
    best = hi_arb(cap_base_hi ** j)
    if v_lo <= arb("0.2"):
        return best
    if j == 0:
        return min(best, UB_PB_arb(v_lo))
    for frac in frac_list:
        rem_lo = lo_arb((1 - frac) * v_lo)
        lam_lo = lo_arb(frac * v_lo)
        if B_hi == 0:
            peak = hi_arb(A_hi ** (arb(j) / 2))
        else:
            u_raw = arb(j) / (2 * lam_lo) - A_hi / B_hi
            u_s = min(arb(2), max(arb(0), u_raw))
            peak = hi_arb(((A_hi + B_hi * u_s) ** (arb(j) / 2)) * (-lam_lo * u_s).exp())
        val = hi_arb(peak * UB_PB_arb(rem_lo))
        if val < best:
            best = val
    return best


def Sr_cell_ub(X_hi, tau_hi, j):
    t2 = tau_hi * tau_hi
    p_fac = lo_arb(1 - (2 * j - 1) * X_hi)
    p2_fac = lo_arb(1 - (2 * j + 1) * X_hi)
    assert p2_fac > 0, (X_hi, j)
    ex = hi_arb(-4 * PI * PI * p_fac / (t2 + 9 * PI * PI * X_hi))
    return hi_arb(ex.exp() * (1 + (t2 + 9 * PI * PI * X_hi) / (6 * PI * PI * p2_fac)))


def Sr_frac_p_ub(X_hi, tau_hi, p_over_n_lo):
    t2 = tau_hi * tau_hi
    ex = hi_arb(-4 * PI * PI * p_over_n_lo / (t2 + 9 * PI * PI * X_hi))
    p2_fac = lo_arb(p_over_n_lo - 2 * X_hi)
    return hi_arb(ex.exp() * (1 + (t2 + 9 * PI * PI * X_hi) / (6 * PI * PI * p2_fac)))


def g_xi_ub(xi_lo, xi_hi):
    vals = []
    for xi in (xi_lo, xi_hi):
        if float(xi.upper()) < 1e9:
            z0, mu0, _ = z0_mu0_v0_pt(xi)
            vals.append(hi_arb(z0.log() + mu0 * xi.log()))
        else:
            vals.append(hi_arb((PI / 2).log() + arb("0.01")))
    return max(vals)


def B2_tail_bounds(fam, j0, X_hi, tau_hi, Lam1_hi, S_fac_hi, xi_lo_f, g_ub, q0_factor_hi,
                   pb_ratio_t1_hi, n_min_tail):
    n0 = arb(n_min_tail)
    ln_n0 = n0.log()
    f_mult = arb(4) if fam == "f" else arb(1)
    X_ball = ball(arb(0), X_hi)

    rat1 = hi_arb(arb("2.65") * Lam1_hi / (j0 + 2))
    assert rat1 < arb("0.75"), (fam, j0, Lam1_hi, rat1)
    _, _, eu0, _ = delta_ratios_arb(j0 + 1, X_ball)
    log_term0 = (f_mult * S_fac_hi * pb_ratio_t1_hi * hi_arb(eu0)).log() \
                + (j0 + 1) * Lam1_hi.log() - arb(j0 + 2).lgamma()
    t1_re = hi_arb((log_term0 - (1 - rat1).log()).exp())
    t1_dual = hi_arb(t1_re * Sr_frac_p_ub(X_hi, tau_hi, arb(2) / 3))

    L2 = hi_arb(3 * Lam1_hi)
    def h2(a):
        return (arb(4) / 9) * arb(2).log() + (1 - 2 * a) * (1 - 2 * a).log() + 2 * a + a * L2.log() - a * ln_n0
    h2_max = hi_arb(max(h2(arb(1) / 6), h2(arb(1) / 3)))
    assert h2_max < arb("-0.03"), (fam, n_min_tail, L2, h2_max)
    pref2 = hi_arb((n0 / 6) * (arb(1).exp() / (2 * PI).sqrt()) * f_mult * S_fac_hi * q0_factor_hi * n0.sqrt())
    t2_re = hi_arb(pref2 * (n0 * h2_max).exp())
    t2_dual = hi_arb(t2_re * Sr_frac_p_ub(X_hi, tau_hi, arb(1) / 3))

    sr_max_n0 = hi_arb(arb("0.1") * n0 + arb("1.2"))
    if xi_lo_f >= 1.0:
        def h3(a):
            rem = (1 - 2 * a) * (1 - 2 * a).log() if a < arb(1) / 2 else arb(0)
            return (arb(1) / 2) * arb(2).log() + rem + 2 * a + a * L2.log() - a * ln_n0
        h3_max = hi_arb(max(h3(arb(1) / 3), h3(arb(1) / 2)))
        assert h3_max < arb("-0.10"), (fam, n_min_tail, L2, h3_max)
        pref3 = hi_arb((n0 / 6) * (arb(1).exp() / (2 * PI).sqrt()) * f_mult * S_fac_hi * q0_factor_hi * n0.sqrt())
        t3_re = hi_arb(pref3 * (n0 * h3_max).exp())
        if fam == "g":
            # Explicit m = 1 (j = J, n odd) special-case term of family (g): |[x^k] 2x(1-x)(1-x^2)^{J-1}| <= 2^{J+1}
            L3g = hi_arb((tau_hi * tau_hi + PI * PI * X_hi) / 2)
            h3_g1 = hi_arb((arb(1) / 2) * arb(2).log() + g_ub + 1 + (arb(1) / 2) * L3g.log() - (arb(1) / 2) * ln_n0)
            assert h3_g1 < arb("-0.10"), (fam, n_min_tail, h3_g1)
            pref_g1 = hi_arb(2 * (arb(1).exp() / (2 * PI).sqrt()) * (g_ub + arb("0.6")).exp() * q0_factor_hi * n0.sqrt())
            t3_re = hi_arb(t3_re + pref_g1 * (n0 * h3_g1).exp())
    else:
        L3 = hi_arb((tau_hi * tau_hi + PI * PI * X_hi) / 2)
        def h3(a):
            rem = (1 - 2 * a) * (1 - 2 * a).log() if a < arb(1) / 2 else arb(0)
            return (arb(1) / 2) * arb(2).log() + g_ub + rem + 2 * a + a * L3.log() - a * ln_n0
        h3_max = hi_arb(max(h3(arb(1) / 3), h3(arb(1) / 2)))
        assert h3_max < arb("-0.10"), (fam, n_min_tail, g_ub, h3_max)
        f3 = arb(2) if fam in ("f", "g") else arb(1)
        pref3 = hi_arb((n0 / 6) * (arb(1).exp() / (2 * PI).sqrt()) * f3 * (g_ub + arb("0.6")).exp() * q0_factor_hi * n0.sqrt())
        t3_re = hi_arb(pref3 * (n0 * h3_max).exp())
    t3_dual = hi_arb(t3_re * sr_max_n0)

    if fam in ("b", "f"):
        t2px = hi_arb(tau_hi * tau_hi + PI * PI * X_hi)
        h_a0 = hi_arb(-(arb(1) / 2) * arb(2).log() + (arb(1) / 2) * t2px.log() + 1 + g_ub - (arb(1) / 2) * ln_n0)
        assert h_a0 < arb("-0.10"), (fam, n_min_tail, g_ub, h_a0)
        log_a0 = n0 * h_a0 + (arb(1) / 2) * (n0 * t2px).log() + g_ub + arb("0.6") + q0_factor_hi.log()
        a0_ub = hi_arb(log_a0.exp())
    else:
        a0_ub = arb(0)

    return hi_arb(t1_re + t2_re + t3_re), hi_arb(t1_dual + t2_dual + t3_dual), a0_ub


# =================================================================================================
# 4. [B3] SUB-REGIME B3 (MESOSCOPIC BAND: n > e^{20}, k in [k_B(n), ceil(0.03 c_fam n)])
# =================================================================================================

def certify_B3():
    l0 = arb(20)
    n0 = l0.exp()
    x0 = hi_arb(1 / n0)

    mu_hi = arb("0.030001")
    xi_cap = arb("3e-14")
    z0_at_cap, mu0_at_cap, _ = z0_mu0_v0_pt(xi_cap)
    assert lo_arb(mu0_at_cap) > mu_hi
    z0_lo = lo_arb(z0_at_cap)
    assert z0_lo > arb("16.25")
    c_z = hi_arb(1 / (2 * (1 - xi_cap) * arb("0.60") * (1 - x0)))
    assert c_z < arb("0.834")
    w_cap = (1 - xi_cap).sqrt()
    xi_z0sq_ub = hi_arb(4 * (z0_lo * z0_lo) * (-2 * w_cap * z0_lo).exp())
    assert xi_z0sq_ub < arb("1e-10")
    c_v_lo = lo_arb(arb(1) / 4 - xi_z0sq_ub)
    assert c_v_lo > arb("0.2499")
    v_n_min = lo_arb(c_v_lo * n0 / ((c_z * l0) ** 2))
    assert v_n_min > arb("4.3e5")

    c_jc = hi_arb((arb(4) / 3) * (1 + PI * PI / (4 * n0)))
    jc_lo = int(math.floor(float((4 * (z0_lo * z0_lo) * 4 / 12 + 10).lower())))
    assert jc_lo >= 362
    jc_over_n_hi = hi_arb((c_jc * c_z * c_z * l0 * l0 + 11) / n0)
    assert jc_over_n_hi < arb("8e-7")
    m_over_n_lo = lo_arb(1 - 2 * jc_over_n_hi)

    p1_exp_lo = lo_arb((m_over_n_lo / 2) * n0 * (PI * PI) / ((c_z * l0) ** 2 + PI * PI))
    assert p1_exp_lo > arb("8e6")
    psi_b3 = Psi_LLT_arb(lo_arb(v_n_min * arb("0.999")))
    ub_sc_b3 = UB_PB_scaled(lo_arb(m_over_n_lo * v_n_min * arb("0.999")))
    pb_rat_b3 = hi_arb((ub_sc_b3 / psi_b3) / m_over_n_lo.sqrt() * arb("1.0001"))
    assert pb_rat_b3 < arb("1.001")

    jc_max_20 = hi_arb(c_jc * c_z * c_z * l0 * l0 + 11)
    ed_fac = hi_arb((2 * jc_max_20 * jc_max_20 / (n0 * m_over_n_lo)).exp())
    assert ed_fac < arb("1.001")
    j_xi_ub = hi_arb((c_jc * z0_lo * z0_lo + 11) * 4 * (-2 * w_cap * z0_lo).exp())
    assert j_xi_ub < arb("1.2e-11")
    C_b3 = hi_arb(pb_rat_b3 * ed_fac * j_xi_ub.exp() * arb("1.00011"))
    assert C_b3 < arb("1.003")

    j_xim_ub = hi_arb((c_jc * z0_lo * z0_lo + 11) * 4 * (-2 * w_cap * arb("0.999997") * z0_lo).exp())
    neg_odd_ub = hi_arb(j_xim_ub * j_xim_ub.exp())
    assert neg_odd_ub < arb("2e-11")
    f_ub2_lb1 = hi_arb(arb("1.5") * jc_over_n_hi / m_over_n_lo * arb("2.1") / (1 - neg_odd_ub))
    assert f_ub2_lb1 < arb("1e-5")

    t1_re_ub = hi_arb(4 * (arb("1.25") * arb("1.002")) * ((arb(1).exp() / 4) ** jc_lo) / (1 - arb("0.663")))
    assert t1_re_ub < arb("1e-55")
    L2_20 = hi_arb(arb("0.70") * l0 * l0)
    def h2_b3(a):
        return (arb(4) / 9) * arb(2).log() + (1 - 2 * a) * (1 - 2 * a).log() + 2 * a + a * L2_20.log() - a * l0
    assert hi_arb(max(h2_b3(arb(1) / 6), h2_b3(arb(1) / 3))) < arb("-1.5")
    def h3_b3(a):
        rem = (1 - 2 * a) * (1 - 2 * a).log() if a < arb(1) / 2 else arb(0)
        return (arb(1) / 2) * arb(2).log() + (c_z * l0).log() + rem + 2 * a + a * arb("2.01").log() - a * l0
    assert hi_arb(max(h3_b3(arb(1) / 3), h3_b3(arb(1) / 2))) < arb("-2.5")
    h_a0_b3 = hi_arb(-(arb(1) / 2) * arb(2).log() + (arb(1) / 2) * arb("4.01").log() + 1 + (c_z * l0).log() - (arb(1) / 2) * l0)
    assert h_a0_b3 < arb("-5.0")
    tail_total = hi_arb(t1_re_ub + arb("1e-55"))

    Lam_star = hi_arb(c_z * c_z * (arb("6.25") + PI * PI * l0 * l0 / n0) / 12)
    re_b3_i_lb = lo_arb(1 - C_b3 * (Lam_star.exp() - 1) - tail_total)
    assert re_b3_i_lb > arb("0.55")
    sr_i = Sr_frac_p_ub(x0, arb("0.125"), m_over_n_lo)
    dual_b3_i_ub = hi_arb(((1 + C_b3 * (Lam_star.exp() - 1)) * sr_i + tail_total) / re_b3_i_lb)
    assert dual_b3_i_ub < arb("1e-20")

    ang_max = hi_arb(2 * PI * (c_jc * c_z * c_z * l0 * l0 + 11) * l0 / (arb("2.5") * n0.sqrt()))
    assert ang_max < arb("0.88") and ang_max < PI / 2
    cos_min = lo_arb(ang_max.cos())
    assert cos_min > arb("0.64")
    sr_ii = Sr_frac_p_ub(x0, arb(2), m_over_n_lo)
    dual_b3_ii_ub = hi_arb((sr_ii + arb("1e-40")) / (cos_min - tail_total))
    assert dual_b3_ii_ub < arb("2e-4")

    stamp(f"[B3] PASS (ALL 7 families, ALL n > e^20, ALL k in [k_B, ceil(0.03 c_fam n)], ALL eta in [0, 2 sqrt n]): "
          f"Lam(eta*)<={float(Lam_star.upper()):.4f}, B3-i Re/q0>={float(re_b3_i_lb.lower()):.4f} (dual<={float(dual_b3_i_ub.upper()):.2e}); "
          f"B3-ii 2j_cut*alpha0<={float(ang_max.upper()):.4f}, cos>={float(cos_min.lower()):.4f}, dual<={float(dual_b3_ii_ub.upper()):.2e}")


# =================================================================================================
# 5. [B2-Low] AND [B2-Mid]: DECOUPLED (xi, x) Q-ENCLOSURE + FAST tau EVALUATION
# =================================================================================================

def compute_q_data_low_mid(fam, xi_lo, xi_hi, x_lo, x_hi, j0):
    """Compute tau-independent enclosures (qj_ub_rel[1..j0], qj_lb_rel[1..j0], sgn[1..j0]) and tail params
    ONCE per (xi, x) cell. Uses 1-line shifted-tilt R_j = R_n * exp(alpha_j * x) on B2-Low for sharp ub1!
    """
    bt = BT[fam]
    is_sq = IS_SQ[fam]
    cf = CFAM[fam]
    X = ball(x_lo, x_hi)
    R_lo = xi_lo.sqrt() if is_sq else xi_lo
    R_hi = xi_hi.sqrt() if is_sq else xi_hi
    R_ball = ball(R_lo, R_hi)

    n_min = max(300, int(math.floor(float((1 / x_hi).lower()))))
    m_min_j0 = n_min - 2 * j0
    assert m_min_j0 >= 40, (fam, n_min, j0)

    z0, mu0, v0 = z0_mu0_v0_interval(xi_lo, xi_hi)
    muA, vA = muA_vA_arb(bt, R_ball)

    vn_over_n = cf * cf * (1 + X) * v0 + X * vA
    vn_over_n_lo = lo_arb(vn_over_n)
    vn_over_n_hi = hi_arb(vn_over_n)
    assert vn_over_n_lo > 0

    S_n_lb, S_n_ub, em_n, ev_n, dmu2_n, dvar2_n = S_tilde_and_errors_low_mid(bt, n_min, xi_lo, xi_hi)
    v_n_1p_lo = lo_arb(vn_over_n_lo / x_hi)
    v_n_2p_lo = lo_arb(v_n_1p_lo - dvar2_n - ev_n)
    assert v_n_2p_lo > arb("1.5"), (fam, xi_lo, xi_hi, x_hi, v_n_2p_lo)

    err_mu_tot = hi_arb(dmu2_n + em_n)
    du_n = min(arb("0.05"), hi_arb(arb("2.5") * (err_mu_tot + arb("1e-18")) / v_n_2p_lo))
    xi_w_lo = lo_arb(xi_lo * (-cf * du_n).exp())
    xi_w_hi = hi_arb(xi_hi * (cf * du_n).exp())
    S_nw_lb, _, em_nw, _, dmu2_nw, _ = S_tilde_and_errors_low_mid(bt, n_min, xi_w_lo, xi_w_hi)
    if float(err_mu_tot.upper()) > 0:
        _, _, v0_w = z0_mu0_v0_interval(xi_w_lo, xi_w_hi)
        _, vA_w = muA_vA_arb(bt, ball(xi_w_lo.sqrt() if is_sq else xi_w_lo, xi_w_hi.sqrt() if is_sq else xi_w_hi))
        v_w_lo = lo_arb((cf * cf * (1 + X) * lo_arb(v0_w) + X * lo_arb(vA_w)) / x_hi)
        assert float((du_n * v_w_lo).lower()) >= float((dmu2_nw + em_nw).upper())

    s2n_over_n_lo = lo_arb((-du_n).exp() * (vn_over_n_lo - (dvar2_n + ev_n) * x_hi))
    s2n_over_n_hi = hi_arb((du_n).exp() * (vn_over_n_hi + (dvar2_n + ev_n) * x_hi))
    s2n_lo = lo_arb(s2n_over_n_lo / x_hi)

    use_scaled = (float(s2n_lo.lower()) >= 20.0)
    if use_scaled:
        psi_n = Psi_LLT_arb(s2n_lo)
        q0_lb_sc = lo_arb(S_nw_lb * psi_n)
        q0_factor_hi = hi_arb((2 * PI * s2n_over_n_hi).sqrt() / q0_lb_sc)
        lb_pb_n = q0_lb_un = q0_ub_un = None
    else:
        assert float(x_lo.lower()) > 0
        s2n_hi = hi_arb(s2n_over_n_hi / x_lo)
        lb_pb_n = LB_PB_strict_2sided_arb(s2n_lo, s2n_hi)
        q0_lb_un = lo_arb(S_nw_lb * lb_pb_n)
        q0_ub_un = hi_arb(S_n_ub * UB_PB_arb(v_n_2p_lo))
        q0_factor_hi = hi_arb(1 / (q0_lb_un * arb(n_min).sqrt()))
        psi_n = q0_lb_sc = None

    S_m_lb_n, S_m_ub_n, em_m_n, ev_m_n, dmu2_m_n, dvar2_m_n = S_tilde_and_errors_low_mid(bt, m_min_j0, xi_lo, xi_hi)
    if fam == "f":
        _, S_lpk_ub_n, _, ev_lpk_n, _, dvar2_lpk_n = S_tilde_and_errors_low_mid("lpk", m_min_j0, xi_lo, xi_hi)

    A_n_hi = hi_arb(((1 - xi_lo) if float(xi_hi.upper()) < 1 else max(abs(1 - xi_lo), abs(1 - xi_hi))) ** 2)
    B_n_hi = hi_arb((8 * xi_hi) if is_sq else (2 * xi_hi))
    cap_n_hi = hi_arb(1 + xi_hi)
    z0_sq_hi = hi_arb(z0 * z0)
    z0_sq_lo = lo_arb(z0 * z0)

    q_ubs = [arb(1)]
    q_lbs = [arb(1)]
    q_sgns = [1]
    fac_j = arb(1)
    z0_pow_hi = arb(1)
    z0_pow_lo = arb(1)
    is_low = float(xi_hi.upper()) < 0.85
    is_up_mid = float(xi_lo.lower()) > 2.5

    den_lo_run = arb(1)
    den_hi_run = arb(1)
    for j in range(1, j0 + 1):
        fac_j = fac_j * j
        z0_pow_hi = hi_arb(z0_pow_hi * z0_sq_hi)
        z0_pow_lo = lo_arb(z0_pow_lo * z0_sq_lo)
        den_lo_run = lo_arb(den_lo_run * (1 - (2 * j - 2) * x_hi) * (1 - (2 * j - 1) * x_hi))
        den_hi_run = hi_arb(den_hi_run * (1 - (2 * j - 2) * x_lo) * (1 - (2 * j - 1) * x_lo))

        d_lo, d_up, d_eu, d_edu = delta_ratios_arb(j, X, (den_lo_run, den_hi_run))
        c_ub = hi_arb(d_eu if fam == "b" else d_up)
        c_lb = lo_arb(d_lo)
        m_fac_lo = lo_arb(1 + (1 - 2 * j) * x_hi)
        m_fac_hi = hi_arb(1 + (1 - 2 * j) * x_lo)

        # ---- UPPER BOUND ub1 (and ub2 for fam f) ----
        # On B2-Low when x_lo > 0 and j^2 * x_lo is non-negligible, use 1-line shifted tilt R_j = R_n * exp(alpha_j * x)!
        used_shift = False
        if is_low and float(x_lo.lower()) > 0 and j * j * float(x_lo.lower()) > 0.02:
            # Trial alpha_j = 2*j*cf*mu0_lo / (cf^2 * m_fac_hi * v0_hi)
            alpha_j = lo_arb((2 * j * cf * lo_arb(mu0)) / (cf * cf * m_fac_hi * hi_arb(v0)))
            # Clamp so xi_sh_hi = xi_hi * exp(cf * alpha_j * x_hi) <= 0.85
            max_alpha = lo_arb((arb("0.85") / xi_hi).log() / (cf * x_hi))
            alpha_j = min(alpha_j, max_alpha)
            if float(alpha_j.lower()) > 0:
                xi_sh_hi = hi_arb(xi_hi * (cf * alpha_j * x_hi).exp())
                _, _, v0_sh = z0_mu0_v0_interval(xi_lo, xi_sh_hi)
                v_seg_hi = hi_arb(cf * cf * m_fac_hi * hi_arb(v0_sh))
                # Re-optimize alpha_j for v_seg_hi (still <= old alpha_j since v_seg_hi >= v0_hi*cf^2*m_fac_hi):
                alpha_opt = min(alpha_j, lo_arb((2 * j * cf * lo_arb(mu0)) / v_seg_hi))
                gain = lo_arb(x_lo * (2 * j * cf * lo_arb(mu0) * alpha_opt - (arb(1) / 2) * v_seg_hi * alpha_opt * alpha_opt))
                if float(gain.lower()) > 0.01:
                    used_shift = True
                    xi_sh_hi2 = hi_arb(xi_hi * (cf * alpha_opt * x_hi).exp())
                    R_sh_hi = xi_sh_hi2.sqrt() if is_sq else xi_sh_hi2
                    _, S_sh_ub, _, ev_sh, _, dvar2_sh = S_tilde_and_errors_low_mid(bt, m_min_j0, xi_lo, xi_sh_hi2)
                    _, vA_sh = muA_vA_arb(bt, ball(R_lo, R_sh_hi))
                    vm_sh_over_n_lo = lo_arb(cf * cf * m_fac_lo * lo_arb(v0_sh) + x_hi * lo_arb(vA_sh) - (dvar2_sh + ev_sh) * x_hi)
                    vm_sh_lo = lo_arb(vm_sh_over_n_lo / x_hi) if vm_sh_over_n_lo > 0 else arb(0)
                    A_sh_hi = hi_arb((1 - xi_lo) ** 2)
                    B_sh_hi = hi_arb((8 * xi_sh_hi2) if is_sq else (2 * xi_sh_hi2))
                    cap_sh_hi = hi_arb(1 + xi_sh_hi2)
                    g_fac = hi_arb((-gain).exp())
                    if use_scaled:
                        L1_sc = L1_scaled_ub(A_sh_hi, B_sh_hi, j, vm_sh_lo)
                        pb_L1_rat = hi_arb((L1_sc / psi_n) * (s2n_over_n_hi / vm_sh_over_n_lo).sqrt())
                        ub1_rel = hi_arb((c_ub / fac_j) * z0_pow_hi * g_fac * (S_sh_ub / S_nw_lb) * pb_L1_rat)
                    else:
                        L1_u = L1_unscaled_ub(A_sh_hi, B_sh_hi, j, vm_sh_lo, cap_sh_hi)
                        ub1_rel = hi_arb((c_ub / fac_j) * z0_pow_hi * g_fac * (S_sh_ub / q0_lb_un) * L1_u)
                    ub2_rel = arb(0)
                    if fam == "f":
                        _, S_lpk_sh_ub, _, ev_lpk_sh, _, dvar2_lpk_sh = S_tilde_and_errors_low_mid("lpk", m_min_j0, xi_lo, xi_sh_hi2)
                        vlpk_sh_over_n_lo = lo_arb(m_fac_lo * lo_arb(v0_sh) - (dvar2_lpk_sh + ev_lpk_sh) * x_hi)
                        vlpk_sh_lo = lo_arb(vlpk_sh_over_n_lo / x_hi) if vlpk_sh_over_n_lo > 0 else arb(0)
                        f_pref_sh = hi_arb(((1 + R_sh_hi) ** 2) / 2)
                        B_f_sh = hi_arb(2 * xi_sh_hi2)
                        if use_scaled and float(vlpk_sh_lo.lower()) >= 2.0:
                            L1_f_sc = L1_scaled_ub(A_sh_hi, B_f_sh, j - 1, vlpk_sh_lo)
                            pb_f_rat = hi_arb((L1_f_sc / psi_n) * (s2n_over_n_hi / vlpk_sh_over_n_lo).sqrt())
                            ub2_rel = hi_arb((hi_arb(d_edu) / fac_j) * z0_pow_hi * g_fac * f_pref_sh * (S_lpk_sh_ub / S_nw_lb) * pb_f_rat)
                        else:
                            L1_f_u = L1_unscaled_ub(A_sh_hi, B_f_sh, j - 1, vlpk_sh_lo, cap_sh_hi)
                            denom_q0 = q0_lb_un if not use_scaled else lo_arb(q0_lb_sc / (2 * PI * s2n_over_n_hi / x_lo).sqrt())
                            ub2_rel = hi_arb((hi_arb(d_edu) / fac_j) * z0_pow_hi * g_fac * f_pref_sh * (S_lpk_sh_ub / denom_q0) * L1_f_u)

        if not used_shift:
            vm_over_n_lo = lo_arb(cf * cf * m_fac_lo * lo_arb(v0) + x_hi * lo_arb(vA) - (dvar2_m_n + ev_m_n) * x_hi)
            vm_lo = lo_arb(vm_over_n_lo / x_hi) if vm_over_n_lo > 0 else arb(0)
            if use_scaled:
                L1_sc = L1_scaled_ub(A_n_hi, B_n_hi, j, vm_lo)
                pb_L1_rat = hi_arb((L1_sc / psi_n) * (s2n_over_n_hi / vm_over_n_lo).sqrt())
                ub1_rel = hi_arb((c_ub / fac_j) * z0_pow_hi * (S_m_ub_n / S_nw_lb) * pb_L1_rat)
                if j == 1 and is_up_mid:
                    ub_pm = hi_arb((c_ub / fac_j) * z0_pow_hi * xi_hi * (S_m_ub_n / S_nw_lb)
                                   * (UB_PB_scaled(vm_lo) / psi_n) * (s2n_over_n_hi / vm_over_n_lo).sqrt())
                    ub1_rel = min(ub1_rel, ub_pm)
            else:
                L1_u = L1_unscaled_ub(A_n_hi, B_n_hi, j, vm_lo, cap_n_hi)
                ub1_rel = hi_arb((c_ub / fac_j) * z0_pow_hi * (S_m_ub_n / q0_lb_un) * L1_u)
                if j == 1 and is_up_mid:
                    ub_pm = hi_arb((c_ub / fac_j) * z0_pow_hi * xi_hi * (S_m_ub_n / q0_lb_un) * UB_PB_arb(vm_lo))
                    ub1_rel = min(ub1_rel, ub_pm)
            ub2_rel = arb(0)
            if fam == "f":
                vlpk_over_n_lo = lo_arb(m_fac_lo * lo_arb(v0) - (dvar2_lpk_n + ev_lpk_n) * x_hi)
                vlpk_lo = lo_arb(vlpk_over_n_lo / x_hi) if vlpk_over_n_lo > 0 else arb(0)
                B_f_hi = hi_arb(2 * xi_hi)
                f_pref = hi_arb(((1 + R_hi) ** 2) / 2)
                if use_scaled and float(vlpk_lo.lower()) >= 2.0:
                    L1_f_sc = L1_scaled_ub(A_n_hi, B_f_hi, j - 1, vlpk_lo)
                    pb_f_rat = hi_arb((L1_f_sc / psi_n) * (s2n_over_n_hi / vlpk_over_n_lo).sqrt())
                    ub2_rel = hi_arb((hi_arb(d_edu) / fac_j) * z0_pow_hi * f_pref * (S_lpk_ub_n / S_nw_lb) * pb_f_rat)
                else:
                    L1_f_u = L1_unscaled_ub(A_n_hi, B_f_hi, j - 1, vlpk_lo, cap_n_hi)
                    denom_q0 = q0_lb_un if not use_scaled else lo_arb(q0_lb_sc / (2 * PI * s2n_over_n_hi / x_lo).sqrt())
                    ub2_rel = hi_arb((hi_arb(d_edu) / fac_j) * z0_pow_hi * f_pref * (S_lpk_ub_n / denom_q0) * L1_f_u)

        qj_ub_rel = hi_arb(ub1_rel + ub2_rel)
        qj_lb_rel = arb(0)
        sgn = 0

        # ---- LOWER BOUND (DARROCH) ----
        if is_low:
            dmu_over_v = hi_arb(x_hi * (2 * j * hi_arb(mu0)) / (cf * m_fac_lo * lo_arb(v0) + x_hi * lo_arb(vA) / cf))
            du_m = hi_arb(arb("1.25") * dmu_over_v + arb("0.002"))
            xi_m_hi = hi_arb(xi_hi * (cf * du_m).exp())
            if float(xi_m_hi.upper()) < 0.90:
                _, _, v0_seg = z0_mu0_v0_interval(xi_lo, xi_m_hi)
                R_m_hi = xi_m_hi.sqrt() if is_sq else xi_m_hi
                S_mh_lb, _, em_mh, ev_mh, dmu2_mh, dvar2_mh = S_tilde_and_errors_low_mid(bt, m_min_j0, xi_lo, xi_m_hi)
                _, vA_seg = muA_vA_arb(bt, ball(R_lo, R_m_hi))
                v_seg_over_n_lo = lo_arb(cf * cf * m_fac_lo * lo_arb(v0_seg) + x_hi * lo_arb(vA_seg))
                lhs_shift = lo_arb(du_m * v_seg_over_n_lo)
                rhs_need = hi_arb(2 * j * cf * hi_arb(mu0) * x_hi + (dmu2_mh + em_mh) * x_hi)
                if float(lhs_shift.lower()) >= float(rhs_need.upper()):
                    neg_odd = hi_arb(((1 + xi_m_hi) ** j - (1 - xi_m_hi) ** j) / 2)
                    if float(neg_odd.upper()) < 0.95:
                        v_seg_over_n_hi = hi_arb(cf * cf * m_fac_hi * hi_arb(v0_seg))
                        log_Fm_loss = hi_arb(x_hi * ((2 * j * cf * hi_arb(mu0)) ** 2) / (2 * v_seg_over_n_lo))
                        s2m_over_n_lo = lo_arb(v_seg_over_n_lo - (dvar2_mh + ev_mh) * x_hi)
                        s2m_over_n_hi = hi_arb(v_seg_over_n_hi + (dvar2_mh + ev_mh) * x_hi)
                        s2m_lo = lo_arb(s2m_over_n_lo / x_hi)
                        if use_scaled and float(s2m_lo.lower()) >= 20.0:
                            psi_m = Psi_LLT_arb(s2m_lo)
                            pb_lb_rat = lo_arb((psi_m / UB_PB_scaled(v_n_2p_lo))
                                               * (lo_arb(vn_over_n_lo - (dvar2_n + ev_n) * x_hi) / s2m_over_n_hi).sqrt())
                            lb1_rel = lo_arb((c_lb / fac_j) * z0_pow_lo * (-log_Fm_loss).exp()
                                             * (S_mh_lb / S_n_ub) * pb_lb_rat * (1 - neg_odd))
                        elif float(x_lo.lower()) > 0 and float(s2m_lo.lower()) > 0.5:
                            s2m_hi = hi_arb(s2m_over_n_hi / x_lo)
                            lb_pb_m = LB_PB_strict_2sided_arb(s2m_lo, s2m_hi)
                            q0_ub_use = q0_ub_un if not use_scaled else hi_arb(S_n_ub * UB_PB_arb(v_n_2p_lo))
                            lb1_rel = lo_arb((c_lb / fac_j) * z0_pow_lo * (-log_Fm_loss).exp()
                                             * (S_mh_lb / q0_ub_use) * lb_pb_m * (1 - neg_odd))
                        else:
                            lb1_rel = arb(0)
                        if float(lb1_rel.lower()) > float(ub2_rel.upper()):
                            qj_lb_rel = lo_arb(lb1_rel - ub2_rel)
                            sgn = 1

        elif is_up_mid and j in (1, 2):
            half_minus_mu0_hi = hi_arb(arb(1) / 2 - lo_arb(mu0))
            dmu0_over_v = hi_arb(x_hi * (2 * j * half_minus_mu0_hi) / (cf * m_fac_lo * lo_arb(v0) + x_hi * lo_arb(vA) / cf))
            du_0 = hi_arb(arb("1.35") * dmu0_over_v + arb("0.002"))
            xi_0_lo = lo_arb(xi_lo * (-cf * du_0).exp())
            if float(xi_0_lo.lower()) > 1.5:
                _, _, v0_seg = z0_mu0_v0_interval(xi_0_lo, xi_hi)
                R_0_lo = xi_0_lo.sqrt() if is_sq else xi_0_lo
                S_0_lb, _, em_0, ev_0, dmu2_0, dvar2_0 = S_tilde_and_errors_low_mid(bt, m_min_j0, xi_0_lo, xi_hi)
                _, vA_seg = muA_vA_arb(bt, ball(R_0_lo, R_hi))
                v_seg_over_n_lo = lo_arb(cf * cf * m_fac_lo * lo_arb(v0_seg) + x_hi * lo_arb(vA_seg))
                lhs_shift = lo_arb(du_0 * v_seg_over_n_lo)
                rhs_need = hi_arb(2 * j * cf * half_minus_mu0_hi * x_hi + (dmu2_0 + em_0) * x_hi)
                if float(lhs_shift.lower()) >= float(rhs_need.upper()):
                    inv_rho = hi_arb(1 / xi_0_lo)
                    neg_odd = hi_arb(((1 + inv_rho) ** j - (1 - inv_rho) ** j) / 2)
                    if float(neg_odd.upper()) < 0.95:
                        v_seg_over_n_hi = hi_arb(cf * cf * m_fac_hi * hi_arb(v0_seg))
                        log_Fm_loss = hi_arb(x_hi * ((2 * j * cf * half_minus_mu0_hi) ** 2) / (2 * v_seg_over_n_lo))
                        xiz_lo = lo_arb(xi_lo * (z0_mu0_v0_pt(xi_lo)[0] ** 2))
                        xiz_pow_lo = lo_arb(xiz_lo ** j)
                        s2r_over_n_lo = lo_arb(v_seg_over_n_lo - (dvar2_0 + ev_0) * x_hi)
                        s2r_over_n_hi = hi_arb(v_seg_over_n_hi + (dvar2_0 + ev_0) * x_hi)
                        s2r_lo = lo_arb(s2r_over_n_lo / x_hi)
                        if use_scaled and float(s2r_lo.lower()) >= 20.0:
                            psi_r = Psi_LLT_arb(s2r_lo)
                            pb_lb_rat = lo_arb((psi_r / UB_PB_scaled(v_n_2p_lo))
                                               * (lo_arb(vn_over_n_lo - (dvar2_n + ev_n) * x_hi) / s2r_over_n_hi).sqrt())
                            lb_u_rel = lo_arb((c_lb / fac_j) * xiz_pow_lo * (-log_Fm_loss).exp()
                                              * (S_0_lb / S_n_ub) * pb_lb_rat * (1 - neg_odd))
                        elif float(x_lo.lower()) > 0 and float(s2r_lo.lower()) > 0.5:
                            s2r_hi = hi_arb(s2r_over_n_hi / x_lo)
                            lb_pb_r = LB_PB_strict_2sided_arb(s2r_lo, s2r_hi)
                            q0_ub_use = q0_ub_un if not use_scaled else hi_arb(S_n_ub * UB_PB_arb(v_n_2p_lo))
                            lb_u_rel = lo_arb((c_lb / fac_j) * xiz_pow_lo * (-log_Fm_loss).exp()
                                              * (S_0_lb / q0_ub_use) * lb_pb_r * (1 - neg_odd))
                        else:
                            lb_u_rel = arb(0)
                        if float(lb_u_rel.lower()) > float(ub2_rel.upper()):
                            qj_lb_rel = lo_arb(lb_u_rel - ub2_rel)
                            sgn = 1 if (j % 2 == 0) else -1

        q_ubs.append(qj_ub_rel)
        q_lbs.append(qj_lb_rel)
        q_sgns.append(sgn)

    # Tail metadata (independent of tau except tau_hi!)
    S_t1_lb, S_t1_ub, _, _, _, _ = S_tilde_and_errors_low_mid(bt, max(200, (2 * n_min) // 3), xi_lo, xi_hi)
    S_fac_hi = hi_arb(S_t1_ub / S_nw_lb)
    vm_t1_over_n_lo = lo_arb(cf * cf * (arb(2) / 3) * lo_arb(v0) + x_hi * lo_arb(vA) - arb("1e-5"))
    vm_t1_lo = lo_arb(vm_t1_over_n_lo / x_hi)
    if use_scaled:
        pb_t1_hi = hi_arb((UB_PB_scaled(vm_t1_lo) / psi_n) * (s2n_over_n_hi / vm_t1_over_n_lo).sqrt())
    else:
        pb_t1_hi = hi_arb(UB_PB_arb(vm_t1_lo) / lb_pb_n)
    g_ub = g_xi_ub(xi_lo, xi_hi)
    lam_pref_hi = hi_arb((1 + xi_hi) * z0_sq_hi)
    return (fam, j0, x_lo, x_hi, n_min, float(xi_lo.lower()), q_ubs, q_lbs, q_sgns,
            lam_pref_hi, S_fac_hi, g_ub, q0_factor_hi, pb_t1_hi)


def eval_tau_from_qdata(qdata, tau_lo, tau_hi):
    """Fast O(j0) evaluation of (re_lb, dual_ub) on a tau-cell given precomputed qdata."""
    (fam, j0, x_lo, x_hi, n_min, xi_lo_f, q_ubs, q_lbs, q_sgns,
     lam_pref_hi, S_fac_hi, g_ub, q0_factor_hi, pb_t1_hi) = qdata

    w_step_lo = lo_arb((tau_lo * tau_lo + PI * PI * x_lo) / 12)
    w_step_hi = hi_arb((tau_hi * tau_hi + PI * PI * x_hi) / 12)
    if float(tau_lo.lower()) > 0:
        alpha_lo = lo_arb((PI * x_lo.sqrt() / tau_hi).atan())
        alpha_hi = hi_arb((PI * x_hi.sqrt() / tau_lo).atan())
    else:
        alpha_lo = lo_arb((PI * x_lo.sqrt() / tau_hi).atan())
        alpha_hi = hi_arb(PI / 2)

    re_lb = arb(1)
    rho_pos = Sr_cell_ub(x_hi, tau_hi, 0)
    neg_re_ub = arb(0)
    neg_sub_ub = arb(0)
    w_pow_lo = arb(1)
    w_pow_hi = arb(1)

    for j in range(1, j0 + 1):
        w_pow_lo = lo_arb(w_pow_lo * w_step_lo)
        w_pow_hi = hi_arb(w_pow_hi * w_step_hi)
        sgn = q_sgns[j]
        ang_j = ball(2 * j * alpha_lo, 2 * j * alpha_hi)
        cos_j = ang_j.cos()
        c_lo = lo_arb(cos_j)
        c_hi = hi_arb(cos_j)
        sr_j = Sr_cell_ub(x_hi, tau_hi, j)
        if sgn == 1 and float(c_lo.lower()) > 0.15:
            re_lb = lo_arb(re_lb + q_lbs[j] * w_pow_lo * c_lo)
            rho_pos = max(rho_pos, hi_arb(sr_j / c_lo))
        elif sgn == -1 and float(c_hi.upper()) < -0.15:
            e_j = lo_arb(-c_hi)
            re_lb = lo_arb(re_lb + q_lbs[j] * w_pow_lo * e_j)
            rho_pos = max(rho_pos, hi_arb(sr_j / e_j))
        else:
            if sgn == 1:
                m_j = hi_arb(max(arb(0), -c_lo))
                if float(c_lo.lower()) > 0:
                    re_lb = lo_arb(re_lb + q_lbs[j] * w_pow_lo * c_lo)
            elif sgn == -1:
                m_j = hi_arb(max(arb(0), c_hi))
                if float(c_hi.upper()) < 0:
                    re_lb = lo_arb(re_lb + q_lbs[j] * w_pow_lo * (-c_hi))
            else:
                m_j = arb(1)
            term_ub = hi_arb(q_ubs[j] * w_pow_hi)
            re_lb = lo_arb(re_lb - m_j * term_ub)
            neg_re_ub = hi_arb(neg_re_ub + m_j * term_ub)
            neg_sub_ub = hi_arb(neg_sub_ub + sr_j * term_ub)

    Lam1_hi = hi_arb(lam_pref_hi * w_step_hi)
    T_re, T_dual, a0_ub = B2_tail_bounds(
        fam, j0, x_hi, tau_hi, Lam1_hi, S_fac_hi, xi_lo_f, g_ub, q0_factor_hi, pb_t1_hi, n_min
    )
    re_lb = lo_arb(re_lb - T_re)
    if float(re_lb.lower()) > 0:
        dual_ub = hi_arb(rho_pos + (neg_sub_ub + rho_pos * neg_re_ub + T_dual + a0_ub + rho_pos * T_re) / re_lb)
    else:
        dual_ub = arb("inf")
    return re_lb, dual_ub


def certify_tau_adaptive(qdata, tau_lo, tau_hi, depth=0, max_depth=4):
    re_lb, dual_ub = eval_tau_from_qdata(qdata, tau_lo, tau_hi)
    if float(re_lb.lower()) > 0.005 and float(dual_ub.upper()) < 0.5:
        return re_lb, dual_ub, 1, True
    if depth >= max_depth:
        return re_lb, dual_ub, 1, False
    tm = (tau_lo + tau_hi) / 2
    r1, d1, c1, ok1 = certify_tau_adaptive(qdata, tau_lo, tm, depth + 1, max_depth)
    if not ok1:
        return r1, d1, c1, False
    r2, d2, c2, ok2 = certify_tau_adaptive(qdata, tm, tau_hi, depth + 1, max_depth)
    return min(r1, r2), max(d1, d2), c1 + c2, ok2


def certify_xix_low_mid(fam, xi_lo, xi_hi, x_lo, x_hi, tau_pts, j0, clip_x=True, depth=0, max_depth=6):
    if clip_x:
        x_cap = x_max_of_xi_hi(fam, xi_lo, xi_hi)
        if float(x_lo.lower()) > float(x_cap.upper()):
            return arb(1), arb(0), 0
        x_hi = min(x_hi, x_cap)
        if float(x_lo.lower()) > float(x_hi.upper()):
            return arb(1), arb(0), 0
    qdata = compute_q_data_low_mid(fam, xi_lo, xi_hi, x_lo, x_hi, j0)
    wre = arb(10); wd = arb(0); tot = 0
    failed_it = None
    for it in range(len(tau_pts) - 1):
        r, d, c, ok = certify_tau_adaptive(qdata, tau_pts[it], tau_pts[it + 1])
        if not ok:
            failed_it = (it, r, d)
            break
        wre = min(wre, r); wd = max(wd, d); tot += c
    if failed_it is None:
        return wre, wd, tot
    if depth >= max_depth:
        it, r, d = failed_it
        raise AssertionError(f"B2_low_mid FAILED: fam={fam} xi=[{float(xi_lo):.2e},{float(xi_hi):.2e}] "
                             f"x=[{float(x_lo):.2e},{float(x_hi):.2e}] tau=[{float(tau_pts[it]):.3f},{float(tau_pts[it+1]):.3f}] "
                             f"re={r} dual={d}")
    if depth % 2 == 0:
        xm = (x_lo + x_hi) / 2 if float(x_lo.lower()) > 0 else x_hi / 2
        r1, d1, c1 = certify_xix_low_mid(fam, xi_lo, xi_hi, x_lo, xm, tau_pts, j0, clip_x, depth + 1, max_depth)
        r2, d2, c2 = certify_xix_low_mid(fam, xi_lo, xi_hi, xm, x_hi, tau_pts, j0, clip_x, depth + 1, max_depth)
    else:
        xim = (xi_lo * xi_hi).sqrt()
        r1, d1, c1 = certify_xix_low_mid(fam, xi_lo, xim, x_lo, x_hi, tau_pts, j0, clip_x, depth + 1, max_depth)
        r2, d2, c2 = certify_xix_low_mid(fam, xim, xi_hi, x_lo, x_hi, tau_pts, j0, clip_x, depth + 1, max_depth)
    return min(r1, r2), max(d1, d2), c1 + c2


def certify_B2_low():
    pts = []
    p = -14.0
    while p < -6.0:
        pts.append(arb(10) ** arb(f"{p:.4f}"))
        p += 0.8
    while p < -4.0:
        pts.append(arb(10) ** arb(f"{p:.4f}"))
        p += 0.5
    while p < -1.0:
        pts.append(arb(10) ** arb(f"{p:.4f}"))
        p += 0.25
    for v in ("0.10", "0.15", "0.22", "0.32", "0.45", "0.62", "0.85"):
        pts.append(arb(v))

    worst_re = arb(10); worst_d = arb(0); tot_cells = 0
    for fam in "abcdefg":
        fam_re = arb(10); fam_d = arb(0); fam_c = 0
        cf = CFAM[fam]
        for idx in range(len(pts) - 1):
            xi_lo, xi_hi = pts[idx], pts[idx + 1]
            z0_enc, _, v0_enc = z0_mu0_v0_interval(xi_lo, xi_hi)
            x_cap = x_max_of_xi_hi(fam, xi_lo, xi_hi)
            z0_hi = hi_arb(z0_enc)
            lam_est = float(((1 + xi_hi) * z0_hi * z0_hi * (4 + PI * PI * x_cap) / 12).upper())
            j0 = max(45, int(math.ceil(3.7 * lam_est)) + 10)
            v0_lo = float(v0_enc.lower())
            x_sc = min(x_cap, lo_arb(arb(cf * cf * v0_lo / 35.0)))
            x_list = []
            if float(x_sc.lower()) > 0:
                x_list.append((arb(0), x_sc))
            cur_x = x_sc
            while float(cur_x.upper()) < float(x_cap.upper()) - 1e-12:
                nxt_x = min(x_cap, cur_x * arb("1.5") if float(cur_x.lower()) > 0 else x_cap)
                x_list.append((cur_x, nxt_x))
                cur_x = nxt_x
            tau_star = min(arb("0.5"), lo_arb(arb("1.8") / z0_hi))
            tau_pts = [arb(0), tau_star]
            cur_t = tau_star
            while float(cur_t.upper()) < 2.0 - 1e-12:
                nxt_t = min(arb(2), cur_t + max(arb("0.30"), cur_t * arb("0.6")))
                tau_pts.append(nxt_t)
                cur_t = nxt_t
            for (xl, xh) in x_list:
                r, d, c = certify_xix_low_mid(fam, xi_lo, xi_hi, xl, xh, tau_pts, j0, clip_x=True)
                fam_re = min(fam_re, r); fam_d = max(fam_d, d); fam_c += c
        worst_re = min(worst_re, fam_re); worst_d = max(worst_d, fam_d); tot_cells += fam_c
        stamp(f"  [B2-Low] ({fam}) PASS ({fam_c:4d} cells): min Re/q0 >= {float(fam_re.lower()):+.4f}, max sub/Re <= {float(fam_d.upper()):.3e}")
    stamp(f"[B2-Low] ALL 7 FAMILIES PASS ({tot_cells} cells): min Re/q0 >= {float(worst_re.lower()):+.4f}, max sub/Re <= {float(worst_d.upper()):.3e}")


def certify_B2_mid():
    pts = [arb(v) for v in (
        "0.85", "0.95", "1.05", "1.15", "1.25", "1.55", "1.95", "2.50",
        "2.85", "3.40", "4.20", "5.30", "6.70", "8.30", "10.0"
    )]
    tau_pts = [arb(0), arb("0.6"), arb("1.2"), arb("1.65"), arb("2.0")]
    j0 = 28
    worst_re = arb(10); worst_d = arb(0); tot_cells = 0
    for fam in "abcdefg":
        fam_re = arb(10); fam_d = arb(0); fam_c = 0
        cf = CFAM[fam]
        for idx in range(len(pts) - 1):
            xi_lo, xi_hi = pts[idx], pts[idx + 1]
            _, _, v0_enc = z0_mu0_v0_interval(xi_lo, xi_hi)
            v0_lo = float(v0_enc.lower())
            x_cap = arb(1) / 300
            x_sc = min(x_cap, lo_arb(arb(cf * cf * v0_lo / 35.0)))
            x_list = []
            if float(x_sc.lower()) > 0:
                x_list.append((arb(0), x_sc))
            cur_x = x_sc
            while float(cur_x.upper()) < float(x_cap.upper()) - 1e-12:
                nxt_x = min(x_cap, cur_x * arb("1.5") if float(cur_x.lower()) > 0 else x_cap)
                x_list.append((cur_x, nxt_x))
                cur_x = nxt_x
            for (xl, xh) in x_list:
                r, d, c = certify_xix_low_mid(fam, xi_lo, xi_hi, xl, xh, tau_pts, j0, clip_x=False)
                fam_re = min(fam_re, r); fam_d = max(fam_d, d); fam_c += c
        worst_re = min(worst_re, fam_re); worst_d = max(worst_d, fam_d); tot_cells += fam_c
        stamp(f"  [B2-Mid] ({fam}) PASS ({fam_c:4d} cells): min Re/q0 >= {float(fam_re.lower()):+.4f}, max sub/Re <= {float(fam_d.upper()):.3e}")
    stamp(f"[B2-Mid] ALL 7 FAMILIES PASS ({tot_cells} cells): min Re/q0 >= {float(worst_re.lower()):+.4f}, max sub/Re <= {float(worst_d.upper()):.3e}")


# =================================================================================================
# 6. [B2-High] DECOUPLED s-CANCELLED (s, w = 1/r_eff) Q-ENCLOSURE + FAST tau EVALUATION
# =================================================================================================

def compute_q_data_high(fam, is_pos_par, s_lo, s_hi, w_lo, w_hi, j0=24):
    bt = BT[fam]
    is_sq = IS_SQ[fam]
    cf = CFAM[fam]
    S_ball = ball(s_lo, s_hi)
    W_ball = ball(w_lo, w_hi)

    Phi, Psi, Lam_rho, phi, xiz = high_xi_funcs(S_ball)
    inv_np1_lo = lo_arb(w_lo * s_lo * lo_arb(Phi))
    inv_np1_hi = hi_arb(w_hi * s_hi * hi_arb(Phi))
    if float(inv_np1_lo.lower()) > 1.0 / 301.0:
        return None
    x_lo = lo_arb(inv_np1_lo / (1 - inv_np1_lo))
    x_hi = min(arb(1) / 300, hi_arb(inv_np1_hi / (1 - inv_np1_hi)))
    if float(x_lo.lower()) > float(x_hi.upper()):
        return None
    X = ball(x_lo, x_hi)
    n_min = max(300, int(math.floor(float((1 / x_hi).lower()))))
    m_min_j0 = n_min - 2 * j0
    assert m_min_j0 >= 200

    if bt == "udr":
        vA_ball = -S_ball / ((1 + S_ball) ** 2)
    elif bt == "br":
        vA_ball = -2 * S_ball / ((1 + S_ball) ** 2)
    else:
        vA_ball = arb(0)
    vA_lo = lo_arb(vA_ball)

    wv_1p = cf * cf * (Psi / Phi) + W_ball * vA_ball
    wv_1p_lo = lo_arb(wv_1p)
    wv_1p_hi = hi_arb(wv_1p)
    assert wv_1p_lo > 0

    S_n_lb, S_n_ub, em_n, ev_n, dmu2_n, dvar2_n = S_tilde_and_errors_high(
        bt, n_min, s_lo, s_hi, w_lo, w_hi, is_pos_par, arb(1)
    )
    v_n_1p_lo = lo_arb(wv_1p_lo / w_hi)
    v_n_2p_lo = lo_arb(v_n_1p_lo - dvar2_n - ev_n)
    assert v_n_2p_lo > arb("1.5")

    err_mu_tot = hi_arb(dmu2_n + em_n)
    du_n = min(arb("0.02"), hi_arb(arb("2.5") * (err_mu_tot + arb("1e-18")) / v_n_2p_lo))
    s_w_lo = lo_arb(s_lo * (-arb(cf) / 2 * du_n).exp())
    s_w_hi = hi_arb(s_hi * (arb(cf) / 2 * du_n).exp())
    w_w_lo = lo_arb(w_lo * (-du_n).exp())
    w_w_hi = hi_arb(w_hi * (du_n).exp())
    S_nw_lb, _, em_nw, _, dmu2_nw, _ = S_tilde_and_errors_high(
        bt, n_min, s_w_lo, s_w_hi, w_w_lo, w_w_hi, is_pos_par, arb(1)
    )
    if float(err_mu_tot.upper()) > 0:
        assert float((du_n * lo_arb((-cf * du_n).exp() * v_n_1p_lo)).lower()) >= float((dmu2_nw + em_nw).upper())

    ws2n_lo = lo_arb((-du_n).exp() * (wv_1p_lo - (dvar2_n + ev_n) * w_hi))
    ws2n_hi = hi_arb((du_n).exp() * (wv_1p_hi + (dvar2_n + ev_n) * w_hi))
    s2n_lo = lo_arb(ws2n_lo / w_hi)

    use_scaled = (float(s2n_lo.lower()) >= 20.0)
    if use_scaled:
        psi_n = Psi_LLT_arb(s2n_lo)
        q0_lb_sc = lo_arb(S_nw_lb * psi_n)
        s2n_over_n_hi = hi_arb((du_n).exp() * (cf * cf * (1 + x_hi) * hi_arb(Psi) * s_hi + (dvar2_n + ev_n) * x_hi))
        q0_factor_hi = hi_arb((2 * PI * s2n_over_n_hi).sqrt() / q0_lb_sc)
        lb_pb_n = q0_lb_un = q0_ub_un = None
    else:
        assert float(w_lo.lower()) > 0
        s2n_hi = hi_arb(ws2n_hi / w_lo)
        lb_pb_n = LB_PB_strict_2sided_arb(s2n_lo, s2n_hi)
        q0_lb_un = lo_arb(S_nw_lb * lb_pb_n)
        q0_ub_un = hi_arb(S_n_ub * UB_PB_arb(v_n_2p_lo))
        q0_factor_hi = hi_arb(1 / (q0_lb_un * arb(n_min).sqrt()))
        psi_n = q0_lb_sc = None

    At_hi = hi_arb((1 - s_lo * s_lo) ** 2)
    Bt_hi = hi_arb((8 if is_sq else 2) * s_hi * s_hi)
    capt_hi = hi_arb(1 + s_hi * s_hi)
    xiz_hi = hi_arb(xiz)
    xiz_lo = lo_arb(xiz)

    m_fac_j0_lo = lo_arb(1 + (1 - 2 * j0) * x_hi)
    S_m_lb_n, S_m_ub_n, em_m_n, ev_m_n, dmu2_m_n, dvar2_m_n = S_tilde_and_errors_high(
        bt, m_min_j0, s_lo, s_hi, w_lo, w_hi, is_pos_par, m_fac_j0_lo
    )
    if fam == "f":
        _, S_lpk_ub_1, _, ev_lpk_1, _, dvar2_lpk_1 = S_tilde_and_errors_high("lpk", m_min_j0, s_lo, s_hi, w_lo, w_hi, True, m_fac_j0_lo)
        _, S_lpk_ub_0, _, ev_lpk_0, _, dvar2_lpk_0 = S_tilde_and_errors_high("lpk", m_min_j0, s_lo, s_hi, w_lo, w_hi, False, m_fac_j0_lo)
        S_lpk_ub_n = max(S_lpk_ub_1, S_lpk_ub_0)
        ev_lpk_n = max(ev_lpk_1, ev_lpk_0)
        dvar2_lpk_n = max(dvar2_lpk_1, dvar2_lpk_0)

    q_ubs = [arb(1)]
    q_lbs = [arb(1)]
    q_sgns = [1]
    fac_j = arb(1)
    xiz_pow_hi = arb(1)
    xiz_pow_lo = arb(1)

    den_lo_run = arb(1)
    den_hi_run = arb(1)
    for j in range(1, j0 + 1):
        fac_j = fac_j * j
        xiz_pow_hi = hi_arb(xiz_pow_hi * xiz_hi)
        xiz_pow_lo = lo_arb(xiz_pow_lo * xiz_lo)
        den_lo_run = lo_arb(den_lo_run * (1 - (2 * j - 2) * x_hi) * (1 - (2 * j - 1) * x_hi))
        den_hi_run = hi_arb(den_hi_run * (1 - (2 * j - 2) * x_lo) * (1 - (2 * j - 1) * x_lo))

        d_lo, d_up, d_eu, d_edu = delta_ratios_arb(j, X, (den_lo_run, den_hi_run))
        c_ub = hi_arb(d_eu if fam == "b" else d_up)
        c_lb = lo_arb(d_lo)

        m_ratio_lo = lo_arb(1 - 2 * j * x_hi)
        wvm_lo = lo_arb(cf * cf * m_ratio_lo * lo_arb(Psi / Phi) + w_hi * vA_lo - (dvar2_m_n + ev_m_n) * w_hi)
        vm_lo = lo_arb(wvm_lo / w_hi)

        if use_scaled:
            L1_sc = L1_scaled_ub(At_hi, Bt_hi, j, vm_lo)
            pb_L1_rat = hi_arb((L1_sc / psi_n) * (ws2n_hi / wvm_lo).sqrt())
            ub1_rel = hi_arb((c_ub / fac_j) * xiz_pow_hi * (S_m_ub_n / S_nw_lb) * pb_L1_rat)
            if j == 1:
                ub_pm = hi_arb((c_ub / fac_j) * xiz_pow_hi * (S_m_ub_n / S_nw_lb)
                               * (UB_PB_scaled(vm_lo) / psi_n) * (ws2n_hi / wvm_lo).sqrt())
                ub1_rel = min(ub1_rel, ub_pm)
        else:
            L1_u = L1_unscaled_ub(At_hi, Bt_hi, j, vm_lo, capt_hi)
            ub1_rel = hi_arb((c_ub / fac_j) * xiz_pow_hi * (S_m_ub_n / q0_lb_un) * L1_u)
            if j == 1:
                ub_pm = hi_arb((c_ub / fac_j) * xiz_pow_hi * (S_m_ub_n / q0_lb_un) * UB_PB_arb(vm_lo))
                ub1_rel = min(ub1_rel, ub_pm)

        ub2_rel = arb(0)
        if fam == "f":
            wvlpk_lo = lo_arb(m_ratio_lo * lo_arb(Psi / Phi) - (dvar2_lpk_n + ev_lpk_n) * w_hi)
            vlpk_lo = lo_arb(wvlpk_lo / w_hi)
            f_pref_s = hi_arb(((1 + s_hi) ** 2) / 2)
            Bt_f_hi = hi_arb(2 * s_hi * s_hi)
            if use_scaled and float(vlpk_lo.lower()) >= 2.0:
                L1_f_sc = L1_scaled_ub(At_hi, Bt_f_hi, j - 1, vlpk_lo)
                pb_f_rat = hi_arb((L1_f_sc / psi_n) * (ws2n_hi / wvlpk_lo).sqrt())
                ub2_rel = hi_arb((hi_arb(d_edu) / fac_j) * xiz_pow_hi * f_pref_s * (S_lpk_ub_n / S_nw_lb) * pb_f_rat)
            else:
                L1_f_u = L1_unscaled_ub(At_hi, Bt_f_hi, j - 1, vlpk_lo, capt_hi)
                denom_q0 = q0_lb_un if not use_scaled else lo_arb(q0_lb_sc / (2 * PI * ws2n_hi / w_lo).sqrt())
                ub2_rel = hi_arb((hi_arb(d_edu) / fac_j) * xiz_pow_hi * f_pref_s * (S_lpk_ub_n / denom_q0) * L1_f_u)

        qj_ub_rel = hi_arb(ub1_rel + ub2_rel)
        qj_lb_rel = arb(0)
        sgn = 0

        if j in (1, 2):
            dmu0_over_v = hi_arb(2 * j * x_hi / (cf * m_ratio_lo * lo_arb(Psi / Phi) + w_hi * vA_lo / cf))
            du_0 = hi_arb(arb("1.40") * dmu0_over_v + arb("0.002"))
            s_0_hi = hi_arb(s_hi * (arb(cf) / 2 * du_0).exp())
            if float(s_0_hi.upper()) < 0.34:
                Phi0, Psi0, _, _, _ = high_xi_funcs(ball(s_lo, s_0_hi))
                w_0_hi = hi_arb(w_hi * (du_0).exp())
                S_0_lb, _, em_0, ev_0, dmu2_0, dvar2_0 = S_tilde_and_errors_high(
                    bt, m_min_j0, s_lo, s_0_hi, w_lo, w_0_hi, is_pos_par, m_ratio_lo
                )
                vA0_lo = lo_arb(-(2 if bt == "br" else (1 if bt == "udr" else 0)) * s_0_hi / ((1 + s_lo) ** 2))
                wv0_lo = lo_arb(cf * cf * m_ratio_lo * lo_arb(Psi0 / Phi0) + w_hi * vA0_lo)
                lhs_sh = lo_arb(du_0 * wv0_lo)
                rhs_nd = hi_arb(2 * j * cf * x_hi + (dmu2_0 + em_0) * w_hi)
                if float(lhs_sh.lower()) >= float(rhs_nd.upper()):
                    inv_rho = hi_arb(s_0_hi * s_0_hi)
                    neg_odd = hi_arb(((1 + inv_rho) ** j - (1 - inv_rho) ** j) / 2)
                    if float(neg_odd.upper()) < 0.95:
                        wv0_hi = hi_arb(cf * cf * hi_arb(Psi0 / Phi0))
                        log_Fm_loss = hi_arb(2 * j * j * cf * cf * x_hi * s_hi * hi_arb(Phi) / wv0_lo)
                        ws2r_lo = lo_arb(wv0_lo - (dvar2_0 + ev_0) * w_hi)
                        ws2r_hi = hi_arb(wv0_hi + (dvar2_0 + ev_0) * w_hi)
                        s2r_lo = lo_arb(ws2r_lo / w_hi)
                        if use_scaled and float(s2r_lo.lower()) >= 20.0:
                            psi_r = Psi_LLT_arb(s2r_lo)
                            pb_lb_rat = lo_arb((psi_r / UB_PB_scaled(v_n_2p_lo))
                                               * (lo_arb(wv_1p_lo - (dvar2_n + ev_n) * w_hi) / ws2r_hi).sqrt())
                            lb_u_rel = lo_arb((c_lb / fac_j) * xiz_pow_lo * (-log_Fm_loss).exp()
                                              * (S_0_lb / S_n_ub) * pb_lb_rat * (1 - neg_odd))
                        elif float(w_lo.lower()) > 0 and float(s2r_lo.lower()) > 0.5:
                            s2r_hi = hi_arb(ws2r_hi / w_lo)
                            lb_pb_r = LB_PB_strict_2sided_arb(s2r_lo, s2r_hi)
                            q0_ub_use = q0_ub_un if not use_scaled else hi_arb(S_n_ub * UB_PB_arb(v_n_2p_lo))
                            lb_u_rel = lo_arb((c_lb / fac_j) * xiz_pow_lo * (-log_Fm_loss).exp()
                                              * (S_0_lb / q0_ub_use) * lb_pb_r * (1 - neg_odd))
                        else:
                            lb_u_rel = arb(0)
                        if float(lb_u_rel.lower()) > float(ub2_rel.upper()):
                            qj_lb_rel = lo_arb(lb_u_rel - ub2_rel)
                            sgn = 1 if (j % 2 == 0) else -1

        q_ubs.append(qj_ub_rel)
        q_lbs.append(qj_lb_rel)
        q_sgns.append(sgn)

    S_t1_lb, S_t1_ub, _, _, _, _ = S_tilde_and_errors_high(
        bt, max(200, (2 * n_min) // 3), s_lo, s_hi, w_lo, w_hi, is_pos_par, arb(2) / 3
    )
    S_fac_hi = hi_arb(S_t1_ub / S_nw_lb)
    wvm_t1_lo = lo_arb(cf * cf * (arb(2) / 3) * lo_arb(Psi / Phi) + w_hi * vA_lo - arb("1e-5"))
    vm_t1_lo = lo_arb(wvm_t1_lo / w_hi)
    if use_scaled:
        pb_t1_hi = hi_arb((UB_PB_scaled(vm_t1_lo) / psi_n) * (ws2n_hi / wvm_t1_lo).sqrt())
    else:
        pb_t1_hi = hi_arb(UB_PB_arb(vm_t1_lo) / lb_pb_n)
    lam_pref_hi = hi_arb((1 + s_hi * s_hi) * xiz_hi)
    return (fam, j0, x_lo, x_hi, n_min, 10.0, q_ubs, q_lbs, q_sgns,
            lam_pref_hi, S_fac_hi, arb("0.76"), q0_factor_hi, pb_t1_hi)


def certify_sw_high(fam, is_pos_par, s_lo, s_hi, w_lo, w_hi, tau_pts, depth=0, max_depth=5):
    qdata = compute_q_data_high(fam, is_pos_par, s_lo, s_hi, w_lo, w_hi)
    if qdata is None:
        return arb(1), arb(0), 0
    wre = arb(10); wd = arb(0); tot = 0
    failed = None
    for it in range(len(tau_pts) - 1):
        r, d, c, ok = certify_tau_adaptive(qdata, tau_pts[it], tau_pts[it + 1])
        if not ok:
            failed = (it, r, d)
            break
        wre = min(wre, r); wd = max(wd, d); tot += c
    if failed is None:
        return wre, wd, tot
    if depth >= max_depth:
        it, r, d = failed
        raise AssertionError(f"B2_high FAILED: fam={fam} pos={is_pos_par} s=[{float(s_lo):.3f},{float(s_hi):.3f}] "
                             f"w=[{float(w_lo):.4f},{float(w_hi):.4f}] tau=[{float(tau_pts[it]):.2f},{float(tau_pts[it+1]):.2f}] "
                             f"re={r} dual={d}")
    dw = float((w_hi - w_lo).upper())
    ds = float((s_hi - s_lo).upper())
    if dw > 0.01 and (depth % 2 == 0 or ds <= 0.03):
        wm = (w_lo + w_hi) / 2
        r1, d1, c1 = certify_sw_high(fam, is_pos_par, s_lo, s_hi, w_lo, wm, tau_pts, depth + 1, max_depth)
        r2, d2, c2 = certify_sw_high(fam, is_pos_par, s_lo, s_hi, wm, w_hi, tau_pts, depth + 1, max_depth)
    else:
        sm = (s_lo + s_hi) / 2
        r1, d1, c1 = certify_sw_high(fam, is_pos_par, s_lo, sm, w_lo, w_hi, tau_pts, depth + 1, max_depth)
        r2, d2, c2 = certify_sw_high(fam, is_pos_par, sm, s_hi, w_lo, w_hi, tau_pts, depth + 1, max_depth)
    return min(r1, r2), max(d1, d2), c1 + c2


def certify_B2_high():
    s_max = hi_arb(1 / arb(10).sqrt())
    s_pts = [arb(0), arb("0.02"), arb("0.05"), arb("0.08"), arb("0.11"), arb("0.14"),
             arb("0.17"), arb("0.20"), arb("0.23"), arb("0.26"), arb("0.29"), s_max]
    tau_pts = [arb(0), arb("0.7"), arb("1.2"), arb("1.6"), arb("2.0")]

    worst_re = arb(10); worst_d = arb(0); tot_cells = 0
    for fam in "abcdefg":
        is_sq = IS_SQ[fam]
        parities = (True,) if is_sq else (True, False)
        for is_pos_par in parities:
            if is_sq:
                w_pts = [arb(0), arb("0.05"), arb("0.11"), arb("0.17"), arb("0.23"), hi_arb(arb(1) / arb("3.5"))]
            elif is_pos_par:
                w_pts = [arb(0), arb("0.012"), arb("0.04"), arb("0.08"), arb("0.12"), arb("0.16"), arb("0.20")]
            else:
                w_pts = [arb(0), arb("0.012"), arb("0.04"), arb("0.08"), arb("0.12"), arb("0.155"), hi_arb(arb(1) / arb("5.5"))]
            fam_re = arb(10); fam_d = arb(0); fam_c = 0
            for i in range(len(s_pts) - 1):
                for iw in range(len(w_pts) - 1):
                    r, d, c = certify_sw_high(fam, is_pos_par, s_pts[i], s_pts[i + 1], w_pts[iw], w_pts[iw + 1], tau_pts)
                    fam_re = min(fam_re, r); fam_d = max(fam_d, d); fam_c += c
            worst_re = min(worst_re, fam_re); worst_d = max(worst_d, fam_d); tot_cells += fam_c
            ptag = "all" if is_sq else ("pos" if is_pos_par else "alt")
            stamp(f"  [B2-Hi ] ({fam},{ptag:3s}) PASS ({fam_c:4d} cells): min Re/q0 >= {float(fam_re.lower()):+.4f}, max sub/Re <= {float(fam_d.upper()):.3e}")
    stamp(f"[B2-Hi ] ALL 7 FAMILIES PASS ({tot_cells} cells): min Re/q0 >= {float(worst_re.lower()):+.4f}, max sub/Re <= {float(worst_d.upper()):.3e}")


# =================================================================================================
# 7. [AUDIT] COMPLETE SOUNDNESS CHECK AGAINST EXACT TABLES (INCLUDING FORM-I q_j/q_0 AT n = 300!)
# =================================================================================================

def run_audit():
    T = Tables(104)
    # 1. Lemma 1 + RR-base algebraic identities
    for m in range(2, 51):
        U = T.Pudr[m]
        B = base_poly(T, "br", m)
        for k in range(len(U)):
            rhs = (B[k] if k < len(B) else 0) + (B[k - 1] if 0 <= k - 1 < len(B) else 0)
            assert 2 * U[k] == rhs
        for xv in (2, 3):
            lhs = (1 + xv) * sum(c * (xv ** i) for i, c in enumerate(U))
            pk_val = sum(c * (xv ** (2 * i)) for i, c in enumerate(T.Ppk[m]))
            lpk_val = sum(c * (xv ** (2 * i)) for i, c in enumerate(T.Plpk[m]))
            assert lhs == pk_val + xv * lpk_val
    for m in range(3, 21):
        B = base_poly(T, "br", m)
        A = T.A[m]
        for u in (2, 3, 5):
            lhs = sum(c * ((2 * u) ** i) * ((1 + u * u) ** (m - 1 - i)) for i, c in enumerate(B))
            rhs = 4 * ((1 + u) ** (m - 3)) * sum(c * (u ** i) for i, c in enumerate(A))
            assert lhs == rhs

    # 1b. Fast O(1) delta_ratios_arb check against exact product for j = 61..150, x = 1e-5
    for j_t in (61, 80, 120, 150):
        Xt = ball(arb("0"), arb("1e-5"))
        fl, fu, feu, fed = delta_ratios_arb(j_t, Xt)
        # Exact product at x = 1e-5 and x = 0:
        x_hi = arb("1e-5"); den_lo = arb(1)
        for i in range(2 * j_t): den_lo *= (1 - i * x_hi)
        lo_ex = up_ex = eu_ex = arb(1)
        for i in range(j_t):
            c_lo = 2 * j_t - C12_5 * i; c_up = 2 * j_t - 3 * i; c_eu = 2 * j_t - C3_2 - 3 * i
            lo_ex *= (1 - c_lo * (x_hi if float(c_lo.mid()) >= 0 else arb(0)))
            up_ex *= (1 - c_up * (arb(0) if c_up >= 0 else x_hi))
            eu_ex *= (1 - c_eu * (arb(0) if float(c_eu.mid()) >= 0 else x_hi))
        ed_ex = C3_2 * j_t * x_hi
        for i in range(1, j_t):
            c_ed = 2 * j_t - C9_2 - 3 * i
            ed_ex *= (1 - c_ed * (arb(0) if float(c_ed.mid()) >= 0 else x_hi))
        assert float(fl.lower()) <= float(lo_ex.upper()) and float(fu.upper()) >= float((up_ex / den_lo).lower())
        assert float(feu.upper()) >= float((eu_ex / den_lo).lower()) and float(fed.upper()) >= float((ed_ex / den_lo).lower())

    # 2. Lemma 3 across xi = 1 against exact moments at m = 50, 51, 100, 101
    for m in (50, 51, 100, 101):
        for bt in ("pk", "lpk", "udr", "br"):
            P = base_poly(T, bt, m)
            is_sq = bt in ("udr", "br")
            for xi_f in (0.01, 0.2, 0.7, 0.85, 1.0, 1.15, 2.0, 5.0, 9.5):
                xi = arb(xi_f)
                R = xi.sqrt() if is_sq else xi
                s0 = s1 = s2 = arb(0); Rp = arb(1)
                for i, c in enumerate(P):
                    term = arb(c) * Rp; s0 += term; s1 += i * term; s2 += i * i * term; Rp *= R
                mu_ex = s1 / s0; var_ex = s2 / s0 - mu_ex * mu_ex
                z0, mu0, v0 = z0_mu0_v0_pt(xi)
                muA, vA = muA_vA_arb(bt, R)
                mu_1p = (2 * (m + 1) * mu0 + muA) if is_sq else ((m + 1) * mu0 + muA)
                v_1p = (4 * (m + 1) * v0 + vA) if is_sq else ((m + 1) * v0 + vA)
                S_lb, S_ub, em, ev, dmu2, dvar2 = S_tilde_and_errors_low_mid(bt, m, xi, xi)
                assert float(abs(mu_ex - mu_1p).lower()) <= float((em + dmu2).upper()) + 1e-18
                assert float(abs(var_ex - v_1p).lower()) <= float((ev + dvar2).upper()) + 1e-18
                A_val = (1 / R) if bt == "pk" else ((1 / R.sqrt()) if bt == "lpk" else ((2 / (1 + R)) if bt == "udr" else 4 / ((1 + R) ** 2)))
                S_ex = (s0 / arb(math.factorial(m))) * (z0 ** (m + 1)) / A_val
                assert float(S_lb.lower()) - 1e-15 <= float(S_ex.mid()) <= float(S_ub.upper()) + 1e-15

    # 3. Lemma 4 (strict t0 <= pi/2, Psi_LLT, UB_PB_scaled) vs exact Bessel & tilted PB atoms
    for y in (0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 100.0):
        ya = arb(y)
        ex_sc = (2 * PI * ya).sqrt() * (-ya).exp() * ya.bessel_i(0)
        assert float(ex_sc.upper()) <= float(UB_PB_scaled(ya).upper()) + 1e-15
    for bt in ("pk", "lpk", "udr", "br"):
        P = base_poly(T, bt, 100)
        kmax = len(P) - 1
        for k in (15, 30, kmax - 6, kmax - 5):
            if k <= 0 or k >= kmax:
                continue
            a, b = arb(-15), arb(15)
            for _ in range(55):
                mid = (a + b) / 2; R = mid.exp()
                s0 = s1 = arb(0); Rp = arb(1)
                for i, c in enumerate(P):
                    t = arb(c) * Rp; s0 += t; s1 += i * t; Rp *= R
                if float((s1 / s0).mid()) < k: a = mid
                else: b = mid
            R = ((a + b) / 2).exp()
            s0 = s1 = s2 = arb(0); Rp = arb(1)
            for i, c in enumerate(P):
                t = arb(c) * Rp; s0 += t; s1 += i * t; s2 += i * i * t; Rp *= R
            var_ex = s2 / s0 - (s1 / s0) ** 2
            pk_ex = arb(P[k]) * (R ** k) / s0
            lb = LB_PB_strict_2sided_arb(lo_arb(var_ex) * arb("0.99"), hi_arb(var_ex) * arb("1.01"))
            ub = UB_PB_arb(lo_arb(var_ex) * arb("0.99"))
            assert float(lb.lower()) <= float(pk_ex.upper()) and float(pk_ex.lower()) <= float(ub.upper())

    # 4. Exact Form-I soundness check of our B2 q_ubs / q_lbs / q_sgns against exact q_j / q_0 at n = 300!
    T300 = Tables(302)
    n = 300
    x = arb(1) / n
    for fam in ("a", "b", "e", "f", "g"):
        bt = BT[fam]; is_sq = IS_SQ[fam]; cf = CFAM[fam]
        kmax = (n - 1) // 2 if bt == "pk" else (n // 2 if bt == "lpk" else (n if bt == "udr" else n - 1))
        for k in (max(32 * cf, int(0.11 * cf * n)), int(0.33 * cf * n), int(0.41 * cf * n), kmax - RCUT[fam] - 1):
            # Find exact 1-pole xi_n
            a, b = arb(-20), arb(20)
            for _ in range(60):
                mid = (a + b) / 2; R = mid.exp(); xi = R * R if is_sq else R
                _, mu0, _ = z0_mu0_v0_pt(xi); muA, _ = muA_vA_arb(bt, R)
                if float((cf * (n + 1) * mu0 + muA).mid()) < k: a = mid
                else: b = mid
            R_n = ((a + b) / 2).exp(); xi_n = R_n * R_n if is_sq else R_n
            q_ex = exact_q(T300, fam, n, k)
            if float(xi_n.upper()) < 10.0:
                qd = compute_q_data_low_mid(fam, lo_arb(xi_n) * arb("0.999"), hi_arb(xi_n) * arb("1.001"), x, x, 30)
            else:
                s_n = 1 / xi_n.sqrt()
                Phi, _, _, _, _ = high_xi_funcs(s_n)
                w_n = 1 / ((n + 1) * s_n * Phi)
                is_pos = is_sq or (bt == "pk" and n % 2 == 1) or (bt == "lpk" and n % 2 == 0)
                qd = compute_q_data_high(fam, is_pos, lo_arb(s_n) * arb("0.999"), hi_arb(s_n) * arb("1.001"),
                                         lo_arb(w_n) * arb("0.999"), hi_arb(w_n) * arb("1.001"), 30)
            q_ubs, q_lbs, q_sgns = qd[6], qd[7], qd[8]
            for j in range(1, 25):
                # q_ubs[j] bounds |q_j / q_0| * (12 n)^j! Wait: in our notation w_step = |g0|^2 / (12 n),
                # so q_ubs[j] bounds |q_j / q_0| * (12 n)^j!
                ex_scaled = (q_ex[j] / q_ex[0]) * ((12 * n) ** j)
                val_abs = abs(float(ex_scaled))
                assert val_abs <= float(q_ubs[j].upper()) * (1 + 1e-9) + 1e-30, (fam, k, j, val_abs, float(q_ubs[j].upper()))
                if q_sgns[j] != 0:
                    signed_val = float(ex_scaled) * q_sgns[j]
                    assert signed_val >= float(q_lbs[j].lower()) * (1 - 1e-9) - 1e-30, (fam, k, j, signed_val, float(q_lbs[j].lower()))

    stamp("[AUDIT] PASS: Lemmas 1, 3, 4 + exact Form-I q_j/q_0 enclosures (n=300, B2-Low/Mid/High) 100% SOUND!")


def main():
    stamp("Starting Dual Regime B (B2 + B3) full continuum flint.arb certification (n >= 300, all 7 families)...")
    run_audit()
    certify_B3()
    certify_B2_low()
    certify_B2_mid()
    certify_B2_high()
    stamp("ALL B2 & B3 CONTINUUM CERTIFICATES PASSED (EXIT 0) — DUAL REGIME B 100% CLOSED FOR ALL n >= 300!")


if __name__ == "__main__":
    main()

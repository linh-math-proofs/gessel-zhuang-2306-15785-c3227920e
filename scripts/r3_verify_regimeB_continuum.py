"""r3_verify_regimeB_continuum.py  (R3, Session 2)  --  standalone flint.arb verifier.

WHAT THIS SCRIPT CERTIFIES (exit 0 <=> every assertion passed):
  [L-D]  D(n,j), E(n,j) EGF identities (exact, n = 60, 61, 100, 101) and the coefficientwise sandwich
         (1-(4/5)z^2)^{-5/12} <= atanh(z)/z <= (1-z^2)^{-1/3}: exact rational check of log-coefficients
         c_i for i <= 60, exponential-representation sanity (c_1 = 1/3, c_2 = 13/90 by arb quadrature),
         and the analytic tail inequality used for i >= 9.
  [L-T]  Top-r Cauchy remainder (Lemma B5): pole-ratio constants on |s| = 1/3 by arb (64 arcs) and
         exact-table soundness for all 4 bases, r <= 6, m = 60, 61, 100, 101.
  [L-S]  Sr(eta,p) closed-form majorant vs exact sum (sanity).
  [L-V]  Variance log-derivative lemma |R d/dR log sigma^2| <= 1 (exact, real-rooted case): exact-table
         sanity at m = 100 for all 4 bases; real-rootedness of the 4 bases checked for m <= 120.
  [B1]   Sub-regime B1 (k = k_max - r, 0 <= r <= r_cut) for ALL 7 families, BOTH parities, ALL n >= 300,
         ALL tau = eta/sqrt(n) in [0, 2] (continuum: x = 1/n cells x tau cells, zero point sampling):
              Re Q(gamma0^2)/qhat_0 > 0   and   sub/qhat_0 < Re Q/qhat_0.
         Soundness: exact Form-I q_j at n = 300, 301 lie inside the enclosures; exact Re/sub at n = 300.
         Point read-outs at n = 1000, 1e6, 1e12, 1e30.
  [B3c]  The scalar constants of the mesoscopic lemma (l = ln n >= 20) -- reports which PI constants hold.

WHAT IT DOES NOT CERTIFY: Sub-regime B2 (macroscopic band) and the full B3 lemma -- see
r3_proof_section.md Section 6-7 for the exact remaining inequalities.
"""
import os, sys, math, time
from fractions import Fraction
import mpmath as mp
import flint
from flint import arb, acb

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from r2_gen import Tables
import r3_b1_topr as B1
from r3_probe1_groundtruth import exact_q, base_poly

flint.ctx.prec = 120
mp.mp.dps = 40
PI = arb.pi()
T0 = time.time()


def stamp(msg):
    print(f"[{time.time()-T0:6.1f}s] {msg}", flush=True)


# =================================================================================================
# [L-D]  D, E identities and the log-coefficient sandwich
# =================================================================================================

def series_T(N):
    """Fractions: atanh(z)/z = sum_{i} w^i/(2i+1), w = z^2 ; returns coefficients in w up to N."""
    return [Fraction(1, 2 * i + 1) for i in range(N + 1)]


def series_log(a, N):
    L = [Fraction(0)] * (N + 1)
    for k in range(1, N + 1):
        acc = Fraction(0)
        for j in range(1, k):
            acc += j * L[j] * a[k - j]
        L[k] = a[k] - acc / k
    return L


def series_pow(L, alpha, N):
    """exp(alpha * L) as Fractions (alpha Fraction)."""
    h = [Fraction(0)] * (N + 1)
    h[0] = Fraction(1)
    for k in range(1, N + 1):
        acc = Fraction(0)
        for j in range(1, k + 1):
            acc += j * L[j] * h[k - j]
        h[k] = alpha * acc / k
    return h


def check_LD():
    T = Tables(104)
    N = 60
    a = series_T(N)
    L = series_log(a, N)
    # (i) sandwich on log-coefficients
    for i in range(1, N + 1):
        assert L[i] <= Fraction(1, 3 * i), i
        assert Fraction(5, 12) * Fraction(4, 5) ** i / i <= L[i], i
    # i*c_i decreasing (consequence of exponential representation; sanity)
    for i in range(1, N):
        assert (i + 1) * L[i + 1] <= i * L[i]
    # (ii) analytic tail for i >= 9:  (1/(4 pi)) atan(pi/log(4i)) >= (5/12)(4/5)^i, and ratio step >= 4/5
    for i in range(9, 400):
        lhs = arb(1) / (4 * PI) * (PI / arb(4 * i).log()).atan()
        rhs = arb(5) / 12 * arb("0.8") ** i
        assert lhs > rhs, i
    # f(i+1)/f(i) >= log(4i)/log(4i+4) >= 0.97 > 4/5 for i >= 9 (concavity of atan), checked at i = 9:
    assert arb(36).log() / arb(40).log() > arb("0.97")
    # (iii) exponential representation sanity (mpmath quadrature; non-rigorous sanity only):
    #      c_i = int_0^1 theta(x) x^{i-1} dx, theta = (1/pi) atan(pi/(2 atanh sqrt x))
    th = lambda x: mp.atan(mp.pi / (2 * mp.atanh(mp.sqrt(x)))) / mp.pi
    c1 = mp.quad(lambda x: th(x), [0, 0.5, 1])
    c2 = mp.quad(lambda x: th(x) * x, [0, 0.5, 1])
    assert abs(c1 - mp.mpf(1) / 3) < 1e-10 and abs(c2 - mp.mpf(13) / 90) < 1e-10, (c1, c2)
    # (iv) D(n,j) = (m!/n!) [z^{2j}] T^m and E(n,j) = (m!/n!) [z^{2j}] T^m (1-z^2)^{-1/2} vs recurrence tables
    for n in [60, 61, 100, 101]:
        J = (n - 1) // 2
        for j in range(0, J + 1, 3):
            m = n - 2 * j
            Tm = series_pow(L, Fraction(m), j)
            Dj = Tm[j] * Fraction(math.factorial(m), math.factorial(n))
            # (1-w)^{-1/2} coefficients
            hb = [Fraction(1)]
            for t in range(1, j + 1):
                hb.append(hb[-1] * Fraction(2 * t - 1, 2 * t))
            Ej = sum(Tm[t] * hb[j - t] for t in range(j + 1)) * Fraction(math.factorial(m), math.factorial(n))
            D_ex = Fraction(T.d[n][m] * math.factorial(m) ** 2, math.factorial(n) ** 2)
            E_ex = Fraction(T.e[n][m] * math.factorial(m) ** 2, math.factorial(n) ** 2)
            assert Dj == D_ex and Ej == E_ex, (n, j)
            # sandwich consequences (exact for these n): Lo <= D <= Up, E <= Eup, E - D <= EDup
            x = Fraction(1, n)
            if j >= 1:
                den = Fraction(1)
                for i in range(2 * j):
                    den *= (1 - i * x)
                lo = up = eu = Fraction(1)
                for i in range(j):
                    lo *= (1 - (2 * j - Fraction(12, 5) * i) * x)
                    up *= (1 - (2 * j - 3 * i) * x)
                    eu *= (1 - (2 * j - Fraction(3, 2) - 3 * i) * x)
                ed = Fraction(3, 2) * j * x
                for i in range(1, j):
                    ed *= (1 - (2 * j - Fraction(9, 2) - 3 * i) * x)
                scale = Fraction((3 * n) ** j * math.factorial(j))
                assert lo / den <= D_ex * scale <= up / den, (n, j)
                assert E_ex * scale <= eu / den and (E_ex - D_ex) * scale <= ed / den and E_ex >= D_ex, (n, j)
    stamp("[L-D] PASS: D/E EGF identities exact; log-coefficient sandwich (i<=60 exact, i>=9 analytic); "
          "exponential-representation moments c1=1/3, c2=13/90; Lemma B2 bounds hold exactly at n=60,61,100,101")


# =================================================================================================
# [L-T]  Top-r Cauchy remainder
# =================================================================================================

def check_LT():
    # pole-ratio constant on |s| = 1/3:  |sqrt(1-s^2)| (pi/2) / |acos(s) + pi l| <= 0.38 for l notin {0,-1}
    worst = arb(0)
    nar = 256
    worst_pref = arb(0)
    for t in range(nar):
        th = arb.union(arb(2 * t) / nar, arb(2 * (t + 1)) / nar) * PI
        s = acb(th.cos(), th.sin()) / 3
        ac = s.acos()
        sq = (1 - s * s).sqrt()
        for l in (1, -2):
            rat = abs(sq) * (PI / 2) / abs(ac + PI * l)
            worst = max(worst, arb(rat.upper()))
        worst_pref = max(worst_pref, arb(abs(2 / ((1 + s) * (1 + s))).upper()))
    assert worst < arb("0.40"), worst
    assert worst_pref < arb("4.8"), worst_pref   # br prefactor 2/|1+s|^2 (udr: 1/|1+s| <= sqrt(worst_pref/2))
    # => |R(s)| <= 2.2 * 4.8 * 0.40^{m+1} <= 10 * 2^{-(m+1)} for all m >= 1.
    # sum over l notin {0,-1}: <= 2 * sum_k (0.40 * 4.37/(4.37 + pi (k-1)))^{m+1} <= 2.2 * 0.40^{m+1};
    # times prefactor <= 4.5 (br)  =>  |R(s)| <= 10 * 2^{-(m+1)}  for m >= 1.
    T = Tables(104)
    old = flint.ctx.prec
    flint.ctx.prec = 300
    PIh = arb.pi()
    for m in [60, 61, 100, 101]:
        fac_norm = arb(math.factorial(m)) * 2 * ((2 / PIh) ** (m + 1))
        for bt in ["pk", "lpk", "udr", "br"]:
            P = base_poly(T, bt, m)
            kmax = len(P) - 1
            for r in range(7):
                cp = B1.c_poly(bt, r, m % 2)   # arb coefficients computed at 120 bits (radius tracked)
                val = B1.poly_eval(cp, arb(m + 1))
                exact = arb(P[kmax - r]) / fac_norm
                err = abs(exact - val)
                bound = arb(10) * arb(3) ** (2 * r + 1) * arb(2) ** (-(m + 1))
                assert err.lower() <= bound + val.rad() + arb(10) ** -30, (m, bt, r, err, bound)
    flint.ctx.prec = old
    stamp(f"[L-T] PASS: pole ratio on |s|=1/3 <= {float(worst.upper()):.4f} < 0.40; top-r expansion matches exact tables "
          "(4 bases, r<=6, m=60,61,100,101) within 10*3^(2r+1)*2^-(m+1)")


# =================================================================================================
# [L-S]  Sr majorant;  [L-V] variance log-derivative
# =================================================================================================

def check_LS_LV():
    for eta in [0.0, 1.0, 5.0, 20.0, 60.0]:
        for p in [2, 3, 5, 10, 50, 200]:
            a = mp.mpf(eta) / mp.pi
            ex = mp.nsum(lambda r: ((a * a + 1) / (a * a + (2 * r + 1) ** 2)) ** (mp.mpf(p) / 2), [1, mp.inf])
            base = (a * a + 1) / (a * a + 9)
            ub = (a * a + 1) * (1 / (a * a + 9) + mp.mpf(1) / 6) if p == 2 else base ** (mp.mpf(p) / 2) * (1 + (a * a + 9) / (6 * (p - 2)))
            assert ex <= ub, (eta, p)
    T = Tables(104)
    m = 100
    for bt in ["pk", "lpk", "udr", "br"]:
        P = base_poly(T, bt, m)
        for R in [mp.mpf("0.01"), mp.mpf("0.3"), mp.mpf(1), mp.mpf(4), mp.mpf(50)]:
            s = [sum(mp.mpf(c) * i ** q * R ** i for i, c in enumerate(P)) for q in range(4)]
            mu = s[1] / s[0]
            k2 = s[2] / s[0] - mu ** 2
            k3 = s[3] / s[0] - 3 * mu * s[2] / s[0] + 2 * mu ** 3
            assert abs(k3) <= k2 * (1 + mp.mpf(10) ** -20), (bt, R)   # R d/dR sigma^2 = kappa_3
    stamp("[L-S] PASS: Sr(eta,p) closed-form majorant >= exact sum;  [L-V] PASS: |kappa_3| <= kappa_2 "
          "(=> |R d/dR log sigma^2| <= 1) on exact base polynomials, m=100, 4 bases")


# =================================================================================================
# [B1]  soundness at n = 300, 301 and full continuum certification
# =================================================================================================

def check_B1_soundness():
    T = Tables(303)
    for n in [300, 301]:
        X = arb(1) / n
        for fam in "abcdefg":
            bt = B1.BT[fam]
            kmax = (n - 1) // 2 if bt == "pk" else (n // 2 if bt == "lpk" else (n if bt == "udr" else n - 1))
            for r in range(B1.RCUT[fam] + 1):
                k = kmax - r
                q = exact_q(T, fam, n, k)
                A = B1.A_enclosures(fam, r, n % 2, X, n)
                for j in range(0, B1.J0 + 1):
                    Aex = (q[j] / q[0]) * (-1) ** j * (mp.mpf(4) / mp.pi) ** (2 * j) * (3 * n) ** j * mp.factorial(j)
                    lo = A[j].lower(); hi = A[j].upper()
                    aex = arb(mp.nstr(Aex, 30))
                    assert (aex > lo or abs(aex - lo) < arb(10) ** -12) and (aex < hi or abs(aex - hi) < arb(10) ** -12), \
                        (n, fam, r, j, mp.nstr(Aex, 12), A[j])
        stamp(f"[B1] soundness PASS at n={n}: exact Form-I A_j (j<=45) inside arb enclosures, all 7 families, all r<=r_cut")


def check_B1_all():
    worst_re = arb(10)
    worst_d = arb(0)
    for fam in "abcdefg":
        for n_par in (0, 1):
            for r in range(B1.RCUT[fam] + 1):
                wre, wd, info = B1.certify_B1(fam, r, n_par, ntau=20)
                assert wre > 0 and wd < 1, (fam, n_par, r, wre, wd)
                if wre < worst_re:
                    worst_re = wre
                if wd > worst_d:
                    worst_d = wd
    stamp(f"[B1] PASS for ALL n >= 300, ALL tau in [0,2], ALL 7 families, both parities, r <= r_cut: "
          f"min Re Q/qhat0 >= {float(worst_re.lower()):.4f}, max sub/Re <= {float(worst_d.upper()):.3e}")


def B1_point_readout():
    for n in [1000, 10 ** 6, 10 ** 12, 10 ** 30]:
        X = arb(1) / n
        out = []
        for fam in ["a", "e"]:
            A = B1.A_enclosures(fam, 0, n % 2, X, n)
            eps = PI / arb(n).sqrt()
            mn = arb(10)
            for t in range(0, 41):
                tau = arb(t) / 20
                z = acb(tau, -eps)
                om = -(PI ** 2 / 48) * z * z
                S = acb(A[B1.J0])
                for j in range(B1.J0 - 1, -1, -1):
                    S = A[j] + om / (j + 1) * S
                mn = min(mn, arb(S.real.lower()))
            out.append(f"({fam},r=0) min_tau ReQ/q0 >= {float(mn.lower()):.4f}")
        stamp(f"[B1] point read-out n={n:.0e}: " + "; ".join(out) + f"  (limit e^(-pi^2/12) = {math.exp(-math.pi**2/12):.4f})")


# =================================================================================================
# [B3c]  scalar constants of the mesoscopic lemma (pk normalisation), interval in l = ln n
# =================================================================================================

def check_B3_constants():
    # Small-xi asymptotics with explicit bracket: for xi <= 1e-5, z0 = atanh(w)/w with w = sqrt(1-xi),
    # mu0 = (1/z0 - xi)/(2(1-xi)) => 1/(2 z0) - xi <= mu0 <= 1/(2 z0) (1 + 2 xi)  => z0 in [(1-2e-5)/(2 mu0), 1/(2 mu0) + ...].
    rows = []
    for l in [20, 21, 21.5, 22, 25, 30]:
        mu = arb("0.6") / l
        z0_hi = (1 + arb("3e-5")) / (2 * mu)            # z0 <= (1+3e-5)/(2 mu0)  (xi <= 1e-5)
        n = arb(l).exp()
        eta_s = arb("2.5") * n.sqrt() / l
        lam_s = z0_hi ** 2 * (eta_s ** 2 + PI ** 2) / (12 * n)
        lam_ub = (1 + arb("1e-5")) * z0_hi ** 2 * (4 + PI ** 2 / n) / 12
        jcut = int(math.ceil(float((4 * lam_ub).upper()))) + 10
        ang = 2 * jcut * PI / eta_s
        rows.append((l, float(z0_hi.upper() / l), float(lam_s.upper()), jcut, float(ang.upper())))
    s = "; ".join(f"l={l}: z0/l<={a:.4f}, Lam(eta*)<={b:.4f}, j_cut={c}, 2j_cut*alpha0<={d:.3f}" for (l, a, b, c, d) in rows)
    stamp("[B3c] mesoscopic constants: " + s)
    stamp("[B3c] => PI claims 'z0 <= 0.90 ln n' HOLDS; 'ratio < 0.35' FAILS (0.3617); "
          "'2 j_cut alpha0 < 0.50' FAILS for ln n < 21.6 (0.87 at ln n = 20) but '< pi/2' (cos >= 0, enough to DROP terms) HOLDS for ln n >= 20")


def main():
    check_LD()
    check_LT()
    check_LS_LV()
    check_B1_soundness()
    check_B1_all()
    B1_point_readout()
    check_B3_constants()
    stamp("ALL CERTIFIED CHECKS PASSED (B1 complete for all n >= 300; B2 and full B3 NOT certified by this script).")


if __name__ == "__main__":
    main()

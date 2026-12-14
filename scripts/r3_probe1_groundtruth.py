"""r3_probe1_groundtruth.py  (R3, Session 2)
Ground truth for Dual Regime B at n = 300, 301: exact normalized q_j (Form I) for all 7 families,
exact Re Q(gamma0^2)/q0, |Q|/q0 and exact dual ratio sub/|Q| on a fine eta grid in [0, 2 sqrt(n)].
Also records the positivity pattern of q_j and the "effective Lambda" max_j log(|q_j||g0|^{2j}/q0).
"""
import os, sys, math, time
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from r2_gen import Tables

mp.mp.dps = 40


def base_poly(T, bt, m):
    if bt == "pk":
        return T.Ppk[m][1:]
    if bt == "lpk":
        return T.Plpk[m]
    if bt == "udr":
        return T.Pudr[m]
    U = T.Pudr[m]
    G, prev = [], 0
    for x in U:
        cur = 2 * x - prev
        G.append(cur)
        prev = cur
    return G[:-1]


BT = {"a": "pk", "d": "pk", "b": "lpk", "c": "lpk", "e": "udr", "f": "udr", "g": "br"}


def exact_q(T, fam, n, k):
    """normalized q_j / (n! 2^n), j = 0..J (Form I)."""
    J = (n - 1) // 2
    out = []
    nf = math.factorial(n)
    for j in range(J + 1):
        m = n - 2 * j
        fd = mp.mpf(T.d[n][m] * math.factorial(m) * 2 ** m) / nf
        fe = mp.mpf(T.e[n][m] * math.factorial(m) * 2 ** m) / nf
        bt = BT[fam]
        step = 2 if fam in ("e", "f", "g") else 1
        if fam == "g" and m == 1:
            val = 0
            for s in range(j):
                if k == 2 * s + 1:
                    val += 2 * (-1) ** s * math.comb(j - 1, s)
                if k == 2 * s + 2:
                    val -= 2 * (-1) ** s * math.comb(j - 1, s)
            q = fd * val
        else:
            Pm = base_poly(T, bt, m)
            val = sum((-1) ** s * math.comb(j, s) * (Pm[k - step * s] if 0 <= k - step * s < len(Pm) else 0) for s in range(j + 1))
            q = (fe if fam == "b" else fd) * val
            if fam == "f" and j >= 1:
                Pl = T.Plpk[m]
                val2 = 0
                for s in range(j):
                    for eps_x, sgn_x in [(0, 1), (1, -1)]:
                        idx2 = k - 1 - eps_x - 2 * s
                        if idx2 >= 0 and idx2 % 2 == 0 and (idx2 // 2) < len(Pl):
                            val2 += sgn_x * (-1) ** s * math.comb(j - 1, s) * Pl[idx2 // 2]
                q += (fe - fd) * val2
        out.append(q / 2 ** n)
    return out


def Sr_exact(eta, p):
    g0 = eta * eta + mp.pi ** 2
    acc = mp.mpf(0)
    Rc = max(30, int(float(eta) / math.pi) + 30)
    for r in range(1, Rc):
        acc += (g0 / (eta * eta + ((2 * r + 1) * mp.pi) ** 2)) ** (mp.mpf(p) / 2)
    acc += ((mp.sqrt(g0) / mp.pi) ** p) / (2 * (p - 1)) * mp.mpf(2 * Rc - 1) ** (-(p - 1)) if p > 1 else 0
    return acc


SR_CACHE = {}


def sr_table(n, neta):
    key = (n, neta)
    if key in SR_CACHE:
        return SR_CACHE[key]
    emax = 2 * math.sqrt(n)
    tab = []
    for i in range(neta + 1):
        et = emax * i / neta
        g0 = et * et + math.pi ** 2
        Rc = int(et / math.pi) + 60
        rats = [g0 / (et * et + ((2 * r + 1) * math.pi) ** 2) for r in range(1, Rc)]
        row = {}
        for p in range(2, n + 2):
            s = sum(x ** (p / 2) for x in rats)
            s += math.exp(p * math.log(math.sqrt(g0) / math.pi) - (p - 1) * math.log(2 * Rc - 1)) / (2 * (p - 1))
            row[p] = s
        tab.append(row)
    SR_CACHE[key] = tab
    return tab


def analyze(T, fam, n, k, neta=120):
    srt = sr_table(n, neta)
    q = exact_q(T, fam, n, k)
    J = len(q) - 1
    q0 = q[0]
    signs = "".join("+" if x > 0 else ("-" if x < 0 else "0") for x in q[:40])
    emax = 2 * math.sqrt(n)
    worst_re, worst_dual, worst_mod = 9.0, 0.0, 9.0
    effL = 0.0
    for i in range(neta + 1):
        et = mp.mpf(emax * i / neta)
        g0 = mp.mpc(et, -mp.pi)
        w = g0 * g0
        Q = mp.mpc(0)
        wp = mp.mpc(1)
        absS = mp.mpf(0)
        sub = mp.mpf(0)
        gsq = abs(w)
        for j in range(J + 1):
            Q += q[j] * wp
            t = abs(q[j]) * gsq ** j
            if j > 0 and q0 != 0:
                effL = max(effL, float(mp.log(t / abs(q0) + mp.mpf(10) ** -300)))
            sub += t * srt[i][max(2, n + 1 - 2 * j)]
            wp *= w
        re = float(mp.re(Q) / q0)
        worst_re = min(worst_re, re)
        worst_mod = min(worst_mod, float(abs(Q) / abs(q0)))
        worst_dual = max(worst_dual, float(sub / abs(Q)))
    return signs, worst_re, worst_mod, worst_dual, effL


def main():
    t0 = time.time()
    for n in [300, 301]:
        T = Tables(n + 2)
        print(f"=== n = {n}  (Tables built {time.time()-t0:.1f}s) ===")
        for fam in "abcdefg":
            cf = 2 if fam in "efg" else 1
            bt = BT[fam]
            kmax = (n - 1) // 2 if bt == "pk" else (n // 2 if bt == "lpk" else (n if bt == "udr" else n - 1))
            kB = math.ceil(0.60 * cf * n / math.log(n))
            ks = sorted(set([kB, kB + 1, int(0.03 * cf * n), (kB + kmax) // 2, int(0.8 * kmax), kmax - 7, kmax - 5, kmax - 4, kmax - 2, kmax]))
            ks = [k for k in ks if 1 <= k <= kmax]
            for k in ks:
                s, wr, wm, wd, eL = analyze(T, fam, n, k)
                print(f"  ({fam}) k={k:4d}/{kmax}: minReQ/q0={wr:+.4f} min|Q|/q0={wm:.4f} max sub/|Q|={wd:.2e} max log(|q_j||g0|^2j/q0)={eL:7.2f} signs={s}")
            sys.stdout.flush()
    print(f"done {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()

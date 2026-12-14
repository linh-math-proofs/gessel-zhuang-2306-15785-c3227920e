# Real-Rootedness of the Gessel–Zhuang Two-Sided Peak Slices

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/gessel-zhuang-2306-15785-c3227920e>
- **Source problem:** arXiv:2306.15785
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Gessel and Zhuang conjectured that the distributions of the inverse peak number and the inverse left peak number over permutations of $[n]$ with a fixed number of peaks, left peaks, or up-down runs, and of the inverse peak number over permutations with a fixed number of biruns, are all real-rooted. We prove this for every $n\ge1$ and every slice. A quadratic change of variables turns the negative roots of each slice polynomial into the positive zeros of an alternating Dirichlet series whose coefficients are coefficient extractions from six families of signed-word polynomials. We show these signed-word polynomials are real-rooted and interlacing by a partial-fraction Herglotz argument. Two exact representations of the Dirichlet series, a finite residue sum and a Poisson--Laplace pole series, then force the required number of sign changes. For $n\ge300$ this is done by explicit analytic bounds, several of them certified by interval arithmetic. For $n\le299$ all $224{,}848$ slices are certified by exact integer sign alternation.

## Introduction

For $\pi\in\Sn$ let $\pk(\pi)$ be the number of peaks $\pi(i-1)<\pi(i)>\pi(i+1)$, $2\le i\le n-1$; let $\lpk(\pi)=\pk(\pi)+\mathbf 1[n\ge2,\ \pi(1)>\pi(2)]$ count left peaks; let $\br(\pi)$ be the number of biruns (maximal monotone runs of consecutive entries) and $\udr(\pi)=\br(\pi)+\mathbf 1[\pi(1)>\pi(2)]$ the number of up-down runs, with $\br=\udr=1$ on $\mathfrak S_1$. Put $\ipk(\pi)=\pk(\pi^{-1})$ and $\ilpk(\pi)=\lpk(\pi^{-1})$.

In their study of two-sided permutation statistics through symmetric functions, Gessel and Zhuang \cite{GZ} computed the joint distributions of $(\pk,\ipk)$, $(\lpk,\ilpk)$, $(\lpk,\ipk)$, $(\udr,\ipk)$, $(\udr,\ilpk)$ and $(\br,\ipk)$ and observed that every fixed-slice distribution of the inverse statistic appears to be real-rooted. They checked this for all $n\le50$ \cite[Conjecture~7.1]{GZ}. The one-sided polynomials (peak, left peak, up-down run, birun) are classically real-rooted through Stembridge's enriched $P$-partitions \cite{Ste} and their refinements \cite{Pet,MW}, but none of the usual tools passes to slices. For example, consecutive slices need not interlace (at $n=14$ the stripped slices $k=0$ and $k=1$ of family (a) below do not), and the analogous slices for $(\operatorname{des},\ipk)$, which satisfy a recurrence of the same shape as those in Section~(sec:setup), already acquire non-real roots at $n=23$. Real-rootedness here is therefore a quantitative amplitude-dominance phenomenon rather than a consequence of a stability-preserving recurrence.

**Theorem (Gessel--Zhuang {\cite[Conjecture~7.1).** {GZ}}]
For every $n\ge1$ the following polynomials in $t$ have only real roots:
\begin{align*}
&\text{(a)}\ \sum_{\pk(\pi)=k}t^{\ipk(\pi)+1}\ (0\le k\le\lfloor\tfrac{n-1}{2}\rfloor),&
&\text{(b)}\ \sum_{\lpk(\pi)=k}t^{\ilpk(\pi)}\ (0\le k\le\lfloor\tfrac n2\rfloor),\\
&\text{(c)}\ \sum_{\lpk(\pi)=k}t^{\ipk(\pi)+1}\ (0\le k\le\lfloor\tfrac n2\rfloor),&
&\text{(d)}\ \sum_{\pk(\pi)=k}t^{\ilpk(\pi)}\ (0\le k\le\lfloor\tfrac{n-1}{2}\rfloor),\\
&\text{(e)}\ \sum_{\udr(\pi)=k}t^{\ipk(\pi)+1}\ (1\le k\le n),&
&\text{(f)}\ \sum_{\udr(\pi)=k}t^{\ilpk(\pi)}\ (1\le k\le n),\\
&\text{(g)}\ \sum_{\br(\pi)=k}t^{\ipk(\pi)+1}\ (1\le k\le n),
\end{align*}
all sums running over $\pi\in\Sn$.

These are exactly the coefficient extractions $[s^{k+1}]P_n^{(\pk,\ipk)}(s,t)$, $[s^k]P_n^{(\lpk,\ilpk)}(s,t)$, $[s^k]P_n^{(\pk,\ilpk)}(t,s)$, $[s^{k+1}]P_n^{(\pk,\ilpk)}(s,t)$, $[s^k]P_n^{(\udr,\ipk)}(s,t)$, $[s^k]P_n^{(\udr,\ilpk)}(s,t)$ and $[s^k]P_n^{(\br,\ipk)}(s,t)$ of \cite{GZ}; in (c) the swapped arguments become the displayed sum under $\pi\mapsto\pi^{-1}$. For $n\ge2$ the slice (g) with $k=n$ is the zero polynomial, since $\br\le n-1$, and is real-rooted by convention.

\smallskip
\noindent**Strategy.** Each slice is $t^{\epsilon}R_{n,k}(t)$ with $R_{n,k}\in\mathbb Z_{\ge0}[t]$, and it suffices to produce enough negative roots of $R_{n,k}$. Under $t=-1/\sinh^2(\eta/2)$ these become the positive zeros of an alternating Dirichlet series $\mathcal S_{n,k}(\eta)=\sum_m(-1)^mP_{n,k}(m)e^{-m\eta}$, where $P_{n,k}(m)$ is the $k$-th coefficient of a signed-word polynomial in an auxiliary variable $y$ (Section~(sec:transform)). The proof then exhibits $\Dneg+1$ points of strict sign alternation of $\mathcal S_{n,k}$, where $\Dneg$ is the number of negative roots required. At large $\eta$ a single term of the series dominates (the *primal* picture); at small $\eta$ an exact pole expansion of the series has a single dominant oscillating mode (the *dual* picture); and the two are glued on overlapping windows. Section~(sec:trust) separates what is proved by hand from what is certified by machine.

## Setup and two reductions

\noindent**Type W and Type L.** We call (a), (c), (e), (g) the families of *type W* (weighted by $t^{\ipk+1}$) and (b), (d), (f) those of *type L* (weighted by $t^{\ilpk}$). For type W write $f_{n,k}=tR_{n,k}$, so $\deg R_{n,k}\le\lfloor(n-1)/2\rfloor=:\Dneg$. For type L put $R_{n,k}=f_{n,k}$, so $\deg R_{n,k}\le\lfloor n/2\rfloor$; since $\ilpk(\pi)=0$ only for the identity, $R_{n,k}(0)=0$ for every type-L slice except (b) and (d) with $k=0$ and (f) with $k=1$, and we put $\Dneg:=\lfloor n/2\rfloor-1$. In either case, *a slice is real-rooted as soon as $R_{n,k*$ has $\Dneg$ distinct negative zeros}. The three exceptional type-L slices are handled directly in Proposition~(prop:small).

\noindent**Bivariate formulas.** Let $d(n,m)$ be the number of permutations of $[n]$ with $m$ cycles, all of odd length, and $e(n,m)$ the number with $m$ odd cycles and any number of even cycles. Gessel and Zhuang \cite[Theorems~3.4, 4.4, 4.8, 5.3]{GZ} prove, for instance,
\begin{equation}
P_n^{(\pk,\ipk)}(s,t)=\frac1{n!}\sum_{m=1}^n d(n,m)\bigl((1-s)(1-t)\bigr)^{\frac{n-m}2}P_m^{\pk}(s)P_m^{\pk}(t),
\end{equation}
and analogous formulas with $e(n,m)$ and $P^{\lpk}$ for $(\lpk,\ilpk)$, with $P^{\lpk}(s)P^{\pk}(t)$ for $(\lpk,\ipk)$, and with $(1-s^2)$ and $P^{\udr}$ for $(\udr,\ipk)$. The up-down-run and birun families reduce to the peak families by an elementary pointwise identity.

**Theorem.** 
Let $\val(\pi)$ be the number of interior valleys of $\pi\in\Sn$. Then
\[
(1+u)\,u^{\udr(\pi)}=u^{2\lpk(\pi)+1}+u^{2\val(\pi)+2}.
\]
Consequently, for $n\ge1$,
\begin{align*}
(1+u)P_n^{(\udr,\ipk)}(u,v)&=P_n^{(\pk,\ipk)}(u^2,v)+u\,P_n^{(\lpk,\ipk)}(u^2,v),\\
(1+u)P_n^{(\udr,\ilpk)}(u,v)&=P_n^{(\pk,\ilpk)}(u^2,v)+u\,P_n^{(\lpk,\ilpk)}(u^2,v),
\end{align*}
and for $n\ge2$, $(1+u)P_n^{(\br,\ipk)}(u,v)=2P_n^{(\udr,\ipk)}(u,v)$.

**Proof.** 
For $n=1$ both sides equal $u+u^2$. For $n\ge2$ interior turning points alternate between peaks and valleys, so $\br=1+\pk+\val$. If $\pi(1)<\pi(2)$ the first turn is a peak, so $\pk-\val\in\{0,1\}$, $\lpk=\pk$ and $\udr=1+\pk+\val$; in both cases $\{\udr,\udr+1\}=\{2\lpk+1,2\val+2\}$. If $\pi(1)>\pi(2)$ the first turn is a valley, $\val-\pk\in\{0,1\}$, $\lpk=\pk+1$ and $\udr=2+\pk+\val$, and the same equality of pairs holds. This is the pointwise identity.

The complement $\pi^c=w_0\circ\pi$ reverses $\pi^{-1}$, so $\ipk(\pi^c)=\ipk(\pi)$ while $\val(\pi)=\pk(\pi^c)$; summing the pointwise identity against $v^{\ipk(\pi)+1}$ gives the first bivariate identity. For $n\ge2$, complementation also preserves $\br$ and swaps the two cases $\pi(1)\lessgtr\pi(2)$, so $u^{\udr(\pi)}+u^{\udr(\pi^c)}=(1+u)u^{\br(\pi)}$, giving the birun identity. Complementation does not preserve $\ilpk$, so the second identity is obtained instead by substituting $u=2s/(1+s^2)$, $v=4t/(1+t)^2$ into \cite[Theorem~5.7(b)]{GZ} and comparing with \cite[Theorems~4.3(c), 4.6(c)]{GZ}. (Combinatorially it is the fibre-wise form of the pointwise identity over $\operatorname{Des}(\pi^{-1})$, via evacuation of the recording tableau.)

**Remark.** 
Three misprints in the arXiv version of \cite{GZ} matter for computation: Lemma~2.9(c) and \S5.4 should read $1-t^2E(x)H(x)$ and $1-s^2E(x)H(x)$, and Theorem~4.3(c) needs the factor $1/n!$ restored as in Theorem~4.4. In Table~1 ($n=7$) the coefficient $141s^4t^3$ should be $171s^4t^3$.

## The enriched transform and signed-word polynomials

Following Stembridge \cite{Ste} and Petersen \cite{Pet}, define $P_{n,k}(m)$ by
\begin{equation}
\begin{aligned}
\text{(W)}\quad&\frac{2v(1+v)^{n-1}}{(1-v)^{n+1}}R_{n,k}\Bigl(\frac{4v}{(1+v)^2}\Bigr)=\sum_{m\ge1}P_{n,k}(m)v^m,\\
\text{(L)}\quad&\frac{(1+v)^n}{(1-v)^{n+1}}R_{n,k}\Bigl(\frac{4v}{(1+v)^2}\Bigr)=\sum_{m\ge0}P_{n,k}(m)v^m.
\end{aligned}
\end{equation}
At $v=-e^{-\eta}$, $\eta>0$, the map $\eta\mapsto t=4v/(1+v)^2=-1/\sinh^2(\eta/2)$ is an increasing bijection $(0,\infty)\to(-\infty,0)$, and the prefactors never vanish. Hence the negative zeros of $R_{n,k}$ correspond bijectively, with multiplicity, to the positive zeros of
\[
\mathcal S_{n,k}(\eta)=\sum_{m\ge1}(-1)^mP_{n,k}(m)e^{-m\eta}\ \ \text{(W)},\qquad
\mathcal S_{n,k}(\eta)=\sum_{m\ge0}(-1)^mP_{n,k}(m)e^{-(m+\frac12)\eta}\ \ \text{(L)}.
\]
*Thus Theorem~(thm:main* for a given slice follows once $\mathcal S_{n,k)$ takes strictly alternating signs at $\Dneg+1$ decreasing points of $(0,\infty)$.}

\noindent**Signed-word polynomials.** For $e\ge1$ let
\[
D_e(z,y)=\sum_{j=0}^e(-1)^j\tbinom ej(1-y)^{\lfloor j/2\rfloor}z^j,\qquad E_e(z,y)=\sum_{j\ \mathrm{even}}\tbinom ej(1-y)^{j/2}z^j,
\]
and define $W_{e,n},L_{e,n}\in\mathbb Z[y]$ by $1+\sum_{n\ge1}W_{e,n}z^n=E_e/D_e$ and $1+\sum_{n\ge1}L_{e,n}z^n=(1-(1-y)z^2)^{\lfloor e/2\rfloor}/D_e$. Define $U_{e,n}^{\mathrm{even}},U_{e,n}^{\mathrm{odd}}$ and $B_{e,n}^{\mathrm{even}},B_{e,n}^{\mathrm{odd}}$ by
\begin{gather*}
U^{\mathrm{even}}=\frac{y(W-L)}{1-y},\quad U^{\mathrm{odd}}=\frac{L-yW}{1-y},\quad
B^{\mathrm{even}}=\frac{2(U^{\mathrm{even}}-yU^{\mathrm{odd}})}{1-y},\quad B^{\mathrm{odd}}=\frac{2(U^{\mathrm{odd}}-U^{\mathrm{even}})}{1-y},
\end{gather*}
which are the even and odd parts of $(1+x)U(x)=x^2W(x^2)+xL(x^2)$ and $(1+x)B(x)=2U(x)$, mirroring Theorem~(thm:udr). Over the alphabets $\{1'<1<\dots<m'<m\}$ ($e=2m$) and $\{0<1'<1<\dots<m'<m\}$ ($e=2m+1$), these polynomials enumerate words of length $n$ by the peak, left peak, up-down-run and birun numbers of their standardizations \cite[Proposition~4.15]{Pet}.

**Proposition (Duality).** 
With $e_m=2m$ for type W and $e_m=2m+1$ for type L,
\begin{gather*}
P^{(a)}_{n,k}(m)=[y^k]W_{2m,n},\quad P^{(d)}_{n,k}(m)=[y^k]W_{2m+1,n},\quad
P^{(b)}_{n,k}(m)=[y^k]L_{2m+1,n},\quad P^{(c)}_{n,k}(m)=[y^k]L_{2m,n},\\
P^{(e)}_{n,k}(m)=[y^{k'}]U^{\mathrm{par}}_{2m,n},\quad P^{(f)}_{n,k}(m)=[y^{k'}]U^{\mathrm{par}}_{2m+1,n},\quad P^{(g)}_{n,k}(m)=[y^{k'}]B^{\mathrm{par}}_{2m,n},
\end{gather*}
where $(\mathrm{par},k')=(\mathrm{even},k/2)$ or $(\mathrm{odd},(k-1)/2)$ according to the parity of $k$. All these polynomials have nonnegative integer coefficients. Moreover $W_{-e,n}=(-1)^nW_{e,n}$, so $P^{(a)}_{n,k}(u)=P^{(d)}_{n,k}(u-\tfrac12)$ as polynomials.

**Proof.** 
Put $\sigma=\sqrt{1-y}$, $y=4u/(1+u)^2$, so $\sigma=(1-u)/(1+u)$, and $w=\sigma z$. Then $D_e=\frac{(1-w)^e}{1-u}\bigl(1-u\,q(w)\bigr)$ with $q(w)=((1+w)/(1-w))^e$; expanding geometrically in $u$ and extracting $[w^n]$ gives
\[
\frac{2u(1+u)^{n-1}}{(1-u)^{n+1}}W_{e,n}\Bigl(\frac{4u}{(1+u)^2}\Bigr)=\sum_{i\ge1}u^i[w^n]\Bigl(\frac{1+w}{1-w}\Bigr)^{ei},
\]
and the analogous identity for $L_{e,n}$. Comparing with the coefficient of $v^m$ in \cite[Theorems~3.2(a), 4.3(a), 4.6(a)]{GZ} under (eq:transform) gives (a)--(d); Theorem~(thm:udr) then gives (e)--(g) after splitting even and odd powers. Nonnegativity follows from (eq:transform) since every power of $1+v$ there has nonnegative exponent. The symmetry $E_{-e}(-z)/D_{-e}(-z)=E_e(z)/D_e(z)$ gives the last claim.

\noindent**Real-rootedness of the signed-word polynomials.** Write $f\preceq g$ if $f,g$ are real-rooted with positive leading coefficients and the roots of $f$ interlace those of $g$ from the right (so $\deg g\in\{\deg f,\deg f+1\}$). For $f,g$ with nonnegative coefficients this holds iff $g$ has no zeros in the upper half-plane $\mathbb H$ and $\Im(f/g)\le0$ on $\mathbb H$. The following transfer lemma replaces Hermite--Biehler type arguments.

**Lemma (Herglotz transfer).** 
Let $f,g\in\mathbb R_{\ge0}[y]$ be nonzero, $f$ with only negative roots, $g$ with only nonpositive roots, $f\preceq g$ and $f(1)=g(1)$. Then
\[
u_1=\frac{g-yf}{1-y},\qquad u_2=\frac{f-g}{1-y}
\]
are polynomials with nonnegative coefficients and only nonpositive roots, and $u_1\preceq yu_2$ (if $u_2\ne0$) and $u_2\preceq u_1$ (if $u_1\ne0$).

**Proof.** 
We may assume $\gcd(f,g)=1$. Write $f=c\prod_{i=1}^d(y+r_i)$ with $0<r_1<\dots<r_d$. Interlacing gives $b_j:=g(-r_j)/(-r_jf'(-r_j))>0$, and partial fractions give
\[
\frac{g(z)}{f(z)}=b_\infty z+b_0+\sum_{j=1}^d\frac{b_jz}{z+r_j},\qquad b_\infty,b_0\ge0.
\]
At $z=1$ this reads $1=b_\infty+b_0+\sum_j\alpha_j$ with $\alpha_j=b_j/(1+r_j)>0$. Subtracting and dividing by $1-z$,
\[
\frac{u_1}{f}=b_0+\sum_j\frac{\alpha_jz}{z+r_j},\qquad \frac{u_2}{f}=b_\infty+\sum_j\frac{\alpha_jr_j}{z+r_j},
\]
so $u_1,u_2$ have nonnegative coefficients. For $z\in\mathbb H$, $\Im(u_1/f)\ge0$ gives $\Im(u_2/u_1)=\Im(f/u_1-1)\le0$, i.e.\ $u_2\preceq u_1$. For the other relation one has $\Im(zu_2/f)>0$, and a direct expansion yields the identity
\[
-\frac{|zu_2/f|^2}{\Im z}\,\Im\frac{u_1}{zu_2}=b_0b_\infty+\sum_j\frac{\alpha_j(b_0r_j^2+b_\infty|z|^2)}{|z+r_j|^2}+\sum_{i<j}\frac{\alpha_i\alpha_j|z|^2(r_i-r_j)^2}{|z+r_i|^2|z+r_j|^2}\ \ge0,
\]
whence $u_1\preceq yu_2$.

**Theorem.** 
For $e\ge2$, $n\ge2$: $W_{e,n}\preceq L_{e,n}$, both with only negative roots; $U^{\mathrm{odd}}_{e,n}\preceq U^{\mathrm{even}}_{e,n}$, both with only nonpositive roots; and for even $e$ and $n\ge3$, $B^{\mathrm{odd}}_{e,n}\preceq B^{\mathrm{even}}_{e,n}$, both with only nonpositive roots.

**Proof.** 
Write $(1+t)^{n-1}(1+t+\dots+t^{e-1})^{n+1}=\sum_{r=0}^{e-1}t^rF_r(t^e)$. Extracting residues modulo $e$ in $\sum_r[w^n]((1+w)/(1-w))^r\,t^r=2t(1+t)^{n-1}/(1-t)^{n+1}$ and comparing with the proof of Proposition~(prop:duality) identifies $(1+u)^{n-1}W_{e,n}(4u/(1+u)^2)=F_{e-1}(u)$ and $(1+u)^nL_{e,n}(4u/(1+u)^2)$ with $2F_{m-1}$ ($e=2m$) or $F_m+F_{m-1}$ ($e=2m+1$). We show that multiplication by $1+t+\dots+t^{e-1}$ and by $1+t$ preserves a chain $G_{e-1}\preceq\dots\preceq G_0$ of nonpositive-rooted $e$-sections of $Q(t)=\sum_rt^rG_r(t^e)$, using only the cone property of $\preceq$ and the shift duality $f\preceq g\Leftrightarrow g\preceq uf$. For the first factor the new sections are $\widehat G_r=\sum_{a\le r}G_a+u\sum_{a>r}G_a$. For $j<i$ put $B=\sum_{j<a\le i}G_a$ and $A=\sum_{a\le j}G_a+u\sum_{a>i}G_a$, so $\widehat G_i=A+B$, $\widehat G_j=A+uB$ and $B\preceq A\preceq uB$. Then $R=A/B$ satisfies $\Im R\ge0$ and $\Im(R/z)\le0$ on $\mathbb H$, and
\[
\Im\frac{\widehat G_i}{\widehat G_j}=\Im\frac{R+1}{R+z}=\frac{|z|^2\Im(R/z)-\Im R-\Im z}{|R+z|^2}<0 .
\]
For the factor $1+t$ the new sections are $\widetilde G_r=G_r+G_{r-1}$ with $G_{-1}:=uG_{e-1}$. For $i\ge j+2$, $\widetilde G_i\preceq\widetilde G_j$ follows from the cone property. For $i=j+1$ write $\widetilde G_{j+1}/\widetilde G_j=(1+R_1)/(1+R_2)$ with $R_1=G_{j+1}/G_j$, $R_2=G_{j-1}/G_j$. On $\mathbb H$, $\Im R_1\le0$, $\Im R_2\ge0$ and $\Im(R_1\overline{R_2})=|R_2|^2\Im(G_{j+1}/G_{j-1})\le0$, so $\Im\bigl((1+R_1)(1+\overline{R_2})\bigr)\le0$. Starting from $Q=1$ and inducting gives the chain $F_{e-1}\preceq\dots\preceq F_0$, hence $W_{e,n}\preceq L_{e,n}$ after the increasing map $u\mapsto4u/(1+u)^2$ of $(-1,0)$ onto $(-\infty,0)$. Since $W_{e,n}(1)=L_{e,n}(1)=e^n$, Lemma~(lem:herglotz) applied to $(W,L)$ gives the $U$ statement, and since $U^{\mathrm{even}}_{2m,n}(1)=U^{\mathrm{odd}}_{2m,n}(1)=\frac12(2m)^n$, a second application to $(U^{\mathrm{odd}},U^{\mathrm{even}})$ gives the $B$ statement.

For each of the six families $F\in\{W,L,U^{\mathrm{even}},U^{\mathrm{odd}},B^{\mathrm{even}},B^{\mathrm{odd}}\}$ and every tilt $u\in\mathbb R$, Theorem~(thm:signedRR) makes
\[
k'\longmapsto\frac{[y^{k'}]F_{e,n}(y)\,e^{k'u}}{F_{e,n}(e^u)}
\]
a Poisson--binomial law. This is the probabilistic handle on $P_{n,k}(m)$ used in the primal analysis. The roots of $D_e(\cdot,y)$ are explicit: with $\sigma=\sqrt{1-y}=\tanh\theta$ they are $z_r=\tanh(w_r)/\sigma$, $w_r=(\theta+i\pi r)/e$, so each $F_{e,n}(y)$ is an exact $e$-term spectral sum $\sum_{r<e}T^{(F)}_r(y)$ with a dominant term $r=0$, e.g.\ $T_r^{(W)}=\lambda_r^{n+1}/(ey\cosh^2w_r)$ with $\lambda_r=\sigma/\tanh w_r$.

## Two exact representations of the Dirichlet series

Let $p_n(E)=[w^n]((1+w)/(1-w))^E$ and $\tilde p_n(E-\frac12)=[w^n](1-w)^{-1}((1+w)/(1-w))^{E-1}$. Substituting $s=4q/(1+q)^2$ (families a--d) or $s=2r/(1+r^2)$ (families e--g) in the $s$-extraction and using Stembridge's peak identities, the $m$-dependence of (eq:GZ) cancels identically and one obtains
\begin{equation}
P_{n,k}(\ell)=\kappa(k)\sum_{s\ge0}c_s\,B_n(d-\mathrm{step}\cdot s,\ \ell),
\end{equation}
where $B_n(m,\ell)=p_n(m\ell)$ (type W) or the corresponding $p_n/\tilde p_n$ value at $m(\ell+\frac12)$ (type L), the *top order* $d$ is $2k+2$ for (a), (d), $2k+1$ for (b), (c) and $k$ for (e)--(g), and the $c_s$ are explicit, e.g.\ $\sum_sc_sq^s=(1-q)^{n+2}(1+q)^{-(n-2k)}$ for (a) and (d), and $(1-r)^2(1-r^2)^n(1+r^2)^{-(n+1-k)}$ for (e) and (f).

**Theorem (Finite-pole identity).** 
For $n,m\ge1$ and $\eta>0$ put $z_{m,r}=(\eta-(2r+1)\pi i)/m$ and $H^{(\varepsilon)}_n(z)=\cosh^{n-1+\varepsilon}(z/2)/\sinh^{n+1}(z/2)$. Then
\[
\sum_{\ell\ge1}(-1)^\ell p_n(m\ell)e^{-\ell\eta}=\frac1{2m}\sum_{r=0}^{m-1}H^{(0)}_n(z_{m,r}),
\]
and the type-L analogue holds with $H_n^{(m\bmod2)}$ and the weights $(-1)^r(-i)$.

**Proof.** 
With $e^z=(1+w)/(1-w)$, summing the geometric series first gives $-1+F(w)$, $F(w)=(1-w)^m/\bigl((1-w)^m+e^{-\eta}(1+w)^m\bigr)$, a rational function whose numerator and denominator both have degree $m$. Hence $F(w)/w^{n+1}$ has no residue at $\infty$ for $n\ge1$, and its finite poles off $0$ are the $m$ simple zeros $w_r=\tanh(z_{m,r}/2)$ of $1+e^{mz-\eta}$. The residue theorem on the Riemann sphere gives the formula, the derivative at $w_r$ being $-2m\cosh^2(z_{m,r}/2)$. For type L and odd $m$, the half-integer power cancels through $(1-w^2)^{-1/2}((1+w)/(1-w))^{1/2}=(1-w)^{-1}$, so again only a rational function appears.

Pairing $r=0$ with $r=m-1$ in the top term $m=d$ isolates a dominant mode,
\begin{equation}
\frac{\mathcal S_{n,k}(\eta)}{\kappa(k)}=A_d(\eta)\cos\Theta_A(\eta)+S_{\mathrm{err}}(\eta),
\end{equation}
where
\[
\Theta_A(\eta)=(n+1)\arctan\frac{\sin(\pi/d)}{\sinh(\eta/d)}+(2-\varepsilon_d)\arctan\Bigl(\tanh\frac{\eta}{2d}\tan\frac{\pi}{2d}\Bigr)-\frac\pi2\mathbf 1_L,
\]
$\varepsilon_d=\mathbf 1_L\cdot(d\bmod 2)$, and $A_d=|H^{(\varepsilon_d)}_n(z_{d,0})|/d>0$. Wherever $|S_{\mathrm{err}}|<A_d$, the sign of $\mathcal S_{n,k}$ at a solution of $\Theta_A=q\pi$ is $(-1)^q$.

**Proposition (Slices of top order $d\le3$).** 
Every slice with $d\le3$ is real-rooted for every $n\ge1$.

**Proof.** 
For $d=1$ the slices are $1$, $t$ or $2t$ (only the identity has $\lpk=0$ or $\udr=1$; only $12\cdots n$ and $n\cdots21$ have $\br=1$). For $d=2$, Theorem~(thm:finitepole) with $T=\tan^2\theta$, $\sinh(\eta/2)=\cot\theta$ gives closed forms:
\begin{gather*}
R^{(a)}_{n,0}(-\tan^2\theta)=\frac{\sin n\theta}{\sin\theta\cos^{n-1}\theta},\qquad R^{(d)}_{n,0}(-\tan^2\theta)=\frac{\cos n\theta}{\cos^n\theta},\\
R^{(e)}_{n,2}=R^{(a)}_{n,0}-1,\qquad R^{(f)}_{n,2}=R^{(d)}_{n,0}-1,\qquad R^{(g)}_{n,2}=2\bigl(R^{(a)}_{n,0}-2\bigr)
\end{gather*}
(at $t=-\tan^2\theta$). The first two have the explicit roots $-\tan^2(j\pi/n)$ and $-\tan^2((2j-1)\pi/2n)$. Since $0<\sin\theta\cos^{n-1}\theta\le n^{-1/2}(1-1/n)^{(n-1)/2}<\frac12$ for $n\ge3$, evaluating the last three at $\theta=(2j+1)\pi/2n$ or $j\pi/n$ and letting $\theta\to\pi/2$ exhibits the required number of sign changes. For $d=3$ the slices are (b), (c) with $k=1$ and (e)--(g) with $k=3$. For $n\ge17$ put $w=(\cosh(\eta/3)-\frac12)^{-1}$ and require $\Theta_A\ge q_0\pi$, with $q_0=1$ for type W and $q_0=2$ for type L; this forces $w\ge\frac{4\pi}{3\sqrt3(n+1)}$ (type W) and $w\ge\frac{14\pi}{3\sqrt3(n+1)}$ (type L). From $\sinh3a=4\sinh a(\sinh^2a+\frac34)$, $\cosh3a=4\cosh a(\sinh^2a+\frac14)$ with $a=\eta/6$, Theorem~(thm:finitepole) gives, relative to $A_3$: the real pole ($m=3$, $r=1$) is $<\frac12(1+w)^{-(n-1+\varepsilon)/2}$; for type L, $|S_1|/A_3<\frac34w(1+w)^{-n/2}$ and $|S_2|/A_3<\frac32w(1+w)^{-n/2}$; for type W, $|S_1|/A_3<\frac38w^2(1+w)^{-(n-1)/2}$ and $|S_2|/A_3<\frac3{2\sqrt2}\sqrt w(1+w)^{-(n-1)/2}$. Inserting the explicit $c_s$ of (eq:cs) (for example $|c_1|=2n+1$ for (b) with $k=1$, and $|c_1|=2$ at $m=2$, $|c_2|=2n-3$ at $m=1$ for (f) with $k=3$) and maximizing over $n\ge17$ gives $|S_{\mathrm{err}}|/A_3\le0.948$ (type W) and $\le0.519$ (type L). Each crossing $\Theta_A=q\pi$ with $q\ge q_0$ gives the sign $(-1)^q$; since $\Theta_A(\infty)=(2-\varepsilon_3)\pi/6-\frac\pi2\mathbf 1_L<q_0\pi$ and $\Theta_A(0^+)=(n+1-\mathbf 1_L)\pi/2$, these are the crossings $q_0\le q<(n+1-\mathbf 1_L)/2$. For type L the missing sign $(-1)^1$ comes from $\eta\to\infty$, where $\mathcal S^{(L)}\sim-P(1)e^{-3\eta/2}<0$ because $P(0)=0$. When $(n+1-\mathbf 1_L)/2$ is an integer (type W with $n$ odd, type L with $n$ even) the last sign comes from $(-1)^{\Dneg+1}\cos\Theta_A\to1$ as $\eta\to0^+$, as in the proof of Theorem~(thm:large). In every case this gives $\Dneg+1$ alternating signs. The cases $n\le16$ are covered by Proposition~(prop:base).

The finite-pole coefficients $c_s$ in (eq:cs) grow very large once $k\asymp n/\ln n$ (for $n=300$, $k=100$ one already has $\max_s|c_s|>10^{100}$), so for large $k$ we use a second exact representation. Expanding $P_{n,k}(\ell)$ as a polynomial in $\ell$ (or $\ell+\frac12$) of degree $n$ and applying $(-d/d\eta)^m$ to the Mittag-Leffler expansions of $\sum(-1)^\ell e^{-\ell\eta}$ over the poles $\gamma_r=\eta-(2r+1)\pi i$ gives
\begin{equation}
\frac{\mathcal S_{n,k}(\eta)}{2^nn!}=2\Re\Bigl(\omega\,\gamma_0^{-(n+1)}Q_{n,k}(\gamma_0^2)+\sum_{r\ge1}\omega_r\gamma_r^{-(n+1)}Q_{n,k}(\gamma_r^2)\Bigr)+(\text{explicit constant term}),
\end{equation}
where $Q_{n,k}(w)=\sum_{j\le(n-1)/2}\hat q_jw^j$ has coefficients $\hat q_j\propto d(n,n-2j)\,[x^k]\bigl((1-x)^jP_{n-2j}(x)\bigr)$ (with the appropriate base polynomial and $e(n,\cdot)$ for (b)). The constant term vanishes except for (b), (f) with $n$ even, where Wallis's inequality bounds it. By Proposition~(prop:duality), $Q^{(d)}_{n,k}\equiv Q^{(a)}_{n,k}$, so six families remain. The phase of the dominant pole is
\[
\Phi_B(\eta)=(n+1)\arctan(\pi/\eta)-\tfrac\pi2\mathbf 1_L+\Arg Q_{n,k}(\gamma_0(\eta)^2),
\]
and wherever $\Re Q_{n,k}(\gamma_0^2)>\mathrm{sub}(\eta)$, the explicit majorant of the $r\ge1$ poles and the constant term, the sign of $\mathcal S_{n,k}$ at $\Phi_B=q\pi$ is $(-1)^q$.

## The large-$n$ regime

Fix $n\ge300$, write $c=1$ for families (a)--(d) and $c=2$ for (e)--(g), and set $K_A=\lceil0.65\,cn/\ln n\rceil$, $k_B=\lceil0.60\,cn/\ln n\rceil$. Every $k$ satisfies $k\le K_A$ or $k\ge k_B$.

**Proposition (Dual regime A; certified).** 
For $n\ge300$, $d\ge4$, $k\le K_A$ and $0<\eta\le\eta_A(n,d)$, one has $|S_{\mathrm{err}}(\eta)|\le0.9597\,A_d(\eta)$. Here $\eta_A(n,d)=\min(\eta^{(q_*)},2.5\sqrt n)$, $\eta^{(q)}$ is the solution of $\Theta_A=q\pi$, and $q_*=2$ for $d\le13$, $q_*=\min(\lfloor d/5\rfloor+1,\lfloor0.4\sqrt n\rfloor)$ for $d\ge14$.

The proof bounds the $c_s$ coefficientwise by two universal generating functions, $(1+\mu)^4(1+\mu^2)^n(1-\mu^2)^{-(n-d)}$ for type W and $(1+\mu)^2(1+\mu^2)^{n+1}(1-\mu^2)^{-(n+1-d)}$ for type L. It controls the poles $r\ge1$ of each term against $r=0$ through $\sin^2b_{m,r}-\sin^2b_{m,0}\ge4r^2/m^2$, and the lower-order terms $m<d$ through the monotonicity of $m\mapsto|H_n(z_{m,0})|$ (an explicit log-derivative bound). This closes symbolically for $d\ge7\ln n$ and for $n$ beyond $5\cdot10^5$. The remaining compact region $\{300\le n\le5\cdot10^5,\ 6\le d<7\ln n\}$ is covered by $38{,}006$ interval-arithmetic boxes in $(\ln n,d,\eta/d)$.

**Proposition (Dual regime B; certified).** 
For $n\ge300$, $k_B\le k\le k_{\max}$ and $0\le\eta\le2\sqrt n$, one has $\Re Q_{n,k}(\gamma_0(\eta)^2)>0$ and $\mathrm{sub}(\eta)\le0.4295\,\Re Q_{n,k}(\gamma_0(\eta)^2)$.

Three hand-proved inputs drive this. First, the Taylor coefficients of $\log(\operatorname{atanh}\sqrt w/\sqrt w)=\sum c_iw^i$ satisfy $\frac5{12}(\frac45)^i\le ic_i\le\frac13$. A keyhole contour around $[1,\infty)$ gives $c_i=\int_0^1\theta(x)x^{i-1}dx$ with $\theta(x)=\frac1\pi\arctan\frac{\pi}{2\operatorname{atanh}\sqrt x}$ decreasing, whence $ic_i=\int_0^1\theta(u^{1/i})\,du$ is decreasing; the lower bound is checked directly for $i\le8$ and follows from $\theta(35/36)>1/6$ for $i\ge9$. This sandwiches the weights $d(n,n-2j)$ and $e(n,n-2j)$ between explicit rational functions of $1/n$. Second, a Poisson--binomial variable $X$ of variance $y$ satisfies $\max_j\Pr(X=j)\le\frac1\pi\int_0^\pi e^{-y(1-\cos t)}dt$ (from $|1-p+pe^{it}|^2\le e^{-2p(1-p)(1-\cos t)}$), and at an integer mean $k$ a matching Fourier lower bound holds. Third, the Mittag-Leffler pole expansions of the base polynomials \cite[Theorem~IV.10]{FS} give their coefficients through a tilted saddle. Top slices ($k\ge k_{\max}-4$ for (a)--(c), $k\ge k_{\max}-6$ for (e)--(g)), a mesoscopic band ($n>e^{20}$, closed form) and a macroscopic band ($2{,}448$ two-dimensional boxes) then cover the regime.

\noindent**Primal sign alternation.** At large $\eta$ we compare a single term of $\mathcal S_{n,k}$ with all others. By (eq:transform) and Proposition~(prop:duality), $P_{n,k}(m)=\Pr(Y_m=k')\cdot F_{e_m,n}(e^u)e^{-k'u}$ for the Poisson--binomial $Y_m$ tilted at any $u$. At $\eta=\eta_m$ the same-parity neighbours have the sign of the $m$-th term, so $(-1)^m\mathcal S_{n,k}(\eta_m)>0$ follows from
\begin{equation}
\sum_{j\ \mathrm{odd}}\frac{P_{n,k}(m-j)e^{j\eta_m}+P_{n,k}(m+j)e^{-j\eta_m}}{P_{n,k}(m)}<1.
\end{equation}
The new elementary input here is a sharp anti-concentration bound.

**Lemma.** 
If $Y$ is integer-valued with integer mean $\mu$ and variance $s>0$, then $\max_j\Pr(Y=j)\ge(12s+1)^{-1/2}$.

**Proof.** 
Let $M=\max_jp_j$, $x=1/M$, and choose an integer $L\ge0$ with $2L+1\le x<2L+3$. Then $((j-\mu)^2-(L+1)^2)(p_j-M\mathbf 1_{|j-\mu|\le L})\ge0$ for all $j$. Summing over $j$ gives $s\ge(L+1)^2-\frac{(L+1)(2L+1)(2L+3)}{3x}$. The function $h(x)=x^2-12(L+1)^2+4(L+1)(2L+1)(2L+3)/x$ is convex with $h(2L+1)=h(2L+3)=1$, so $h\le1$ on the interval, i.e.\ $12s\ge x^2-1$.

Combined with Darroch's theorem that a Poisson--binomial law with integer mean has its mode at the mean \cite{Dar}, this bounds the denominator of (eq:oddsum). The numerators are controlled by Legendre duality for the dominant spectral rate $f(e;u)=\log\lambda_0$: the envelope theorem gives $\partial_eg(e;\alpha)=2w_0/(e\sinh2w_0)>0$ for the dual rate $g(e;\alpha)$, and a Bregman-divergence lower bound turns this into geometric decay of the neighbours. This yields:

**Proposition (Primal points; certified).** 
Let $n\ge300$ and $d\ge4$. There are $M_0=M_0(n,k)\ge1$ and points $\eta_1>\dots>\eta_{M_0}>0$ with $(-1)^m\mathcal S_{n,k}(\eta_m)>0$. Here $M_0=1$ if $d\le13$; for $d\ge14$, $M_0\ge2$ is defined by an explicit Bregman inequality with constant $1.56$, and the sum (eq:oddsum) is at most $0.9893$. For the two top slices $k'\in\{D-1,D\}$, $\eta_m$ is a chord slope of $\log P_{n,k}$, and (eq:oddsum) is at most $0.9677$ by discrete concavity of $\log\cot(\pi/2e)$. Whenever $k\ge k_B$ one has $\eta_{M_0}\le1.995\sqrt n$ (and $\eta_{M_0}\le1.436\sqrt n$ for the two top slices), and the phase seam satisfies $\frac{n+1}\pi\arctan\frac\pi{\eta_{M_0}}-\frac12\mathbf 1_L<M_0+\frac12$.

**Theorem.** 
Theorem~(thm:main) holds for every $n\ge300$.

**Proof.** 
Slices with $d\le3$ are covered by Proposition~(prop:small); let $d\ge4$, and let $\Phi$ be $\Theta_A$ if $k\le K_A$ and $\Phi_B$ otherwise. Proposition~(prop:primal) supplies $M_0$ alternating signs at $\eta_1>\dots>\eta_{M_0}$.

*Regime A.* For $4\le d\le13$ and all $n\ge300$ a certified evaluation gives $\Theta_A(2.5\sqrt n)\le1.7136\pi<2\pi$, so the dual bound of Proposition~(prop:A) holds on all of $(0,\eta^{(2)}]$, and $\eta_1$ may be taken beyond $\eta^{(2)}$. For $d\ge14$, $\sinh(\eta_{M_0}/d)>2(n+1)/(de_{M_0})$ (from $\theta<\frac e2\sinh2w_0$) gives $\Theta_A(\eta_{M_0})<(M_0+\frac1d)\pi$. The exact identity $(n+1)D_H\bigl(\frac a{n+1},\frac b{n+1}\bigr)=\int_b^a\frac{a-s}{s\sqrt{1+s^2/(n+1)^2}}\,ds$ for the Bregman divergence has an integrand increasing in $n$. A certified check shows $M_0+1\ge q_*$ and $\Theta_A(2.5\sqrt n)<(M_0+1)\pi$. The check combines every integer pair $(n,d)$ with $300\le n\le2000$, monotonicity in $n$ from $n=2000$ for $14\le d\le59$, and a ball-arithmetic envelope in $d/\sqrt n$ for $n\ge2000$, $d\ge60$. Hence $\eta^{(M_0+1)}\le\eta_A<\eta_{M_0}$.

*Regime B.* By Proposition~(prop:B) the dual bound holds on $[0,2\sqrt n]\supset[0,\eta_{M_0}]$. Since $Q_{n,k}(-\pi^2)>0$ and $\Re Q>0$ throughout, $|\Arg Q|<\pi/2$, so the seam inequality of Proposition~(prop:primal) gives $\Phi_B(\eta_{M_0})<(M_0+1)\pi$.

*Counting.* In both regimes $\Phi$ is continuous on $(0,\eta_{M_0}]$ with $\Phi(\eta_{M_0})<(M_0+1)\pi$ and $\Phi(0^+)/\pi=(n+1-\mathbf 1_L)/2$, which equals $\Dneg+1$ or $\Dneg+\frac32$ according to type and the parity of $n$. The intermediate value theorem gives points $\xi_q<\eta_{M_0}$ with $\Phi(\xi_q)=q\pi$ for $M_0<q\le\Dneg+1$ in the second case, and for $M_0<q\le\Dneg$ in the first. In the first case, $(-1)^{\Dneg+1}\cos\Phi\to1>0.9597$ as $\eta\to0^+$, which supplies one more sign. Altogether $\mathcal S_{n,k}$ alternates in sign at $\Dneg+1$ decreasing points, so $R_{n,k}$ has $\Dneg$ distinct negative roots. By Section~(sec:setup) this accounts for every root of $f_{n,k}$ (together with $t=0$ for type W, and for type L with $R_{n,k}(0)=0$).

## Small $n$ and the trust boundary

**Proposition (Base range; exact certificate).** 
Theorem~(thm:main) holds for $1\le n\le299$.

**Proof.** 
For $n\le299$ all $\sum_n(5n+2)=224{,}848$ slices are generated in exact integer arithmetic from second-order recurrences in $n$ that follow from the exponential generating functions in \cite[Theorems~3.5, 4.5, 4.8]{GZ}, e.g.
\[
nP_n^{(\pk,\ipk)}=(n-2)(1-s)(1-t)P_{n-2}^{(\pk,\ipk)}+\mathcal A_{t,n-1}\mathcal A_{s,n-1}P_{n-1}^{(\pk,\ipk)},\qquad \mathcal A_{x,m}=2x(1-x)\partial_x+(m+1)x.
\]
These are cross-checked against brute-force enumeration of $\mathfrak S_n$ for $n\le9$, against (eq:GZ) at sampled $n$ up to $299$, and against $\sum_kf_{n,k}(1)=n!$. Of these slices, $298$ are the zero slices (g) with $k=n$. For each nonzero slice, after removing a possible factor $t$, the remaining $q\in\mathbb Z_{\ge0}[t]$ of degree $\delta\ge2$ is certified by $\delta-1$ dyadic rationals $x_0<\dots<x_{\delta-2}<0$ with $(-1)^{\delta-1-i}q(x_i)>0$ in exact arithmetic. Together with $q(0)>0$ and the sign at $-\infty$, these give $\delta$ distinct negative roots.

Theorem~(thm:main) follows from Propositions~(prop:small) and (prop:base) and Theorem~(thm:large).

\noindent**Trust separation.**
*(A) Hand-proved:* the reductions of Section~(sec:setup), Proposition~(prop:duality), Lemma~(lem:herglotz) and Theorem~(thm:signedRR), the exact representations of Theorem~(thm:finitepole) and (eq:formI), the slices with $d\le2$, the log-atanh sandwich, the Fourier point-mass bounds, Lemma~(lem:anticonc), and the root-counting logic of Theorem~(thm:large) (granted the certified inequalities it invokes). Imported results: \cite{GZ}, Stembridge--Petersen enriched $P$-partitions \cite{Ste,Pet}, the birun--Eulerian relation \cite{MW}, Darroch's mode theorem \cite{Dar}, and the Mittag-Leffler pole expansion \cite{FS}.
*(B) Hand-checkable witnesses:* the elementary $d=3$ term bounds in $w$ stated in Proposition~(prop:small), and the closed-form Top-2 phase seam $\frac{B(6)}{2\sqrt{0.37}\sqrt{301}}(1-B(6)/301)^{-1}\le0.396<\frac12$ with $B(6)\le8.132$.
*(C) Machine certificates:* the maxima $0.948$ and $0.519$ of those $d=3$ bounds over $n\ge17$; in Regime A of Theorem~(thm:large), the bound $\Theta_A(2.5\sqrt n)\le1.7136\pi$ for $4\le d\le13$ and the seam check $M_0+1\ge q_*$ (integer check for $n\le2000$, monotonicity, and an Arb envelope); and the numerical constants of Propositions~(prop:A), (prop:B) and (prop:primal), certified by ball arithmetic over explicit finite box covers (about $66{,}000$ interval and box evaluations in total, including the $38{,}006$ boxes of regime A, the $2{,}448$ macroscopic boxes of regime B, and $13{,}778$ curvature boxes for the Legendre-dual rate), together with the exact integer certificate of Proposition~(prop:base) ($21{,}863{,}226$ exact evaluations). No sampling is used anywhere; each certificate covers its parameter region completely. The scripts that reproduce all certificates are in the companion archive.

## Verification and Acknowledgments

The language models Claude Opus 5.5 and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. Standalone verification scripts are archived at <https://doi.org/10.5281/zenodo.25203430>.

## References

- **[Dar]** J. N. Darroch,
*On the distribution of the number of successes in independent trials*,
Ann. Math. Statist. **35** (1964), 1317--1321.

- **[FS]** P. Flajolet and R. Sedgewick,
*Analytic Combinatorics*,
Cambridge University Press, 2009.

- **[GZ]** I. M. Gessel and Y. Zhuang,
*Two-sided permutation statistics via symmetric functions*,
Forum Math. Sigma **12** (2024), e93.
arXiv:2306.15785.

- **[MW]** S.-M. Ma and Y. Wang,
*$q$-Eulerian polynomials and polynomials with only real zeros*,
Electron. J. Combin. **15** (2008), \#R17.

- **[Pet]** T. K. Petersen,
*Enriched $P$-partitions and peak algebras*,
Adv. Math. **209** (2007), no.~2, 561--610.

- **[Ste]** J. R. Stembridge,
*Enriched $P$-partitions*,
Trans. Amer. Math. Soc. **349** (1997), no.~2, 763--788.

---
title: "Sharp Discrete L-infinity-L1-H1 Gagliardo-Nirenberg Inequality and Homogeneous Additive Support-Switching Cascade"
description: "We determine exact sharp constants and free-boundary parabola extremizers for the discrete L-infinity, l1, and H1 additive and multiplicative Gagliardo-Nirenberg inequalities on finite chains with a left Dirichlet zero, proving lattice freezing above beta = 2/3, a universal beta = 1 constant 8*sqrt(10)/25, and Kronecker-delta collapse at beta_1."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Discrete Gagliardo-Nirenberg support-switching cascade"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** On the finite lattice $\{0, 1, \dots, N\}$ ($N \ge 1$) with left Dirichlet condition $u_0 = 0$, we establish the exact sharp constants for both the scale-invariant additive inequality $\|u\|_\infty^2 \le C_N^{\mathrm{add}}(\lambda)\bigl(E(u) + \lambda \|u\|_\infty \|u\|_1\bigr)$ ($\lambda \ge 0$) and the multiplicative discrete Gagliardo-Nirenberg inequality $\|u\|_\infty^2 \le C_N(\beta)\|u\|_1^\beta E(u)^{1 - \beta/2}$ ($\beta \in (0, 2)$), where $E(u) = \sum_{k=1}^N (u_k - u_{k-1})^2$. In the additive problem, as $\lambda$ rises across the rational thresholds $\lambda_s = 4/(s(s+1))$, the unique extremizer (up to nonzero scalar) is a compactly supported discrete free-boundary parabola on $\{N - s + 1, \dots, N\}$ whose active support integer $s$ steps down from $N$ to $1$ while the extremal profile and constant vary continuously across every switch. In the multiplicative problem, the continuum scaling exponent $\beta = 2/3$ separates two regimes: for $0 < \beta \le 2/3$, full support $s = N$ is forced with unique extremizer and $C_N(2/3)$ rises strictly toward the half-line Nagy constant $(9/4)^{2/3}$; for $\beta > 2/3$, the lattice stabilizes the optimal value at an $N$-independent finite support bound $s_0(\beta)$, with support transitions occurring via first-order coexistence jumps at isolated exponents. At $\beta = 1$, we prove the universal bound $625 \|u\|_\infty^4 \le 640 \|u\|_1^2 E(u)$ for every $N \ge 2$, uniquely attained by $(0, \dots, 0, 1/4, 1)$, and locate the terminal collapse $\beta_1 \approx 1.028016306521174$ above which the Kronecker delta is uniquely optimal with $C_N(\beta) = 1$. The six core results covering the additive cascade, universal $\beta = 1$ theorem, and barrier $B_s < 1$ ($s \ge 3$) are formalized without `sorry` in `DiscreteGN` in Lean 4.

**Keywords.** Discrete Gagliardo-Nirenberg inequality; sharp constants; free-boundary problem; support-switching cascade; lattice freezing; discrete Sobolev interpolation.

**MSC 2020.** 26D10 (primary); 39A12, 46E35, 49K21 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837475](https://doi.org/10.5281/zenodo.25837475). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Setting and main results {#sec.results}

Let $N \ge 1$ be an integer, and consider real sequences $u = (u_0, u_1, \dots, u_N) \in \mathbb{R}^{N+1}$ satisfying the left Dirichlet boundary condition $u_0 = 0$ with a free right endpoint $u_N$. We equip this space with the discrete Dirichlet energy, discrete $\ell^1$ norm (abbreviated $L(u) := \|u\|_1$), and discrete $\ell^\infty$ norm:
$$E(u) := \sum_{k=1}^N (u_k - u_{k-1})^2, \qquad L(u) = \|u\|_1 := \sum_{k=1}^N |u_k|, \qquad \|u\|_\infty := \max_{1 \le k \le N} |u_k|. \tag{1}$$
Because $u_0 = 0$ while $u_N$ is unconstrained, any nonzero sequence satisfies $E(u) > 0$ and $\|u\|_1 \ge \|u\|_\infty > 0$.

Our first theorem solves the homogeneous, scale-invariant additive interpolation problem for every penalty parameter $\lambda \ge 0$. Notice that multiplying $u$ by a nonzero scalar scales $\|u\|_\infty^2$, $E(u)$, and $\|u\|_\infty \|u\|_1$ quadratically; omitting the factor $\|u\|_\infty$ in the penalty term would break homogeneity and collapse the unrestricted sharp constant to $N$ for every $\lambda \ge 0$.

```{=latex}
\begin{theorem}[Homogeneous additive support-switching cascade]\label{thm:additive}
```

Let $N \ge 1$ and $\lambda \ge 0$. Define the switching thresholds $\lambda_0 := +\infty$, $\lambda_N := 0$, and
$$\lambda_s := \frac{4}{s(s + 1)} \qquad (1 \le s \le N - 1). \tag{2}$$
Let $s \in \{1, \dots, N\}$ be an active support integer satisfying $\lambda \in [\lambda_s, \lambda_{s-1}]$. Then for every $u \in \mathbb{R}^{N+1}$ with $u_0 = 0$,
$$\|u\|_\infty^2 \le C_N^{\mathrm{add}}(\lambda) \left( E(u) + \lambda \|u\|_\infty \|u\|_1 \right), \tag{3}$$
where the sharp constant is the exact rational function
$$\frac{1}{C_N^{\mathrm{add}}(\lambda)} = \frac{1}{s} + \frac{\lambda(s + 1)}{2} - \frac{\lambda^2 s(s^2 - 1)}{48}. \tag{4}$$
Up to multiplication by a nonzero real scalar, the unique extremizer of (3) is the discrete free-boundary parabola supported on the last $s$ sites $\{N - s + 1, \dots, N\}$:
$$v_k = 0 \quad (0 \le k \le N - s), \qquad v_{N - s + j} = \frac{j}{s} - \frac{\lambda}{4} j(s - j) \quad (0 \le j \le s). \tag{5}$$
At every threshold $\lambda = \lambda_s$ ($1 \le s \le N - 1$), the $s$-site and $(s+1)$-site formulas in (4) and (5) coincide seamlessly, with $v_{N - s} = 0$ touching zero cleanly.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.additive
label: PROVED
-->

As $\lambda$ decreases toward $0$, the active support expands one site at a time: for $N \ge 2$, strict support $s \in \{2, \dots, N\}$ corresponds to the half-open interval $\lambda \in [\lambda_s, \lambda_{s-1})$, with full support $s = N$ on $[0, \lambda_{N-1}) = [0, 4/(N(N-1)))$ (recovering $\|u\|_\infty^2 \le N E(u)$ at $\lambda = 0$ with linear ramp $v_k = k/N$), while for $\lambda \ge 2$ the extremizer collapses to $(0, \dots, 0, 1)$ with $C_N^{\mathrm{add}}(\lambda) = 1/(1 + \lambda)$. For $N = 1$, $s = 1$ holds for all $\lambda \ge 0$ with $C_1^{\mathrm{add}}(\lambda) = 1/(1+\lambda)$ and equality for every $u$.

Our second theorem resolves the sharp multiplicative discrete Gagliardo-Nirenberg interpolation inequality across $\beta \in (0, 2)$.

```{=latex}
\begin{theorem}[Multiplicative discrete Gagliardo-Nirenberg dichotomy and collapse]\label{thm:multiplicative}
```

For $N \ge 1$ and $\beta \in (0, 2)$, let $C_N(\beta)$ be the smallest constant such that
$$\|u\|_\infty^2 \le C_N(\beta) \|u\|_1^\beta E(u)^{1 - \beta/2} \tag{6}$$
holds for all $u \in \mathbb{R}^{N+1}$ with $u_0 = 0$. Define the rational stationarity function
$$B_s(t) := \frac{2t \left(1 - \frac{s - 1}{3(s + 1)} t\right)}{1 + t} \qquad (s \ge 2,\ t \ge 0). \tag{7}$$
Every extremizer of (6) is, up to nonzero scaling, a free-boundary parabola (5) for some $s \in \{1, \dots, N\}$ and $\lambda = 4c \in [\lambda_s, \lambda_{s-1}]$, and the following regime structure holds:

1. **Full-support continuum regime ($0 < \beta \le 2/3$).** For every $N \ge 2$, the extremizer is unique up to nonzero scaling, has full support $s = N$ with $v_1 > 0$, and $C_N(\beta)$ increases strictly with $N$. For $0 < \beta < 2/3$, $C_N(\beta) = \Theta(N^{1 - 3\beta/2})$ diverges as $N \to \infty$; at the continuum scaling exponent $\beta = 2/3$, $C_N(2/3)$ converges strictly from below to the half-line Nagy constant $(9/4)^{2/3} = (3/2)^{4/3}$.
2. **Lattice-freezing regime ($2/3 < \beta < 2$).** Since $\max_{t \ge 0} B_s(t) = 2\bigl(\sqrt{1 + a_s} - \sqrt{a_s}\bigr)^2$ with $a_s = (s-1)/(3(s+1))$ decreases strictly to $2/3$ as $s \to \infty$, there exists a finite integer $s_0(\beta)$ independent of $N$ such that $C_N(\beta) = C_{s_0(\beta)}(\beta)$ and every extremizer has support length $s \le s_0(\beta)$ for all $N \ge s_0(\beta)$. When $N \ge 2$, transitions between competing support branches can exhibit first-order coexistence of two distinct extremizers (for instance between $s = 3$ and $s = 2$ at $\beta_{3,2} \approx 0.8989275$). For $N = 1$, $C_1(\beta) = 1$ for every $\beta \in (0, 2)$ with every nonzero vector extremal.
3. **Universal $\beta = 1$ law.** For every $N \ge 2$ and every $u \in \mathbb{R}^{N+1}$ with $u_0 = 0$,
   $$\|u\|_\infty^2 \le \frac{8\sqrt{10}}{25} \|u\|_1 E(u)^{1/2} \quad \Longleftrightarrow \quad 625 \|u\|_\infty^4 \le 640 \|u\|_1^2 E(u), \tag{8}$$
   with equality for nonzero $u$ if and only if $u$ is a nonzero scalar multiple of the two-site profile $(0, \dots, 0, 1/4, 1)$. For $N = 1$, $C_1(1) = 1$ with equality for every $u$.
4. **Kronecker-delta collapse ($\beta \ge \beta_1$).** For $\beta \ge 1$ and $N \ge 2$, only $s \in \{1, 2\}$ can optimize (6). Let $\beta_1 \in (1, \frac{2}{9}(\sqrt{10}-1)^2)$ be the unique root of
   $$\left(\frac{3}{2} - c_-(\beta)\right)^\beta \left(\frac{1}{2} + 2 c_-(\beta)^2\right)^{1 - \beta/2} = 1, \qquad c_-(\beta) := \frac{6 - 3\beta - \sqrt{9\beta^2 - 44\beta + 36}}{8}, \tag{9}$$
   numerically $\beta_1 \approx 1.028016306521174$ with $c_-(\beta_1) \approx 0.298510902952962$. For every $N \ge 2$ and $\beta \in [1, \beta_1)$, the unique extremizer has $s = 2$ and $c = c_-(\beta)$ with $C_N(\beta) > 1$. At $\beta = \beta_1$ ($N \ge 2$), $C_N(\beta_1) = 1$ with exact two-point coexistence between $s = 2$ and $s = 1$. For every $\beta > \beta_1$ and $N \ge 2$, $C_N(\beta) = 1$ and the unique extremizer is the single-site Kronecker delta $(0, \dots, 0, 1)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.multiplicative
label: PROVED
-->

Unlike the additive cascade (3), where at each threshold $\lambda_s$ the extremal profile $v$ varies continuously (with $v_{N-s}$ reaching zero cleanly via a slope kink from $-s/4$ to $0$) as the integer support drops by $1$, the concavity and eventual downturn of $B_s(t)$ near its right endpoint cause support transitions in (6) (such as between $s = 3$ and $s = 2$ at $\beta_{3,2} \approx 0.8989275$, and the terminal transition at $\beta_1$) to occur by first-order coexistence jumps in $(s, c)$ while the optimal constant $C_N(\beta)$ stays continuous.

## Comparison with earlier work {#sec.related}

Continuous Gagliardo-Nirenberg interpolation inequalities were introduced independently by Gagliardo [Gag59] and Nirenberg [Nir59], extending one-dimensional integral inequalities of Sz.-Nagy [Szo41]. In dimension one on $\mathbb{R}$, Sz.-Nagy proved the sharp $L^\infty$-$L^1$-$H^1$ bound $\|u\|_\infty^2 \le (3/4)^{4/3} \|u\|_1^{2/3} \|u'\|_2^{4/3}$, attained by the compactly supported parabola $(1 - |x|)_+^2$; on the half-line $[0, \infty)$ with a single-sided profile $(1 - x)_+^2$ (or $u(0) = 0$ on $[0, 1]$ with a free right endpoint), dropping the symmetric tail multiplies the constant by $2^{4/3}$, yielding $(3/2)^{4/3} = (9/4)^{2/3}$. Best constants and extremizers for continuous multi-dimensional Gagliardo-Nirenberg families were characterized via nonlinear diffusion and entropy methods by Del Pino and Dolbeault [DD02] and surveyed in [Dol21].

On discrete lattices, Ilyin, Laptev, and Zelik [ILZ15] derived sharp $L^\infty$-$L^2$-$H^1$ interpolation inequalities and discrete Lieb-Thirring bounds on $\mathbb{Z}^d$ using Green's function bounds with a squared $\ell^2$ penalty (which differs from $\|u\|_\infty \|u\|_1$ on nonconstant positive profiles) and periodic-function comparisons on $\mathbb{R}$, while Dutta [Dut26] formalized continuous one-dimensional $L^4$-$L^2$-$H^1$ Gagliardo-Nirenberg bounds in Lean 4. A literature search conducted on 2026-12-30 across arXiv, OpenAlex, Crossref, Zenodo, GitHub, Hexagon, and the Lean Zulip archive (through 2026-10-25) found no prior proof of the finite-chain one-sided $L^\infty$-$\ell^1$-$H^1$ additive support-switching cascade, the $\beta > 2/3$ lattice-freezing mechanism, the universal $8\sqrt{10}/25$ constant at $\beta = 1$, or the Kronecker collapse threshold $\beta_1$.

# Reduction to normalized monotone-endpoint profiles {#sec.reduction}

To isolate the geometry of extremizers, we first reduce arbitrary signed sequences $u \in \mathbb{R}^{N+1}$ with $u_0 = 0$ to nonnegative sequences attaining their maximum at $k = N$.

```{=latex}
\begin{lemma}[Modulus and first-peak truncation]\label{lem:reduction}
```

Let $N \ge 1$ and $u \in \mathbb{R}^{N+1}$ satisfy $u_0 = 0$ and $\|u\|_\infty = 1$. Let $m \in \{1, \dots, N\}$ be the smallest index such that $|u_m| = 1$, and define $\tilde u \in \mathbb{R}^{N+1}$ by prepending $N - m$ zeros to the truncated modulus profile:
$$\tilde u_k := \begin{cases} 0, & 0 \le k \le N - m, \\ |u_{k - (N - m)}|, & N - m < k \le N. \end{cases} \tag{10}$$
Then $\tilde u_0 = 0$, $0 \le \tilde u_k \le 1$ for all $k$, $\|\tilde u\|_\infty = \tilde u_N = 1$, $L(\tilde u) \le L(u)$, and $E(\tilde u) \le E(u)$. Furthermore:

1. If $m < N$, then either $E(\tilde u) < E(u)$ strictly, or $|u_j| = 1$ for all $j \ge m$ and $L(\tilde u) \le L(u) - (N - m) < L(u)$ strictly.
2. If there exists $k \in \{1, \dots, m\}$ with $u_{k-1} u_k < 0$, then $E(\tilde u) < E(u)$ strictly.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.reduction
label: PROVED
-->

*Proof.* Clearly $\tilde u_0 = 0$, $0 \le \tilde u_k \le 1$, and $\tilde u_N = |u_m| = 1$. Since $\tilde u_k = 0$ for $k \le N - m$, shifting the sum gives $L(\tilde u) = \sum_{j=1}^m |u_j| \le \sum_{j=1}^N |u_j| = L(u)$, with equality if and only if $u_j = 0$ for all $j > m$. For the energy, the reverse triangle inequality $\bigl||a| - |b|\bigr| \le |a - b|$ yields
$$E(\tilde u) = \sum_{j=1}^m \bigl(|u_j| - |u_{j-1}|\bigr)^2 \le \sum_{j=1}^m (u_j - u_{j-1})^2 \le E(u), \tag{11}$$
since all discarded tail terms $(u_j - u_{j-1})^2$ ($j > m$) are nonnegative. If $m < N$, either $u_j = u_m$ for all $j > m$ (so $|u_j| = 1$ and $L(\tilde u) \le L(u) - (N - m) < L(u)$), or some $j > m$ has $u_j \ne u_{j-1}$ (so the discarded tail energy is strictly positive and $E(\tilde u) < E(u)$). Finally, if $u_{k-1} u_k < 0$ for some $1 \le k \le m$, then $\bigl||u_k| - |u_{k-1}|\bigr| = \bigl||u_k| - |u_{k-1}|\bigr| < |u_k| + |u_{k-1}| = |u_k - u_{k-1}|$, making the first inequality in (11) strict. $\square$

In both Theorem \ref{thm:additive} (for $\lambda > 0$, and also for $\lambda = 0$ because any early-peak profile $m < N$ satisfies $E(u) \ge E(\tilde u) \ge 1/m > 1/N$ directly and therefore cannot attain $C_N^{\mathrm{add}}(0) = N$) and Theorem \ref{thm:multiplicative} ($\beta \in (0, 2)$), Lemma \ref{lem:reduction} forces any extremizer normalized by $\|u\|_\infty = 1$ to attain its peak at $k = N$ (with $m = N$) and to satisfy $u_k u_{k-1} \ge 0$ for every $k = 1, \dots, N$. For every canonical minimizing profile $v$ (having $v_k > 0$ on $\{N - s + 1, \dots, N\}$ and $v_k = 0$ on $\{0, \dots, N - s\}$), no interior zero separates nonzero entries, so $|u_k| = v_k$ together with $u_k u_{k-1} \ge 0$ recovers a global sign $u = \pm v$.

# Proof of the homogeneous additive cascade {#sec.additive}

We rewrite the parameter as $c := \lambda / 4 \ge 0$ so that $\lambda = 4c$. Fix $N \ge 1$ and $s \in \{1, \dots, N\}$ with $\lambda \in [\lambda_s, \lambda_{s-1}]$, equivalently
$$c \ge \frac{1}{s(s+1)} \quad (\text{if } s < N), \qquad c \le \frac{1}{s(s-1)} \quad (\text{if } s > 1). \tag{12}$$
Let $v = v^{(N, s, \lambda)} \in \mathbb{R}^{N+1}$ be defined by (5).

```{=latex}
\begin{lemma}[Properties of the free-boundary parabola]\label{lem:parabola}
```

Under (12), the sequence $v$ defined by (5) satisfies $v_0 = 0$, $v_N = 1$, and $0 \le v_k \le v_{k+1} \le 1$ for all $0 \le k \le N - 1$, with strict positivity $v_k > 0$ for all $N - s + 2 \le k \le N$ (and also at $k = N - s + 1$ whenever $c < 1/(s(s-1))$ or $s = 1$). Its norms and energy are
$$L(v) = \frac{s + 1}{2} - \frac{\lambda}{24} s(s^2 - 1), \qquad E(v) = \frac{1}{s} + \frac{\lambda^2 s(s^2 - 1)}{48}, \tag{13}$$
so $E(v) + \lambda L(v)$ equals the right-hand side of (4). Moreover, at each switch $\lambda = \lambda_s$ ($1 \le s \le N - 1$), $v^{(N, s, \lambda_s)} = v^{(N, s+1, \lambda_s)}$ and the $s$-site and $(s+1)$-site formulas in (4) coincide.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.parabola
label: PROVED
-->

*Proof.* For $k \le N - s$, $v_k = 0$. For $1 \le j \le s$, write $v_{N-s+j} = j\bigl(1/s - c(s - j)\bigr)$. When $s = 1$, $j = 1$ gives $v_N = 1$. When $s \ge 2$, the upper bound in (12) gives $c(s - j) \le (s - j)/(s(s-1))$, so
$$v_{N-s+j} \ge \frac{j(j - 1)}{s(s - 1)} \ge 0, \tag{14}$$
which is strictly positive for $j \ge 2$ and also for $j = 1$ when $c < 1/(s(s-1))$. Since $c \ge 0$ and $j(s - j) \ge 0$, we have $v_{N-s+j} \le j/s \le 1$. Monotonicity follows from $v_{N-s+1} - v_{N-s} = v_{N-s+1} \ge 0$ and constant second difference $v_{N-s+j+1} - 2v_{N-s+j} + v_{N-s+j-1} = 2c \ge 0$.

Using the elementary sums $\sum_{j=1}^s j = s(s+1)/2$ and $\sum_{j=1}^s j(s - j) = s(s^2 - 1)/6$, direct summation yields $L(v) = (s+1)/2 - c s(s^2 - 1)/6$. For the energy, the steps on $N - s + j$ ($1 \le j \le s$) are $v_{N-s+j} - v_{N-s+j-1} = 1/s + c(2j - 1 - s)$. Squaring and summing over $j = 1, \dots, s$ cancels the linear cross-term because $\sum_{j=1}^s (2j - 1 - s) = 0$, giving
$$E(v) = \sum_{j=1}^s \left(\frac{1}{s} + c(2j - 1 - s)\right)^2 = \frac{1}{s} + c^2 \sum_{j=1}^s (2j - 1 - s)^2 = \frac{1}{s} + \frac{c^2 s(s^2 - 1)}{3}. \tag{15}$$
Substituting $c = \lambda/4$ yields (13), and summing $E(v) + \lambda L(v)$ reproduces (4). Finally, at $\lambda = 4/(s(s+1))$ ($c = 1/(s(s+1))$), the $(s+1)$-site parabola has $v^{(N, s+1, \lambda_s)}_{N - s} = \frac{1}{s+1} - \frac{s}{s(s+1)} = 0$, and for $1 \le j \le s$,
$$\frac{j+1}{s+1} - \frac{(j+1)(s-j)}{s(s+1)} = \frac{j+1}{s(s+1)}\bigl(s - (s - j)\bigr) = \frac{j(j+1)}{s(s+1)} = \frac{j}{s} - \frac{j(s-j)}{s(s+1)}, \tag{16}$$
so the two vectors and their values in (4) coincide identically. $\square$

The core of Theorem \ref{thm:additive} is an exact discrete sum-of-squares completion around $v$. Define the discrete negative Laplacian $(-\Delta v)_k := 2v_k - v_{k-1} - v_{k+1}$ and the dual complementarity multipliers $\mu_k := \lambda + 2(-\Delta v)_k$ for $1 \le k \le N - 1$.

```{=latex}
\begin{lemma}[Exact sum-of-squares completion]\label{lem:sos}
```

Under (12), let $v = v^{(N, s, \lambda)}$ and let $u \in \mathbb{R}^{N+1}$ satisfy $u_0 = 0$, $u_N = 1$, and $u_k \ge 0$ for all $k$. Then
$$\bigl(E(u) + \lambda L(u)\bigr) - \bigl(E(v) + \lambda L(v)\bigr) = E(u - v) + \sum_{k=1}^{N - s} \mu_k u_k \ge 0, \tag{17}$$
where $\mu_k = \lambda \ge 0$ for $1 \le k \le N - s - 1$ and $\mu_{N-s} = \frac{s+1}{2}(\lambda - \lambda_s) \ge 0$ (when $s < N$).

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.sos
label: PROVED
-->

*Proof.* Set $w := u - v$, so $w_0 = w_N = 0$. Expanding $E(v + w) - E(v)$ and summing by parts using $w_0 = w_N = 0$ gives
$$E(u) - E(v) = E(w) + 2 \sum_{k=1}^N (v_k - v_{k-1})(w_k - w_{k-1}) = E(w) + 2 \sum_{k=1}^{N-1} (-\Delta v)_k w_k. \tag{18}$$
Because $u_k \ge 0$, $v_k \ge 0$, and $u_N = v_N = 1$, we have $L(u) - L(v) = \sum_{k=1}^{N-1} w_k$. Adding $\lambda (L(u) - L(v))$ to (18) gives
$$\bigl(E(u) + \lambda L(u)\bigr) - \bigl(E(v) + \lambda L(v)\bigr) = E(w) + \sum_{k=1}^{N-1} \mu_k (u_k - v_k). \tag{19}$$
We evaluate $\mu_k$ on each region:
- On $N - s + 1 \le k \le N - 1$, $v$ is quadratic with constant second difference $v_{k+1} - 2v_k + v_{k-1} = 2c = \lambda/2$, so $(-\Delta v)_k = -\lambda/2$ and $\mu_k = 0$.
- For $1 \le k \le N - s - 1$ (if $s \le N - 2$), $v_{k-1} = v_k = v_{k+1} = 0$, so $(-\Delta v)_k = 0$ and $\mu_k = \lambda \ge 0$.
- At the entrance site $k = N - s$ (if $s \le N - 1$), $v_{N-s-1} = v_{N-s} = 0$ and $v_{N-s+1} = \frac{1}{s} - \frac{\lambda}{4}(s - 1)$, giving
  $$\mu_{N-s} = \lambda - 2 v_{N-s+1} = \lambda\left(1 + \frac{s - 1}{2}\right) - \frac{2}{s} = \frac{s + 1}{2}\left(\lambda - \frac{4}{s(s+1)}\right) \ge 0. \tag{20}$$

Since $v_k = 0$ for $k \le N - s$ and $\mu_k = 0$ for $k > N - s$, we have $\mu_k v_k = 0$ for every $k = 1, \dots, N - 1$, collapsing (19) to the exact identity (17). Since $E(u - v) \ge 0$, $\mu_k \ge 0$, and $u_k \ge 0$, the right-hand side is nonnegative. $\square$

*Proof of Theorem \ref{thm:additive}.* If $u = 0$, both sides of (3) vanish. Otherwise, scale $u$ so that $\|u\|_\infty = 1$, and pass to the truncated modulus profile $\tilde u$ of Lemma \ref{lem:reduction}. Applying Lemma \ref{lem:sos} to $\tilde u$ and using Lemma \ref{lem:parabola} gives
$$E(u) + \lambda \|u\|_\infty \|u\|_1 \ge E(\tilde u) + \lambda L(\tilde u) \ge E(v) + \lambda L(v) = \frac{1}{C_N^{\mathrm{add}}(\lambda)}, \tag{21}$$
which rearranges to (3), with equality achieved by $v$.

For uniqueness, suppose a sequence $u$ with $\|u\|_\infty = 1$ attains equality in (3). When $\lambda > 0$, Lemma \ref{lem:reduction} forces the first peak $m = N$ (otherwise either $E(\tilde u) < E(u)$ or $L(\tilde u) < L(u)$ strictly) and $u_k u_{k-1} \ge 0$ for $1 \le k \le N$. When $\lambda = 0$, any early peak $m < N$ gives $E(u) \ge E(\tilde u) \ge 1/m > 1/N$ strictly directly, so $m = N$ again for all $\lambda \ge 0$. Next, equality in (17) for $\tilde u$ forces $E(\tilde u - v) = 0$; since $\tilde u_0 - v_0 = 0$, this forces $\tilde u = v$, so $|u_k| = v_k$ for all $k$. Choosing the canonical representation $s \in \{1, \dots, N\}$ with $\lambda \in [\lambda_s, \lambda_{s-1})$ (or $s = 1$ when $\lambda \ge 2$), Lemma \ref{lem:parabola} guarantees $v_k > 0$ for all $N - s + 1 \le k \le N$ and $v_k = 0$ for $k \le N - s$. Hence $u$ has no interior zero separating nonzero entries, and $u_k u_{k-1} \ge 0$ forces $u = \pm v$. $\square$

To illustrate Theorem \ref{thm:additive} across active supports, Table \ref{tab:additive} records exact rational constants and support transitions for $N = 8$, and Figure \ref{fig:additive} displays the constant curve $C_8^{\mathrm{add}}(\lambda)$ alongside representative free-boundary profiles.

| $\lambda$ | Active $s$ | $1/C_8^{\mathrm{add}}(\lambda)$ | $C_8^{\mathrm{add}}(\lambda)$ | $v_1$ | Regime role |
|---:|:---:|---:|---:|---:|:---|
| $0$ | $8$ | $1/8$ | $8$ | $1/8$ | Unpenalized Cauchy-Schwarz |
| $1/10$ | $6$ | $227/480$ | $480/227$ | $0$ | Interior parabola ($s=6$) |
| $1/5$ | $4$ | $7/10$ | $10/7$ | $0$ | Exact switch $\lambda_4$ ($s=4, 5$) |
| $4/5$ | $2$ | $81/50$ | $50/81$ | $0$ | Two-site support ($s=2$) |
| $3$ | $1$ | $4$ | $1/4$ | $0$ | Kronecker delta ($s=1$) |

: Exact rational values of $1/C_8^{\mathrm{add}}(\lambda)$ and $C_8^{\mathrm{add}}(\lambda)$ across support regimes for $N = 8$. Notice the seamless agreement at the switching threshold $\lambda_4 = 1/5$.\label{tab:additive}

Figure \ref{fig:additive} plots the piecewise-rational constant $C_8^{\mathrm{add}}(\lambda)$ with its switching thresholds and four normalized extremizers on $\{0, \dots, 8\}$.

![Homogeneous additive support-switching cascade for $N=8$. Left: sharp constant $C_8^{\mathrm{add}}(\lambda)$ across shaded support regimes $s=1, 2, 3, 4$ and $s \ge 5$, with dashed vertical lines at the rational switches $\lambda_s = 4/(s(s+1))$. Right: normalized extremizers $v_k$ at $\lambda = 0.05$ ($s=8$), $\lambda = 0.20$ ($s=4$, switch from $s=5$ to $4$), $\lambda = 0.80$ ($s=2$), and $\lambda = 2.50$ ($s=1$).\label{fig:additive}](figures/fig1_additive_cascade.png){width=96%}

<!-- audio-description
Figure 1 has two side-by-side panels for chain length N = 8. Panel (a) plots the sharp additive constant C_8^{add}(lambda) from 8 at lambda = 0 monotonically down toward 0.3 as lambda goes to 2.5, across translucent shaded vertical bands for s >= 5, s = 4, s = 3, s = 2, and s = 1, with arrows marking the switch thresholds lambda_2 = 2/3 and lambda_1 = 2. Panel (b) plots the normalized extremizer profiles v_k on k = 0..8 for lambda = 0.05 (solid blue, positive from k=1), lambda = 0.20 (dashed green, positive from k=5), lambda = 0.80 (dash-dot amber, positive from k=7), and lambda = 2.50 (dotted orange, Kronecker spike at k=8).
-->

The monotone shrinkage of the active support in Figure \ref{fig:additive}(b) illustrates how each threshold $\lambda_s$ detaches one site from the active parabola while preserving exact continuity of the constant $C_N^{\mathrm{add}}(\lambda)$.

# Proof of the multiplicative Gagliardo-Nirenberg theorem {#sec.multiplicative}

We now turn to Theorem \ref{thm:multiplicative}. Note that the raw product $L(u)^\beta E(u)^{1 - \beta/2}$ over nonzero $u$ has infimum zero by scaling $u \to 0$; by homogeneity, maximizing $\|u\|_\infty^2 / \bigl(L(u)^\beta E(u)^{1 - \beta/2}\bigr)$ over $u \ne 0$ with $u_0 = 0$ (which is equivalent to normalizing $\|u\|_\infty = 1$ and passing to $\tilde u$ via Lemma \ref{lem:reduction}) reduces to minimizing
$$\Phi_\beta(u) := L(u)^\beta E(u)^{1 - \beta/2}$$
over the compact convex polytope $K_N := \{u \in [0, 1]^{N+1} : u_0 = 0,\, u_N = 1\}$. On $K_N$, we have $L(u) \ge 1$ and $E(u) \ge 1/N$, so $\Phi_\beta$ is continuous and strictly positive on $K_N$, guaranteeing that a global minimizer $u^* \in K_N$ exists and satisfies $C_N(\beta) = \Phi_\beta(u^*)^{-1}$.

## Variational reduction and the stationarity function $B_s(t)$ {#sec.variational}

The next lemma shows that every minimizer of $\Phi_\beta$ on $K_N$ solves an additive problem from Theorem \ref{thm:additive}.

```{=latex}
\begin{lemma}[Variational reduction to the additive cascade]\label{lem:variational}
```

Let $\beta \in (0, 2)$ and let $u^* \in K_N$ minimize $\Phi_\beta$ on $K_N$. Put $L_* := L(u^*)$, $E_* := E(u^*)$, and
$$\lambda_* := \frac{2\beta}{2 - \beta} \frac{E_*}{L_*} > 0. \tag{22}$$
Then for every $u \in K_N$,
$$E(u) + \lambda_* L(u) \ge E(u^*) + \lambda_* L(u^*) + E(u - u^*). \tag{23}$$
Consequently, $u^* = v^{(N, s, \lambda_*)}$ for the active support integer $s \in \{1, \dots, N\}$ determined by $\lambda_* \in [\lambda_s, \lambda_{s-1}]$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.variational
label: PROVED
-->

*Proof.* Fix any $u \in K_N$. Since $K_N$ is convex, $(1 - \varepsilon) u^* + \varepsilon u \in K_N$ for all $\varepsilon \in [0, 1]$. Put $w := u - u^*$ and write the bilinear Dirichlet form as $\langle u^*, w \rangle_E := \sum_{k=1}^N (u_k^* - u_{k-1}^*)(w_k - w_{k-1})$, noting the exact algebraic identity $2\langle u^*, w \rangle_E = E(u) - E(u^*) - E(w)$. Differentiating $\varepsilon \mapsto \log \Phi_\beta(u^* + \varepsilon w)$ at $\varepsilon = 0^+$ gives
$$0 \le \left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0^+} \Bigl(\beta \log L(u^* + \varepsilon w) + \Bigl(1 - \frac{\beta}{2}\Bigr) \log E(u^* + \varepsilon w)\Bigr) = \frac{\beta}{L_*}(L(u) - L_*) + \frac{2 - \beta}{2 E_*} \cdot 2\langle u^*, w \rangle_E.$$
Multiplying through by $\frac{2 E_*}{2 - \beta} > 0$ and substituting $2\langle u^*, w \rangle_E = E(u) - E_* - E(u - u^*)$ yields (23). Since $E(u - u^*) \ge 0$, $u^*$ minimizes $E(u) + \lambda_* L(u)$ over $K_N$, so Theorem \ref{thm:additive} forces $u^* = v^{(N, s, \lambda_*)}$. $\square$

Fix $s \in \{2, \dots, N\}$ and write $c = \lambda/4$, $D_s := s(s^2 - 1)/6 > 0$. Along the $s$-site parabola branch $v_{s, 4c}$ ($c \in [c_{\min}, c_{\max}]$, where $c_{\min} = 0$ if $s = N$ and $1/(s(s+1))$ otherwise, and $c_{\max} = 1/(s(s-1))$), Lemma \ref{lem:parabola} gives
$$L_s(c) = \frac{s + 1}{2} - D_s c, \qquad E_s(c) = \frac{1}{s} + 2 D_s c^2, \qquad L_s'(c) = -D_s, \qquad E_s'(c) = 4 D_s c. \tag{24}$$
Evaluating the logarithmic derivative of $\phi_{s, \beta}(c) := \Phi_\beta(v_{s, 4c}) = L_s(c)^\beta E_s(c)^{1 - \beta/2}$ yields
$$\frac{d}{dc} \log \phi_{s, \beta}(c) = -\frac{\beta D_s}{L_s(c)} + \frac{(2 - \beta) \cdot 2 D_s c}{E_s(c)} = \frac{D_s \bigl(E_s(c) + 2c L_s(c)\bigr)}{L_s(c) E_s(c)} \bigl( B_s(t) - \beta \bigr), \tag{25}$$
where $t := c s(s+1)$, $E_s(c) + 2c L_s(c) = \frac{1}{s} + c(s + 1) = \frac{1 + t}{s}$, and
$$B_s(t) := \frac{4c L_s(c)}{E_s(c) + 2c L_s(c)} = \frac{2t \left(1 - \frac{s - 1}{3(s + 1)} t\right)}{1 + t}. \tag{26}$$
Note that on $s = 1$, $v = (0, \dots, 0, 1)$ has $L_1 = 1$, $E_1 = 1$, and constant objective $\phi_{1, \beta} \equiv 1$ (derivative zero) across $c \ge 1/2$.

```{=latex}
\begin{lemma}[Structure of $B_s(t)$ and the dichotomy at $\beta = 2/3$]\label{lem:bs}
```

Set $a_s := \frac{s - 1}{3(s + 1)} \in (0, 1/3)$ for $s \ge 2$. Then:
1. $B_s(t)$ is strictly concave on $[0, \infty)$, with $B_s(0) = 0$, $B_s(1) = \frac{2}{3} + \frac{2}{3(s + 1)}$, and $B_s\bigl(\frac{s + 1}{s - 1}\bigr) = \frac{2}{3} + \frac{2}{3s}$.
2. $B_s(t)$ achieves its unique maximum on $[0, \infty)$ at $t_s^* = -1 + \sqrt{1 + 1/a_s} > 1$, with value
   $$\max_{t \ge 0} B_s(t) = 2\bigl(\sqrt{1 + a_s} - \sqrt{a_s}\bigr)^2. \tag{27}$$
   Since $a_s$ increases strictly toward $1/3$ as $s \to \infty$, $\max_{t \ge 0} B_s(t)$ decreases strictly toward $2/3$. In particular, for all $s \ge 3$ and all $t \ge 0$,
   $$B_s(t) \le \max_{t \ge 0} B_3(t) = \frac{8 - 2\sqrt{7}}{3} < 1. \tag{28}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.bs
label: PROVED
-->

*Proof.* Rewriting the numerator $t - a_s t^2 = -a_s(1 + t)^2 + (1 + 2a_s)(1 + t) - (1 + a_s)$ gives
$$B_s(t) = 2\left(-a_s (1 + t) + (1 + 2a_s) - \frac{1 + a_s}{1 + t}\right). \tag{29}$$
Differentiating twice gives $B_s''(t) = -4(1 + a_s)/(1 + t)^3 < 0$ for all $t \ge 0$. Direct substitution yields $B_s(0) = 0$, $B_s(1) = 1 - a_s = \frac{2}{3} + \frac{2}{3(s+1)}$, and $B_s\bigl(\frac{s+1}{s-1}\bigr) = \frac{2\frac{s+1}{s-1}\cdot \frac{2}{3}}{\frac{2s}{s-1}} = \frac{2}{3} + \frac{2}{3s}$. Setting $B_s'(t) = 2\bigl(-a_s + (1 + a_s)/(1 + t)^2\bigr) = 0$ gives $1 + t_s^* = \sqrt{(1 + a_s)/a_s} > 2$ (as $a_s < 1/3$), and plugging into (29) yields (27). Because $a \mapsto (\sqrt{1 + a} - \sqrt{a})^2$ has derivative $-(\sqrt{1 + a} - \sqrt{a})^2 / \sqrt{a(1 + a)} < 0$ and $a_s$ increases strictly toward $1/3$, $\max B_s$ decreases strictly toward $2(\sqrt{4/3} - \sqrt{1/3})^2 = 2/3$. At $s = 3$, $a_3 = 1/6$ gives $\frac{2}{6}(\sqrt{7} - 1)^2 = \frac{8 - 2\sqrt{7}}{3} \approx 0.902832 < 1$. $\square$

*Proof of Parts 1 and 2 of Theorem \ref{thm:multiplicative}.* By Lemma \ref{lem:variational}, any minimizer of $\Phi_\beta$ on $K_N$ lies on the parabola cascade $v_{N, s, 4c}$. Notice that at every switch $c = 1/(s(s+1))$, both $L$ and $E$ are continuous across $s$ and $s+1$.

**Part 1 ($0 < \beta \le 2/3$, $N \ge 2$).** By Lemma \ref{lem:bs}(1) and concavity, for every $2 \le s \le N - 1$ and $t \in [1, \frac{s+1}{s-1}]$ we have $B_s(t) \ge \min\bigl(B_s(1), B_s(\frac{s+1}{s-1})\bigr) = \frac{2}{3} + \frac{2}{3(s+1)} > \frac{2}{3} \ge \beta$ strictly, while on $s = 1$ the objective is constant at $1$. By (25), $\phi_{s, \beta}$ increases strictly along every branch $s \in \{2, \dots, N - 1\}$ up to the $s = 1$ plateau value $1$. On the full-support branch $s = N$, $B_N(t)$ increases strictly on $[0, 1]$ from $0$ to $\frac{2}{3} + \frac{2}{3(N+1)} > \beta$, and remains strictly above $\beta$ on $[1, \frac{N+1}{N-1}]$ by concavity because both endpoints exceed $\beta$. Hence the global minimum of $\Phi_\beta$ on $K_N$ is uniquely attained at the unique zero $t_* \in (0, 1)$ of $B_N(t) = \beta$, where $v_1 > 0$ (full support $s = N$).

Embedding $(u_0, \dots, u_N)$ into $\mathbb{R}^{N+2}$ as $(0, u_0, \dots, u_N)$ preserves $\|u\|_\infty$, $\|u\|_1$, and $E(u)$, so $C_N(\beta) \le C_{N+1}(\beta)$. Because the unique extremizer on $\{0, \dots, N+1\}$ has $v_1 > 0$, it cannot arise by prepending a zero to a length-$N$ profile, so $C_N(\beta) < C_{N+1}(\beta)$ strictly. For $0 < \beta < 2/3$, $B_N(t) \to \frac{2t(1 - t/3)}{1+t}$ forces the smaller root $t_* \le t_0(\beta) < 1$ uniformly as $N \to \infty$, so $L_N \asymp N$ and $E_N \asymp N^{-1}$, giving $C_N(\beta) = \Theta(N^{1 - 3\beta/2}) \to \infty$. At $\beta = 2/3$, $B_N(t) = 2/3$ reduces to $(1 - t)^2 = \frac{2}{N+1} t^2$, whose unique root in $[0, 1]$ is $t_* = \bigl(1 + \sqrt{2/(N+1)}\bigr)^{-1} \to 1$; hence $L_N / N \to 1/3$, $N E_N \to 4/3$, and $C_N(2/3) = (L_N E_N)^{-2/3} \nearrow (4/9)^{-2/3} = (9/4)^{2/3} = (3/2)^{4/3}$.

**Part 2 ($2/3 < \beta < 2$).** For $N = 1$, $K_1 = \{(0, 1)\}$ gives $C_1(\beta) = 1$ with every nonzero vector $(0, u_1)$ extremal. For $N \ge 2$, Lemma \ref{lem:bs}(2) gives $\max_{t \ge 0} B_s(t) \searrow 2/3$ strictly as $s \to \infty$, so there exists a minimal integer $s_0(\beta) \ge 1$ such that $\max_{t \ge 0} B_s(t) < \beta$ for every $s > s_0(\beta)$. By (25), whenever $N > s_0(\beta)$, $\phi_{s, \beta}'(c) < 0$ strictly across every branch $s \in \{s_0(\beta) + 1, \dots, N\}$, pushing every global minimizer into $s \le s_0(\beta)$. Since $v_k = 0$ for $k \le N - s_0(\beta)$, deleting or inserting leading zero sites preserves $L$ and $E$, so $C_N(\beta) = C_{s_0(\beta)}(\beta)$ for all $N \ge s_0(\beta)$.

To analyze branch switching and generic uniqueness for $N \ge 2$ and $\beta \in (2/3, 2)$, observe first that no switch coordinate $c_s := 1/(s(s+1))$ ($2 \le s \le N - 1$) can minimize $\Phi_\beta$ along the cascade: because $t_r^* = -1 + \sqrt{1 + 1/a_r} \in (1, \frac{r+1}{r-1})$ for every $r \ge 2$, $B_{s+1}$ decreases strictly into $c_s$ ($B_{s+1}'((s+2)/s) < 0$) while $B_s$ increases strictly out of $c_s$ ($B_s'(1) > 0$) from their common value $B_{s+1}((s+2)/s) = B_s(1)$. Thus, for any $\beta$, the difference $B - \beta$ near $c_s$ is either strictly negative on both sides ($\phi'<0$), strictly positive on both sides ($\phi'>0$), or strictly positive on both punctured sides when $\beta = B_s(1)$, precluding a local minimum at $c_s$. On each branch $s \ge 2$, strict concavity of $B_s$ admits at most one upward crossing $B_s(t_-) = \beta$, hence at most one interior local minimum $c_-(s, \beta)$, alongside the constant $s = 1$ plateau ($c = 1/2$, value $1$). Along any interior minimum $c_-(s, \beta)$, the envelope theorem gives $\frac{d}{d\beta}\log \phi_{s,\beta}(c_-(s,\beta)) = \log(L_s/\sqrt{E_s})$, while (24) yields
$$\frac{d}{dc}\left(\frac{L_s(c)}{\sqrt{E_s(c)}}\right) = -\frac{D_s\bigl(1/s + (s+1)c\bigr)}{E_s(c)^{3/2}} < 0,$$
with continuity across switches and $L_2(c)/\sqrt{E_2(c)} > 1 = L_1/\sqrt{E_1}$ for $c < 1/2$ by (36). Thus $c \mapsto L/\sqrt{E}$ decreases strictly across $[0, 1/2]$: whenever two competing branches $s > r$ both exist at the same $\beta$, $c_-(s, \beta) < c_-(r, \beta)$ gives branch $s$ a strictly larger $\beta$-derivative, so any pair of candidate branches can tie at most once on their shared existence interval. Coexistence is therefore restricted to finitely many isolated exponents $\beta$ (at most $\binom{N}{2}$ pairs globally on $(2/3, 2)$, and at most $\binom{s_0(\beta)}{2}$ candidate pairs once $s \le s_0(\beta)$). For example, at $N = 3$ on $(8/9, \max B_3)$: at $\beta = 8/9$, the three-site interior minimum beats the shared endpoint $c = 1/6$ (which minimizes the two-site branch), whereas at $\beta = \max B_3$, the endpoint $c = 1/6$ minimizes the three-site branch and loses to the interior two-site minimum; by continuity and the strict derivative gap, a unique coexistence threshold occurs at $\beta_{3,2} \approx 0.8989275050$. Because every candidate minimum on $s \ge 2$ is strictly interior ($c < 1/(s(s-1))$), Lemma \ref{lem:parabola} and Lemma \ref{lem:reduction} guarantee strict consecutive support positivity and global sign recovery $u = \pm v$ for every normalized extremizer, yielding uniqueness up to nonzero scalar outside those isolated coexistence exponents. $\square$

Table \ref{tab:phase} summarizes the sharp constants and active support integers $s^*(\beta)$ computed across $\beta \in [0.50, 1.05]$, and Figure \ref{fig:dichotomy} illustrates the growth-versus-freezing transition together with the concave curves $B_s(t)$.

| $\beta$ | $s^*(N=30)$ | $c^*$ | $C_{30}(\beta)$ | Regime |
|---:|:---:|---:|---:|:---|
| $0.50$ | $30$ | $0.000430$ | $3.35541121$ | Full support ($s = N$) |
| $2/3$ | $30$ | $0.000857$ | $1.66569129$ | Critical Nagy growth |
| $3/4$ | $8$ | $1/64$ | $1.28771351$ | Frozen discrete support |
| $4/5$ | $5$ | $1/25$ | $1.18331263$ | Frozen discrete support |
| $0.85$ | $3$ | $0.089383$ | $1.11523707$ | Frozen discrete support |
| $0.90$ | $2$ | $0.172383$ | $1.06653115$ | Frozen two-site support |
| $1.00$ | $2$ | $1/4$ | $1.01192885^*$ | Universal $\beta=1$ constant |
| $1.02$ | $2$ | $0.280573$ | $1.00316136$ | Pre-collapse $s = 2$ |
| $1.05$ | $1$ | $1/2$ | $1$ | Kronecker delta ($s = 1$) |

: Multiplicative phase transition across selected $\beta$ for $N = 30$. The entry $1.01192885^*$ equals the exact universal value $8\sqrt{10}/25$. For $\beta = 1.05$, $c^* = 1/2$ is the boundary coordinate representing the Kronecker delta $(0, \dots, 0, 1)$.\label{tab:phase}

Figure \ref{fig:dichotomy} contrasts the divergence and Nagy convergence of $C_N(\beta)$ for $\beta \le 2/3$ against the flat plateaus for $\beta > 2/3$.

![Full-support growth versus lattice freezing. Left: sharp constant $C_N(\beta)$ against chain length $N$ for $\beta \le 2/3$ (growing toward $(9/4)^{2/3} \approx 1.717$ at $\beta = 2/3$) and $\beta > 2/3$ (freezing at finite support $s(\beta)$). Right: stationarity functions $B_s(t)$ on $[1, (s+1)/(s-1)]$ normalized to $[0, 1]$, lying strictly below $\beta = 1$ for every $s \ge 3$.\label{fig:dichotomy}](figures/fig2_gn_dichotomy.png){width=96%}

<!-- audio-description
Figure 2 has two side-by-side panels. Panel (a) plots C_N(beta) for N = 2..25 for five beta values: beta = 0.55 (solid blue, rising past 2.6), beta = 2/3 (dashed sky blue, rising asymptotically below the dotted line (9/4)^(2/3) ~ 1.717), beta = 0.80 (dash-dot green, flat at 1.183 from N >= 5), beta = 1.00 (solid orange, flat at 1.012 from N >= 2), and beta = 1.05 (dotted purple, flat at 1.0). Panel (b) plots B_s(t) against normalized coordinate (t-1)/(t_max-1) for s = 2, 3, 4, 8; s = 2 peaks above beta = 1 around 1.039, while s = 3, 4, 8 remain strictly below beta = 1 and strictly above beta = 2/3.
-->

## Universal $\beta = 1$ inequality and Kronecker-delta collapse {#sec.betaone}

Although Theorem \ref{thm:multiplicative}(3) follows from Lemma \ref{lem:variational} and $B_s < 1$ ($s \ge 3$), we give a completely elementary algebraic proof of the universal bound $625 \|u\|_\infty^4 \le 640 \|u\|_1^2 E(u)$ directly from Theorem \ref{thm:additive} together with one discrete telescoping step. This is the proof formalized in Lean 4.

```{=latex}
\begin{lemma}[Discrete $3/2$-power telescoping bound]\label{lem:threehalves}
```

Let $N \ge 1$ and $u \in \mathbb{R}^{N+1}$ satisfy $u_0 = 0$, $u_N = 1$, and $u_k \ge 0$ for all $k$. Then $L(u) > 1/2$ and
$$4 \le 9\left(L(u) - \frac{1}{2}\right) E(u). \tag{30}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.threehalves
label: PROVED
-->

*Proof of Lemma \ref{lem:threehalves}.* For any $a, b \ge 0$, polynomial expansion verifies the exact nonnegative identity
$$\frac{9}{8}(a^2 + b^2)(a^2 - b^2)^2 - (a^3 - b^3)^2 = \frac{1}{8}(a - b)^4 (a^2 + 4ab + b^2) \ge 0. \tag{31}$$
Setting $a = \sqrt{u_k}$ and $b = \sqrt{u_{k-1}}$ and taking square roots yields $\bigl|u_k^{3/2} - u_{k-1}^{3/2}\bigr| \le \frac{3}{2} \sqrt{\frac{u_k + u_{k-1}}{2}}\,|u_k - u_{k-1}|$. Summing from $k = 1$ to $N$ and applying Cauchy-Schwarz gives
$$1 = \sum_{k=1}^N \bigl(u_k^{3/2} - u_{k-1}^{3/2}\bigr) \le \frac{3}{2} \left(\sum_{k=1}^N \frac{u_k + u_{k-1}}{2}\right)^{1/2} E(u)^{1/2}. \tag{32}$$
Because $u_0 = 0$ and $u_N = 1$, we have $\sum_{k=1}^N \frac{u_k + u_{k-1}}{2} = L(u) - \frac{1}{2} \ge \frac{1}{2}$, and squaring (32) yields (30). Notice that linearly interpolating $u$, reflecting at $N$, and extending by zero produces a compactly supported continuous function of $L^1$ norm $2L - 1$ and $H^1$ energy $2E$, so Sz.-Nagy's inequality [Szo41] gives (30) analytically, whereas (31) establishes it by finite algebra alone. $\square$

*Proof of Part 3 of Theorem \ref{thm:multiplicative}.* For $N = 1$, $u_0 = 0$ gives $\|u\|_\infty = \|u\|_1 = E(u)^{1/2} = |u_1|$, so $C_1(1) = 1$. Assume $N \ge 2$ and let $u \in K_N$ with $L := L(u) \ge 1$ and $E := E(u)$. We show $128 L^2 E \ge 125$ (which is $640 L^2 E \ge 625$) across three intervals of $L$:

1. *Case $1 \le L \le 4/3$.* Put $\lambda := 6 - 4L \in [2/3, 2]$. Applying Theorem \ref{thm:additive} with $s = 2 \le N$ gives $E + (6 - 4L)L \ge \frac{1}{2} + \frac{3}{2}(6 - 4L) - \frac{1}{8}(6 - 4L)^2$, which simplifies to $E \ge 2L^2 - 6L + 5$. Then
   $$128 L^2 E - 125 \ge 128 L^2(2L^2 - 6L + 5) - 125 = (4L - 5)^2(16 L^2 - 8L - 5) \ge 0, \tag{33}$$
   since $16 L^2 - 8L - 5 \ge 3$ for all $L \ge 1$, with equality only when $L = 5/4$ and $E = 5/8$.
2. *Case $4/3 < L \le 3/2$.* If $N = 2$, $L = u_1 + 1$ and $E = u_1^2 + (1 - u_1)^2$, so $128 L^2 E - 125 = (4u_1 - 1)^2(16 u_1^2 + 24 u_1 + 3) > 0$ (since $u_1 > 1/3$). If $N \ge 3$, put $\lambda := 2 - L \in [1/2, 2/3] \subset [1/3, 2/3]$ and apply Theorem \ref{thm:additive} with $s = 3 \le N$, obtaining $E \ge \frac{L^2}{2} - 2L + \frac{7}{3}$. Since
   $$L^2\Bigl(\frac{L^2}{2} - 2L + \frac{7}{3}\Bigr) - \frac{80}{81} = \Bigl(L - \frac{4}{3}\Bigr)\Bigl(\frac{1}{2}L\Bigl(L - \frac{4}{3}\Bigr)^2 + \frac{20}{27} - \frac{L}{3}\Bigr) > 0$$
   on $(4/3, 3/2]$, we have $128 L^2 E \ge \frac{10240}{81} > 125$.
3. *Case $L > 3/2$.* Lemma \ref{lem:threehalves} gives $9(L - 1/2)E \ge 4$, hence
   $$9\Bigl(L - \frac{1}{2}\Bigr)(128 L^2 E - 125) \ge 512 L^2 - 1125\Bigl(L - \frac{1}{2}\Bigr) = 512\Bigl(L - \frac{3}{2}\Bigr)^2 + 411\Bigl(L - \frac{3}{2}\Bigr) + 27 > 0.$$

At $u = 0$, both sides of (8) vanish. For nonzero $u$, Lemma \ref{lem:reduction} and homogeneity yield $125 \|u\|_\infty^4 \le 128 \|u\|_1^2 E(u)$ (equivalently $625 \|u\|_\infty^4 \le 640 \|u\|_1^2 E(u)$). Equality for nonzero $u$ forces $L = 5/4$ in Case 1 and equality in Theorem \ref{thm:additive} at $s = 2$, $\lambda = 6 - 4(5/4) = 1$, uniquely pinning $u$ up to nonzero scaling to $v^{(N, 2, 1)} = (0, \dots, 0, 1/4, 1)$. $\square$

*Proof of Part 4 of Theorem \ref{thm:multiplicative}.* Fix $N \ge 2$ and $\beta \in [1, 2)$. By Lemma \ref{lem:bs}(2), $B_s(t) \le \frac{8 - 2\sqrt{7}}{3} < 1 \le \beta$ for all $s \ge 3$ and $t \ge 0$, so by (25) every minimizer of $\Phi_\beta$ on $K_N$ satisfies $s \in \{1, 2\}$. Moreover, when $N = 2$ the $s = 2$ branch includes $c \in [0, 1/6]$, on which $B_2(6c) \le B_2(1) = 8/9 < 1 \le \beta$ forces $\phi_{2, \beta}'(c) < 0$ strictly, eliminating $[0, 1/6)$ from contention.

On $s = 2$, $c \in [1/6, 1/2]$, we have $L_2(c) = 3/2 - c$ and $E_2(c) = 1/2 + 2c^2$. Setting $B_2(6c) = \beta$ yields the quadratic equation
$$4c^2 - (6 - 3\beta)c + \frac{\beta}{2} = 0, \qquad \Delta(\beta) = 9\beta^2 - 44\beta + 36. \tag{34}$$
Its discriminant vanishes at $\beta_{\max} := \max_{t \ge 0} B_2(t) = \frac{2}{9}(\sqrt{10} - 1)^2 \approx 1.038988$. When $\beta \ge \beta_{\max}$, $B_2(6c) \le \beta$ on $[1/6, 1/2]$ (strictly except at one point when $\beta = \beta_{\max}$), so $\phi_{2, \beta}$ decreases strictly on $[1/6, 1/2]$ to $\phi_{2, \beta}(1/2) = 1$, leaving $s = 1$ as the unique global minimizer.

For $\beta \in [1, \beta_{\max})$, (34) has two roots $1/6 < c_-(\beta) < c_+(\beta) \le 1/2$ (with $c_+(1) = 1/2$ and $c_+(\beta) < 1/2$ for $\beta > 1$ because $4(1/2)^2 - (6-3\beta)(1/2) + \beta/2 = 2(\beta - 1) > 0$). Thus $\phi_{2,\beta}(c)$ attains its unique interior local minimum at $c_-(\beta)$ and decreases on $[c_+(\beta), 1/2]$ to $1$. Put $g(\beta) := \phi_{2, \beta}(c_-(\beta))$ on $[1, \beta_{\max})$, extended continuously to $g(\beta_{\max}) := \phi_{2, \beta_{\max}}(c_{\max})$ where $c_{\max} = \frac{\sqrt{10}-1}{6} < 1/2$. Because $\partial_c \log \phi_{2, \beta}(c_-(\beta)) = 0$, the envelope theorem gives
$$\frac{d}{d\beta} \log g(\beta) = \log L_2(c_-(\beta)) - \frac{1}{2} \log E_2(c_-(\beta)) = \frac{1}{2} \log \frac{L_2(c_-(\beta))^2}{E_2(c_-(\beta))}. \tag{35}$$
For every $c \in [1/6, 1/2)$, we have
$$L_2(c)^2 - E_2(c) = \left(\frac{3}{2} - c\right)^2 - \left(\frac{1}{2} + 2c^2\right) = \frac{7}{4} - 3c - c^2 = \left(\frac{1}{2} - c\right)\left(\frac{7}{2} + c\right) > 0. \tag{36}$$
Hence $g'(\beta) > 0$ strictly on $[1, \beta_{\max})$. Since $g(1) = \frac{25}{8\sqrt{10}} < 1$ and $g(\beta_{\max}) = \phi_{2,\beta_{\max}}(c_{\max}) > \phi_{2,\beta_{\max}}(1/2) = 1$ (as $\phi_{2,\beta_{\max}}$ decreases strictly on $[c_{\max}, 1/2]$), there is a unique $\beta_1 \in (1, \beta_{\max})$ with $g(\beta_1) = 1$. For $\beta \in [1, \beta_1)$, $g(\beta) < 1$ yields $C_N(\beta) = 1/g(\beta) > 1$ uniquely at $s = 2, c_-(\beta)$; at $\beta = \beta_1$, $g(\beta_1) = 1$ yields an exact tie between $s = 2$ and $s = 1$; and for $\beta > \beta_1$, $g(\beta) > 1$ (for $\beta < \beta_{\max}$) or the strict decrease of $\phi_{2,\beta}$ (for $\beta \ge \beta_{\max}$) forces $s = 1$ uniquely with $C_N(\beta) = 1$. $\square$

Figure \ref{fig:collapse} displays the constant curve $C_N(\beta)$ near $\beta = 1$ and the first-order tie of $\Phi_\beta$ at $c_1 \approx 0.298511$.

![Universal $\beta = 1$ constant and Kronecker-delta collapse. Left: $C_N(\beta)$ ($N \ge 2$) transitioning from the $s = 2$ branch (including $\beta = 1$, $8\sqrt{10}/25$) to the $s = 1$ plateau $C_N(\beta) = 1$ at $\beta_1 \approx 1.028016$. Right: the objective $\Phi_\beta(v_{2, 4c})$ along $c \in [1/6, 1/2]$, illustrating the interior minimum rising across $1$ at $c_1 \approx 0.2985$.\label{fig:collapse}](figures/fig3_kronecker_collapse.png){width=96%}

<!-- audio-description
Figure 3 has two side-by-side panels. Panel (a) plots C_N(beta) for beta in [0.95, 1.06], decreasing along the s = 2 branch through the marked blue dot (1.0, 1.01193) to the marked black dot (1.02802, 1.0), then remaining flat at 1.0 inside the lightly shaded s = 1 collapse region. Panel (b) plots Phi_beta(v_{2,4c}) against c in [1/6, 0.5] for beta = 1.00 (blue solid, minimum 0.9882 at c = 0.25), beta = 1.02 (green dashed, minimum below 1.0), beta = beta_1 (orange dash-dot, touching the horizontal dashed line y = 1.0 tangentially at c_1 = 0.2985), and beta = 1.04 (purple dotted, strictly above 1.0 until c = 0.5).
-->

In Figure \ref{fig:collapse}(b), the tangency of the $\beta = \beta_1$ curve to height $1$ at $c_1 \approx 0.2985$ separates the interior two-site minimizer ($c < 1/2$) from the boundary Kronecker delta ($c = 1/2$).

# Formal verification and numerical certificates {#sec.verification}

All core theorems are independently verified across three complementary layers: a `sorry`-free Lean 4 development, a zero-`libm` integer/rational C99 certifier compiled across two GCC toolchains with sanitizer parity, and a 50-digit Python and adversarial random-trial suite.

The Lean 4 project in `lean/` (Mathlib `v4.36.0`) defines `energy`, `l1Norm`, `linfNorm`, `parabolaProfile`, and `invCAdd`, and proves six audited theorems exposed in `lean/Challenge.lean` (statement-only `sorry` placeholders verified against the compiled `DiscreteGN` library by `lean-challenge-check`, with zero `sorry` in `DiscreteGN`):

- `additive_free_boundary_cascade` (inequality (3) of Theorem \ref{thm:additive} for arbitrary signed sequences);
- `additive_extremizer_attains` (exact norms, energy, and attainment of (4) by (5));
- `additive_switch_coincidence` (seamless coincidence of $s$ and $s+1$ at $\lambda_s$);
- `gn_beta_one_universal_sharp` (universal bound $625\|u\|_\infty^4 \le 640\|u\|_1^2 E(u)$ for $N \ge 2$);
- `gn_beta_one_attained` (exact attainment by the two-site witness $(0, \dots, 0, 1/4, 1)$);
- `b_s_lt_one_barrier` (strict concavity barrier $B_s(t) < 1$ for all $s \ge 3$).

Every declaration in `DiscreteGN` compiles with zero `sorry`, passes `lake env leanchecker` across all three modules, passes `lean-challenge-check`, and depends exclusively on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Note that `DiscreteGN` formalizes these six audited theorems (with `b_s_lt_one_barrier` proved directly via the discriminant square rather than the sharp maximum formula (27)); extremizer uniqueness (`u = \pm v`), Lemma \ref{lem:variational}, the sharp maximum formula (27), and the general $\beta \ne 1$ asymptotics and collapse analysis are proved on paper rather than formalized in Lean 4.

Table \ref{tab:checks} summarizes the automated verification suites archived in `code/` and `results/`.

| Verification suite | Coverage | Precision / method | Outcome |
|:---|:---|:---|:---:|
| Lean 4 kernel | `Challenge.lean` (6 theorems) | Mathlib `v4.36.0` kernel | 6/6 theorems |
| C99 Theorem 1 | $N = 1..20$, 670 KKT states | Exact 128-bit rational | 670/670 pass |
| C99 $\beta = 1$ and $\beta_1$ | $s \le 200$, $N \le 10$, $\beta_1$ | Exact $\mathbb{Z}$ and Q60 | $\beta_1$ bracketed$^*$ |
| C99 `--selftest` | 4 deliberate mutations | `-O0 == -O2 == UBSan` | 4/4 rejected |
| Python `verify.py` | Exact $N = 1..20$, 50-digit, 39-pt ($N=20$) | Exact $\mathbb{Q}$ and 50-digit | 5/5 checks |
| Signed sweep (`verify.py`) | 21,368 nonzero vectors | 9 lengths in $1..30$ (22,500 draws) | 0 violations |

: Summary of formal, C99 (`code/certify_discrete_gn.c`), and high-precision numerical (`code/verify.py`) verification suites. The entry $\beta_1$ bracketed$^*$ certifies $\beta_1 \in [1.028016306521173, 1.028016306521175]$ via outward-rounded Q60 fixed-point logarithms.\label{tab:checks}

The numerical scripts and finite-range checks serve as independent sanity checks and are not invoked by any proof in the paper.

# Concluding remarks {#sec.concluding}

We have established the sharp constants for the discrete $L^\infty$-$\ell^1$-$H^1$ interpolation family on $\{0, \dots, N\}$ with $u_0 = 0$ in both its homogeneous additive and multiplicative forms, with unique extremizers throughout the additive cascade and at generic exponents outside isolated first-order coexistence jumps in the multiplicative inequality. In the additive problem, the free-boundary parabola varies continuously across the rational thresholds $\lambda_s = 4/(s(s+1))$ (with the support integer $s$ stepping down from $N$ to $1$). In the multiplicative problem, the continuum scaling exponent $\beta = 2/3$ separates unbounded or Nagy-convergent full-support profiles from lattice freezing at an $N$-independent support bound $s_0(\beta)$, culminating in the universal constant $8\sqrt{10}/25$ for all $N \ge 2$ at $\beta = 1$ and the terminal collapse to the Kronecker delta at $\beta_1 \approx 1.028016306521174$.

## Scope {#sec.scope}

The theorems proved here govern finite one-dimensional chains $\{0, \dots, N\}$ with a left Dirichlet boundary condition $u_0 = 0$ and a free right endpoint, using the unnormalized discrete $\ell^1$, $\ell^\infty$, and first-difference Dirichlet energy functionals in (1). Higher-dimensional lattices $\mathbb{Z}^d$, periodic or two-sided Dirichlet boundary conditions, and higher-order difference seminorms lie outside the scope of this work.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/` (including the statement-only audit file `lean/Challenge.lean`), the zero-`libm` C99 certifier and Python verification/figure scripts in `code/`, archived logs and boundary scans in `results/`, rendered figures in `figures/`, and a plain-language companion introduction in `intro/`. Verification commands from the paper root:

```text
python3 code/verify.py
python3 code/make_figures.py
gcc -std=c99 -O2 -Wall -Wextra -Werror -pedantic -ffp-contract=off \
  -mno-fma -fno-builtin code/certify_discrete_gn.c -o cert && ./cert
(cd lean && lake build)
(cd lean && lake env leanchecker DiscreteGN.Defs)
(cd lean && lake env leanchecker DiscreteGN.Additive)
(cd lean && lake env leanchecker DiscreteGN.Multiplicative)
```

On the primary GCC 15.2.0 toolchain, the C99 certifier was verified byte-identical across `-O0`, `-O2`, and UBSan/ASan (`-fsanitize=undefined,address`) with 0 FMA instructions (`objdump`), and passed secondary `-O0 == -O2` and `--selftest` parity on GCC 13.3.0. The code and data are archived at https://github.com/mik-tf/discrete-gagliardo-nirenberg-support-cascade (DOI: 10.5281/zenodo.25837475).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Alexei Ilyin, Ari Laptev, and Sergey Zelik, whose sharp discrete interpolation estimates in *Sharp interpolation inequalities for discrete operators and applications* [ILZ15], together with the classical continuous theory of Béla Szőkefalvi-Nagy [Szo41], Emilio Gagliardo [Gag59], and Louis Nirenberg [Nir59], led us to investigate support-switching cascades and lattice freezing on finite one-dimensional chains.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[DD02]** M. Del Pino, J. Dolbeault, *Best constants for Gagliardo-Nirenberg inequalities and applications to nonlinear diffusions*, J. Math. Pures Appl. **81** (2002), no. 9, 847-875, doi:10.1016/S0021-7824(02)01266-7.
- **[Dol21]** J. Dolbeault, *Functional inequalities: nonlinear flows and entropy methods as a tool for obtaining sharp and constructive results*, Milan J. Math. **89** (2021), no. 2, 355-386, doi:10.1007/s00032-021-00341-y.
- **[Dut26]** N. Dutta, *A Modular Formalization of 2D Navier-Stokes Uniqueness in Lean 4: Sorry-Free 1D Gagliardo-Nirenberg and Axiomatic Reduction of the Ladyzhenskaya Argument*, Zenodo, 2026, doi:10.5281/zenodo.22006384.
- **[Gag59]** E. Gagliardo, *Ulteriori proprietà di alcune classi di funzioni in più variabili*, Ricerche Mat. **8** (1959), 24-51.
- **[ILZ15]** A. Ilyin, A. Laptev, S. Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Bull. Math. Sci. **5** (2015), no. 1, 19-57, doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- **[Nir59]** L. Nirenberg, *On elliptic partial differential equations*, Ann. Sc. Norm. Super. Pisa (3) **13** (1959), no. 2, 115-162.
- **[Szo41]** B. Sz.-Nagy, *Über Integralungleichungen zwischen einer Funktion und ihrer Ableitung*, Acta Sci. Math. (Szeged) **10** (1941), 64-74.

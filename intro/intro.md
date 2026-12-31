---
title: "When does a chain freeze its tail? An introduction to discrete Gagliardo-Nirenberg cascades"
description: "A plain-language introduction to the paper: on a finite chain tied down at one end, the sharpest balance between height, total mass, and slope energy switches its support step by step and freezes on just two sites at the universal constant 8*sqrt(10)/25."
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
header_title: "When does a chain freeze its tail?"
---

**Abstract.** Picture a chain of beads tied down at its left end while the right end rises to height one. Raising the chain gently costs little slope energy, whereas keeping it close to zero keeps the total weight small. On a smooth curve, those two wishes balance on a parabola that can stretch as wide as needed. On a discrete chain of beads, something sharper happens: as weight is penalized more heavily, the optimal shape sheds one bead at a time until it freezes on just a few sites near the tip. This text explains two exact theorems proved on finite chains of arbitrary length: a rational support-switching cascade for the sum of energy and weight, and a sharp phase transition in the multiplicative Gagliardo-Nirenberg inequality that freezes at the universal constant $8\sqrt{10}/25$ and collapses to a single spike above exponent $\beta_1 \approx 1.028016$. The explanation uses elementary algebra and pictures only. It accompanies a research paper that contains the proofs.

**Keywords.** Discrete Gagliardo-Nirenberg inequality; free-boundary parabola; support switching; lattice freezing; sharp constants.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837475](https://doi.org/10.5281/zenodo.25837475). This text is licensed under CC BY 4.0.*

# A chain tied at one end {#sec.chain}

Take a row of $N + 1$ points numbered $0, 1, \dots, N$. Pin the height at zero on the left, $u_0 = 0$, and let the heights $u_1, \dots, u_N$ vary freely, with the tallest bead reaching height $1$. Three numbers summarize the shape:

- its *peak height* $\|u\|_\infty = \max_k |u_k|$;
- its *total weight* $\|u\|_1 = \sum_{k=1}^N |u_k|$;
- its *slope energy* $E(u) = \sum_{k=1}^N (u_k - u_{k-1})^2$, which penalizes steep jumps between neighbors.

Why do these three numbers compete? To reach height $1$ from $u_0 = 0$ with very little slope energy, the chain wants to climb in $N$ small, equal steps $u_k = k/N$, giving $E(u) = 1/N$. That gentle ramp, however, keeps almost every bead high, so the total weight $\|u\|_1 = (N+1)/2$ grows with $N$. Conversely, to make the total weight as small as possible (equal to $1$), the chain stays flat at zero all the way to $N - 1$ and jumps straight to $1$ at the last step, paying slope energy $E(u) = 1$.

The research paper finds the exact best compromise between slope energy and total weight on chains of any length $N \ge 1$, both when the two costs are added and when they are multiplied together.

# The additive support-switching cascade {#sec.cascade}

First suppose we minimize $E(u) + \lambda \|u\|_\infty \|u\|_1$ for a fixed weight penalty $\lambda \ge 0$, normalized to $\|u\|_\infty = 1$. Multiplying the penalty by $\|u\|_\infty$ keeps the inequality scale-invariant: doubling every height multiplies both sides by $4$.

At $\lambda = 0$, weight costs nothing, so the chain uses all $N$ steps in a straight ramp and attains $1/C_N^{\mathrm{add}}(0) = 1/N$. Once $\lambda > 0$, each positive bead costs $\lambda u_k$, which acts like a uniform downward pull on the interior heights. Between zero sites and the peak, the optimal profile bends upward into a discrete parabola
$$v_{N - s + j} = \frac{j}{s} - \frac{\lambda}{4} j(s - j) \qquad (0 \le j \le s),$$
sitting on the last $s$ sites while staying identically zero on $0 \le k \le N - s$.

As $\lambda$ increases past the exact rational thresholds $\lambda_s = 4/(s(s+1))$, the first active bead $v_{N - s}$ touches zero and detaches from the active region. The support length $s$ steps down one bead at a time from $N$ to $1$. Figure \ref{fig:intro_cascade} shows this constant curve and four normalized extremizers on a chain of length $N = 8$.

![Additive support-switching cascade for $N = 8$. Left: sharp constant $C_8^{\mathrm{add}}(\lambda)$ across the shaded regimes $s = 1, 2, 3, 4$ and $s \ge 5$, with dashed lines at the rational switches $\lambda_s = 4/(s(s+1))$. Right: normalized extremizers stepping from full support at $\lambda = 0.05$ down to a single spike at $\lambda = 2.50$.\label{fig:intro_cascade}](../figures/fig1_additive_cascade.png){width=96%}

<!-- audio-description
Figure 1 displays two panels for N = 8. Panel (a) shows the sharp constant C_8^{add}(lambda) dropping smoothly across translucent vertical regime bands separated by dashed lines at the switching thresholds, with arrows marking lambda_2 = 2/3 and lambda_1 = 2. Panel (b) plots four normalized discrete parabola profiles on sites 0..8, shrinking in active support from 8 sites at lambda = 0.05 to 1 site at lambda = 2.50.
-->

Notice that every switching point is completely seamless: at $\lambda = \lambda_s$, the $s$-site parabola and the $(s+1)$-site parabola give the exact same vector and the exact same constant.

# Smooth curves versus discrete beads {#sec.freezing}

Now consider the multiplicative inequality
$$\|u\|_\infty^2 \le C_N(\beta) \|u\|_1^\beta E(u)^{1 - \beta/2}, \qquad 0 < \beta < 2.$$
On a continuous line with $u(0) = 0$ and peak height $1$, rescaling $x \mapsto a x$ changes $\|u\|_1$ by $a$ and $\int (u')^2$ by $1/a$. Those two rescalings cancel in $\|u\|_1^\beta E(u)^{1 - \beta/2}$ if and only if $\beta = 1 - \beta/2$, which gives the critical continuum exponent $\beta = 2/3$. At $\beta = 2/3$, the continuum half-line parabola $(1 - x)_+^2$ yields the classical constant $(9/4)^{2/3} = (3/2)^{4/3} \approx 1.7171$ of Sz.-Nagy [Szo41].

On a discrete chain, the grid spacing cannot shrink below $1$. That minimum step size creates a sharp dichotomy at $\beta = 2/3$:

- When $\beta \le 2/3$, the chain spreads across all $N$ sites ($s = N$), so $C_N(\beta)$ grows strictly with $N$, diverging as $N^{1 - 3\beta/2}$ for $\beta < 2/3$ and rising toward $(9/4)^{2/3}$ at $\beta = 2/3$.
- When $\beta > 2/3$, the discrete grid *freezes* the optimal value at a finite support bound $s_0(\beta)$ that never grows with $N$ once $N \ge s_0(\beta)$ (with first-order coexistence ties possible at isolated exponents).

Along each $s$-site parabola branch ($s \ge 2$, $c = \lambda/4$), rescaling the threshold variable to $t = c s(s+1)$ defines a concave stationarity indicator $B_s(t)$ whose upward crossings through $\beta$ locate interior local minima (starting at $t = 0$ on full support $s = N$, where the $\beta \le 2/3$ minimum lies in $(0, 1)$, and plotted across $[1, (s+1)/(s-1)]$ in Figure \ref{fig:intro_dichotomy}(b)). Figure \ref{fig:intro_dichotomy} contrasts the unbounded or Nagy-convergent curves ($\beta \le 2/3$) with the flat plateaus ($\beta > 2/3$) and shows $B_s(t) < 1$ for every $s \ge 3$.

![Full-support growth versus lattice freezing. Left: sharp multiplicative constant $C_N(\beta)$ against chain length $N$, growing for $\beta \le 2/3$ and freezing to flat $N$-independent plateaus for $\beta > 2/3$. Right: the concavity indicator $B_s(t)$ stays strictly below $1$ for every $s \ge 3$, isolating $s = 2$ and $s = 1$ once $\beta \ge 1$.\label{fig:intro_dichotomy}](../figures/fig2_gn_dichotomy.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Panel (a) shows C_N(beta) versus N = 2..25: beta = 0.55 rises steadily, beta = 2/3 approaches the dotted horizontal line (9/4)^(2/3) ~ 1.717 from below, while beta = 0.80, 1.00, and 1.05 flatten out completely once N reaches their frozen support lengths. Panel (b) plots B_s(t) for s = 2, 3, 4, 8, showing that only s = 2 rises above the horizontal line beta = 1.
-->

Once the chain exceeds the frozen support length $s(\beta)$, adding extra zero beads at the left end changes neither the weight nor the slope energy, so the optimal constant stays completely flat.

# A universal law at $\beta = 1$ and final collapse {#sec.collapse}

At the symmetric exponent $\beta = 1$, the right-hand side is simply $\|u\|_1 E(u)^{1/2}$. Because every support length $s \ge 3$ fails the stationarity test ($B_s(t) < 1$), only two profiles compete for any chain length $N \ge 2$: the single-site spike $(0, \dots, 0, 1)$ (giving constant $1$) and the two-site profile $(0, \dots, 0, 1/4, 1)$.

For $(0, \dots, 0, 1/4, 1)$, the weight is $5/4$ and the energy is $(1/4)^2 + (3/4)^2 = 5/8$, giving the universal constant
$$C_N(1) = \frac{1}{(5/4)\sqrt{5/8}} = \frac{8\sqrt{10}}{25} \approx 1.011929 \qquad \text{for all } N \ge 2,$$
or equivalently the pure integer inequality $625 \|u\|_\infty^4 \le 640 \|u\|_1^2 E(u)$. Notice how small the discrete effect is: the two-site tail $(1/4, 1)$ beats the single-site spike by only $1.19\%$, yet that $1.19\%$ margin holds universally for every chain of length $N \ge 2$.

Raising $\beta$ slightly further wipes out even that two-site tail. At $\beta_1 \approx 1.0280163$, the optimal two-site profile $(0, \dots, 0, v_{N-1}, 1)$ ($v_{N-1} = \frac{1}{2} - c_-(\beta_1) \approx 0.201489$) ties the single-site spike $(0, \dots, 0, 1)$ at constant $1$. Beyond $\beta_1$, the extremizer collapses completely to the single-site Kronecker delta, and $C_N(\beta) = 1$ for every $N \ge 1$.

# Scope {#sec.scope}

The theorems apply to finite one-dimensional chains $\{0, \dots, N\}$ with one end fixed at $u_0 = 0$ and the other free, measured with the unnormalized $\ell^1$, $\ell^\infty$, and first-difference energy norms. Higher-dimensional lattices, periodic chains, and higher-order differences lie outside the scope of this work.

# Verification {#sec.verify}

The research paper proves every theorem algebraically and certifies the results in three ways: a formalization of the six audited results (the additive cascade, the universal $\beta = 1$ bound, and the $B_s < 1$ barrier for $s \ge 3$) in Lean 4 with zero `sorry` inside `DiscreteGN`, an exact integer and fixed-point C99 certifier tested across two GCC toolchains, and separate 50-digit `mpmath` checks for Theorem 2 alongside a floating-point sweep over 21,368 nonzero signed test vectors across nine chain lengths (from 22,500 draws).

# Concluding remarks {#sec.concluding}

On a finite chain tied at one end, discreteness replaces the single scale-invariant continuum parabola by an exact hierarchy of compactly supported parabolas. Adding a linear weight penalty produces a smooth cascade of rational thresholds $\lambda_s = 4/(s(s+1))$, while multiplying weight and energy freezes the tail above $\beta = 2/3$, locks onto $(0, \dots, 0, 1/4, 1)$ at $\beta = 1$ with constant $8\sqrt{10}/25$, and collapses onto a single spike above $\beta_1 \approx 1.028016$.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Alexei Ilyin, Ari Laptev, and Sergey Zelik, whose sharp discrete interpolation estimates in *Sharp interpolation inequalities for discrete operators and applications* [ILZ15], together with the classical continuous theory of Béla Szőkefalvi-Nagy [Szo41], led us to investigate support-switching cascades and lattice freezing on finite one-dimensional chains.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Sharp Discrete L-infinity-L1-H1 Gagliardo-Nirenberg Inequality and Homogeneous Additive Support-Switching Cascade*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, proofs, Lean 4 formalization, C99 certifier, and numerical scripts.

# References {#sec.refs .unnumbered}

- **[ILZ15]** A. Ilyin, A. Laptev, S. Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Bull. Math. Sci. **5** (2015), no. 1, 19-57, doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- **[Szo41]** B. Sz.-Nagy, *Über Integralungleichungen zwischen einer Funktion und ihrer Ableitung*, Acta Sci. Math. (Szeged) **10** (1941), 64-74.

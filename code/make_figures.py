#!/usr/bin/env python3
"""Generate publication figures (PNG + PDF) for discrete L^inf-L^1-H^1
Gagliardo-Nirenberg inequalities and the homogeneous additive cascade.

Uses pure NumPy and Matplotlib (zero scipy).
"""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

FIG_DIR = Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Okabe-Ito colorblind-safe palette
OKABE = {
    "blue": "#0072B2",
    "orange": "#D55E00",
    "green": "#009E73",
    "purple": "#CC79A7",
    "sky": "#56B4E9",
    "amber": "#E69F00",
    "black": "#222222",
    "gray": "#666666",
}

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "axes.linewidth": 0.9,
    "savefig.dpi": 240,
})


def active_support(N: int, lam: float) -> int:
    for s in range(1, N):
        if lam >= 4.0 / (s * (s + 1)):
            return s
    return N


def inv_c_add(N: int, lam: float) -> float:
    s = active_support(N, lam)
    return 1.0 / s + 0.5 * lam * (s + 1) - (lam ** 2) * s * (s ** 2 - 1) / 48.0


def additive_profile(N: int, lam: float) -> np.ndarray:
    s = active_support(N, lam)
    v = np.zeros(N + 1)
    for j in range(s + 1):
        v[N - s + j] = j / s - 0.25 * lam * j * (s - j)
    return v


def phi_s_min(s: int, beta: float, N: int) -> tuple[float, float]:
    if s == 1:
        return 1.0, 0.5
    c_lo = 0.0 if s == N else 1.0 / (s * (s + 1))
    c_hi = 1.0 / (s * (s - 1))
    D = s * (s ** 2 - 1) / 6.0

    def obj(c: float) -> float:
        L = 0.5 * (s + 1) - D * c
        E = 1.0 / s + 2.0 * D * c * c
        return (L ** beta) * (E ** (1.0 - 0.5 * beta))

    a = (s - 1) / (3.0 * (s + 1))
    disc = (beta - 2.0) ** 2 - 8.0 * a * beta
    cands = [c_lo, c_hi]
    if disc >= 0.0:
        sq = np.sqrt(disc)
        for sign in (-1.0, 1.0):
            t = ((2.0 - beta) + sign * sq) / (4.0 * a)
            c = t / (s * (s + 1))
            if c_lo <= c <= c_hi:
                cands.append(c)
    best_c = min(cands, key=obj)
    return obj(best_c), best_c


def optimal_gn_constant(N: int, beta: float) -> tuple[float, int, float]:
    best_phi = np.inf
    best_s = 1
    best_c = 0.5
    for s in range(1, N + 1):
        phi, c = phi_s_min(s, beta, N)
        if phi < best_phi:
            best_phi, best_s, best_c = phi, s, c
    return 1.0 / best_phi, best_s, best_c


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))
    N = 8
    lams = np.linspace(0.0, 2.5, 800)
    c_vals = np.array([1.0 / inv_c_add(N, float(l)) for l in lams])

    # Translucent regime shading for s = 1, 2, 3, >=4
    bands = [
        (0.0, 4.0 / 20.0, OKABE["sky"], "s >= 5"),
        (4.0 / 20.0, 4.0 / 12.0, OKABE["green"], "s = 4"),
        (4.0 / 12.0, 4.0 / 6.0, OKABE["amber"], "s = 3"),
        (4.0 / 6.0, 2.0, OKABE["purple"], "s = 2"),
        (2.0, 2.5, OKABE["orange"], "s = 1"),
    ]
    for lo, hi, col, _ in bands:
        ax1.axvspan(lo, hi, color=col, alpha=0.10, linewidth=0)

    ax1.plot(lams, c_vals, color=OKABE["blue"], lw=2.2, label=r"$C_8^{\mathrm{add}}(\lambda)$")
    for s in (1, 2, 3, 4):
        ls = 4.0 / (s * (s + 1))
        ax1.axvline(ls, color=OKABE["gray"], ls="--", lw=0.9, alpha=0.75)

    # Place regime labels cleanly near top in open whitespace above the curve
    ax1.set_xlim(0.0, 2.5)
    ax1.set_ylim(0.0, 9.2)
    ax1.text(2.25, 7.9, r"$s=1$", ha="center", va="center", fontsize=8.5, color=OKABE["orange"])
    ax1.text(1.33, 7.9, r"$s=2$", ha="center", va="center", fontsize=8.5, color=OKABE["purple"])
    ax1.text(0.50, 7.9, r"$s=3$", ha="center", va="center", fontsize=8.5, color=OKABE["amber"])
    ax1.annotate(
        r"$\lambda_1 = 2$",
        xy=(2.0, 0.333),
        xytext=(2.05, 2.4),
        arrowprops=dict(arrowstyle="->", lw=0.9, color=OKABE["black"]),
        fontsize=8.5,
        ha="left",
    )
    ax1.annotate(
        r"$\lambda_2 = 2/3$",
        xy=(2.0 / 3.0, 0.75),
        xytext=(0.95, 3.2),
        arrowprops=dict(arrowstyle="->", lw=0.9, color=OKABE["black"]),
        fontsize=8.5,
        ha="left",
    )
    ax1.set_xlabel(r"Penalty parameter $\lambda$")
    ax1.set_ylabel(r"Sharp constant $C_8^{\mathrm{add}}(\lambda)$")
    ax1.set_title(r"(a) Additive constant cascade ($N=8$)")
    ax1.grid(True, alpha=0.22, lw=0.6)

    ks = np.arange(N + 1)
    profiles = [
        (0.05, r"$\lambda=0.05\ (s=8)$", OKABE["blue"], "-"),
        (0.20, r"$\lambda=0.20\ (s=4,\ \mathrm{switch})$", OKABE["green"], "--"),
        (0.80, r"$\lambda=0.80\ (s=2)$", OKABE["amber"], "-."),
        (2.50, r"$\lambda=2.50\ (s=1)$", OKABE["orange"], ":"),
    ]
    for lam, lbl, col, ls in profiles:
        v = additive_profile(N, lam)
        ax2.plot(ks, v, marker="o", ms=4.2, lw=1.8, ls=ls, color=col, label=lbl)

    ax2.set_xlim(-0.2, 8.2)
    ax2.set_ylim(-0.05, 1.15)
    ax2.set_xticks(ks)
    ax2.set_xlabel(r"Site index $k$")
    ax2.set_ylabel(r"Normalized profile $v_k$")
    ax2.set_title(r"(b) Extremizing discrete free-boundary parabolas")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95)
    ax2.grid(True, alpha=0.22, lw=0.6)

    fig.tight_layout(w_pad=2.2)
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"fig1_additive_cascade.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    Ns = np.arange(2, 26)
    configs = [
        (0.55, r"$\beta = 0.55$ (full support)", OKABE["blue"], "-"),
        (2.0 / 3.0, r"$\beta = 2/3$ (critical Nagy)", OKABE["sky"], "--"),
        (0.80, r"$\beta = 0.80$ (freezes $s=5$)", OKABE["green"], "-."),
        (1.00, r"$\beta = 1.00$ (freezes $s=2$)", OKABE["orange"], "-"),
        (1.05, r"$\beta = 1.05$ (Kronecker $s=1$)", OKABE["purple"], ":"),
    ]
    for beta, lbl, col, ls in configs:
        vals = [optimal_gn_constant(int(N), beta)[0] for N in Ns]
        ax1.plot(Ns, vals, lw=2.0, ls=ls, color=col, label=lbl)

    nagy = (9.0 / 4.0) ** (2.0 / 3.0)
    ax1.axhline(nagy, color=OKABE["sky"], ls=":", lw=1.2, alpha=0.9)
    ax1.text(14.5, nagy + 0.08, r"$(9/4)^{2/3} \approx 1.717$", fontsize=8.5, color=OKABE["blue"])

    ax1.set_xlim(2, 25)
    ax1.set_ylim(0.85, 3.85)
    ax1.set_xlabel(r"Chain length $N$")
    ax1.set_ylabel(r"Sharp constant $C_N(\beta)$")
    ax1.set_title(r"(a) Full-support growth vs. lattice freezing")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96)
    ax1.grid(True, alpha=0.22, lw=0.6)

    # Panel (b): B_s(t) curves over normalized parameter u = (t - 1) / (t_max - 1) in [0, 1]
    us = np.linspace(0.0, 1.0, 400)
    for s, col, ls in [
        (2, OKABE["orange"], "-"),
        (3, OKABE["green"], "--"),
        (4, OKABE["blue"], "-."),
        (8, OKABE["purple"], ":"),
    ]:
        t_max = (s + 1.0) / (s - 1.0)
        ts = 1.0 + us * (t_max - 1.0)
        a_s = (s - 1.0) / (3.0 * (s + 1.0))
        Bs = 2.0 * ts * (1.0 - a_s * ts) / (1.0 + ts)
        ax2.plot(us, Bs, lw=2.0, ls=ls, color=col, label=rf"$s={s}$")

    ax2.axhline(2.0 / 3.0, color=OKABE["gray"], ls="--", lw=1.0)
    ax2.axhline(1.0, color=OKABE["black"], ls=":", lw=1.0)
    ax2.text(0.05, 0.682, r"$\beta = 2/3$", fontsize=8.5, color=OKABE["gray"])
    ax2.text(0.05, 1.014, r"$\beta = 1$", fontsize=8.5, color=OKABE["black"])

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.62, 1.34)
    ax2.set_xlabel(r"Normalized branch coordinate $(t - 1)/(t_{\max} - 1)$")
    ax2.set_ylabel(r"Stationarity function $B_s(t)$")
    ax2.set_title(r"(b) Concave $B_s$ profiles and $\beta=1$ barrier")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.96)
    ax2.grid(True, alpha=0.22, lw=0.6)

    fig.tight_layout(w_pad=2.2)
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"fig2_gn_dichotomy.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    betas = np.linspace(0.95, 1.06, 500)
    C_s2 = [1.0 / phi_s_min(2, float(b), 10)[0] for b in betas]
    C_opt = [max(1.0, c) for c in C_s2]

    ax1.axvspan(1.0280163, 1.06, color=OKABE["purple"], alpha=0.10, linewidth=0)
    ax1.plot(betas, C_s2, color=OKABE["sky"], ls="--", lw=1.6, label=r"$s=2$ branch constant")
    ax1.plot(betas, np.ones_like(betas), color=OKABE["gray"], ls=":", lw=1.4, label=r"Kronecker delta ($s=1$)")
    ax1.plot(betas, C_opt, color=OKABE["orange"], lw=2.3, label=r"Sharp $C_N(\beta)$ ($N \geq 2$)")

    c_at_1 = 8.0 * np.sqrt(10.0) / 25.0
    beta1 = 1.0280163065211743
    ax1.scatter([1.0, beta1], [c_at_1, 1.0], color=[OKABE["blue"], OKABE["black"]], zorder=5, s=36)
    ax1.annotate(
        r"$\beta = 1:\ 8\sqrt{10}/25 \approx 1.01193$",
        xy=(1.0, c_at_1),
        xytext=(0.992, 1.031),
        arrowprops=dict(arrowstyle="->", lw=0.9, color=OKABE["blue"]),
        fontsize=8.3,
    )
    ax1.annotate(
        r"$\beta_1 \approx 1.02802$",
        xy=(beta1, 1.0),
        xytext=(1.029, 1.014),
        arrowprops=dict(arrowstyle="->", lw=0.9, color=OKABE["black"]),
        fontsize=8.3,
    )

    ax1.set_xlim(0.95, 1.06)
    ax1.set_ylim(0.985, 1.045)
    ax1.set_xlabel(r"Exponent $\beta$")
    ax1.set_ylabel(r"Constant $C_N(\beta)$")
    ax1.set_title(r"(a) Universal $\beta=1$ law and collapse at $\beta_1$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95)
    ax1.grid(True, alpha=0.22, lw=0.6)

    cs = np.linspace(1.0 / 6.0, 0.5, 400)
    L = 1.5 - cs
    E = 0.5 + 2.0 * cs ** 2
    for beta, lbl, col, ls in [
        (1.00, r"$\beta = 1.00$", OKABE["blue"], "-"),
        (1.02, r"$\beta = 1.02$", OKABE["green"], "--"),
        (beta1, r"$\beta = \beta_1 \approx 1.02802$", OKABE["orange"], "-."),
        (1.04, r"$\beta = 1.04$", OKABE["purple"], ":"),
    ]:
        phi = (L ** beta) * (E ** (1.0 - 0.5 * beta))
        ax2.plot(cs, phi, lw=2.0, ls=ls, color=col, label=lbl)

    ax2.axhline(1.0, color=OKABE["gray"], ls="--", lw=0.9)
    ax2.scatter([0.25, 0.2985109], [25.0 / (8.0 * np.sqrt(10.0)), 1.0], color=[OKABE["blue"], OKABE["orange"]], zorder=5, s=34)
    ax2.set_xlim(1.0 / 6.0, 0.5)
    ax2.set_ylim(0.984, 1.018)
    ax2.set_xlabel(r"Quadratic parameter $c$ on $s=2$ branch")
    ax2.set_ylabel(r"Objective $\Phi_\beta(v_{2,4c})$")
    ax2.set_title(r"(b) First-order tie at $c_1 \approx 0.2985$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95)
    ax2.grid(True, alpha=0.22, lw=0.6)

    fig.tight_layout(w_pad=2.2)
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"fig3_kronecker_collapse.{ext}", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures (PNG + PDF) in", FIG_DIR)

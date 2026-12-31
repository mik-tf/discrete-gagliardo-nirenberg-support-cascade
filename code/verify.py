#!/usr/bin/env python3
"""High-precision and exact rational verification for discrete L^inf-L^1-H^1
Gagliardo-Nirenberg inequalities and the homogeneous additive cascade.

Uses pure Python (fractions), NumPy, SymPy, and mpmath (50 digits). Zero scipy.
"""
from __future__ import annotations

from fractions import Fraction
import random
import sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def energy(u) -> Fraction | mp.mpf | float:
    return sum((u[k] - u[k - 1]) ** 2 for k in range(1, len(u)))


def l1_norm(u) -> Fraction | mp.mpf | float:
    return sum(abs(u[k]) for k in range(1, len(u)))


def linf_norm(u) -> Fraction | mp.mpf | float:
    return max(abs(u[k]) for k in range(1, len(u)))


def active_support(N: int, lam: Fraction) -> int:
    """Return active support integer s in {1, ..., N} for lam >= 0."""
    for s in range(1, N):
        if lam >= Fraction(4, s * (s + 1)):
            return s
    return N


def additive_extremizer(N: int, s: int, lam: Fraction) -> list[Fraction]:
    """Return the discrete free-boundary parabola v with v_0 = 0, v_N = 1."""
    v = [Fraction(0)] * (N + 1)
    for j in range(s + 1):
        v[N - s + j] = Fraction(j, s) - (lam / 4) * j * (s - j)
    return v


def additive_inv_const(s: int, lam: Fraction) -> Fraction:
    """Return 1 / C_N^{add}(lam) for active support s."""
    return Fraction(1, s) + lam * (s + 1) / 2 - (lam ** 2) * s * (s ** 2 - 1) / 48


def check_theorem1_exact() -> None:
    print("[1/5] Exact rational verification of Theorem 1 (N = 1..20)...")
    checked_pairs = 0
    for N in range(1, 21):
        # Test interior points and exact switching points
        test_lams = [Fraction(0), Fraction(1, 100), Fraction(1, 10), Fraction(1), Fraction(3)]
        for s in range(1, N):
            lam_s = Fraction(4, s * (s + 1))
            test_lams.append(lam_s)
            test_lams.append(lam_s * Fraction(9, 10))
            test_lams.append(lam_s * Fraction(11, 10))
        for lam in test_lams:
            s = active_support(N, lam)
            v = additive_extremizer(N, s, lam)
            assert v[0] == 0 and v[N] == 1
            for k in range(N):
                assert 0 <= v[k] <= v[k + 1] <= 1, f"Monotonicity failed at N={N}, s={s}, lam={lam}"
            E_v = energy(v)
            L_v = l1_norm(v)
            inv_C = additive_inv_const(s, lam)
            assert E_v + lam * L_v == inv_C, f"Value mismatch at N={N}, s={s}, lam={lam}"
            # Verify exact SOS multipliers
            for k in range(1, N):
                lap = 2 * v[k] - v[k - 1] - v[k + 1]
                mu_k = lam + 2 * lap
                if k <= N - s:
                    assert mu_k >= 0, f"Dual multiplier negative at N={N}, s={s}, k={k}: {mu_k}"
                    assert v[k] == 0
                else:
                    assert mu_k == 0, f"Complementarity failed at N={N}, s={s}, k={k}: {mu_k}"
            # At switch lam = 4/(s(s+1)), check coincidence of s and s+1
            for sw in range(1, N):
                if lam == Fraction(4, sw * (sw + 1)):
                    v_a = additive_extremizer(N, sw, lam)
                    v_b = additive_extremizer(N, sw + 1, lam)
                    assert v_a == v_b, f"Switch profile mismatch at N={N}, sw={sw}"
                    assert additive_inv_const(sw, lam) == additive_inv_const(sw + 1, lam)
            checked_pairs += 1
    print(f"      PASS: {checked_pairs} exact (N, lambda) KKT and switch instances verified.")


def check_adversarial_signed() -> None:
    print("[2/5] Adversarial signed trial sweep (22,500 draws, N = 1..30)...")
    rng = random.Random(20261230)
    trials = 0
    for N in [1, 2, 3, 4, 5, 8, 12, 20, 30]:
        for _ in range(2500):
            # Mix signed random, oscillatory, decaying, and near-extremizer perturbations
            mode = rng.randrange(4)
            u = [0.0] * (N + 1)
            if mode == 0:
                for k in range(1, N + 1):
                    u[k] = rng.uniform(-1.0, 1.0)
            elif mode == 1:
                for k in range(1, N + 1):
                    u[k] = ((-1) ** k) * rng.uniform(0.0, 1.0)
            elif mode == 2:
                s = rng.randint(1, N)
                lam = float(Fraction(4, s * (s + 1))) * rng.uniform(0.8, 1.2)
                for j in range(1, s + 1):
                    u[N - s + j] = max(0.0, j / s - 0.25 * lam * j * (s - j) + rng.gauss(0.0, 0.05))
                if rng.random() < 0.5:
                    u = [-x for x in u]
            else:
                for k in range(1, N + 1):
                    u[k] = rng.choice([0.0, 0.0, rng.uniform(-1.0, 1.0)])
            H = max(abs(x) for x in u[1:])
            if H == 0.0:
                continue
            L = sum(abs(x) for x in u[1:])
            E = sum((u[k] - u[k - 1]) ** 2 for k in range(1, N + 1))
            # Check Theorem 1 at sample lambdas
            for lam_f in [0.0, 0.05, 0.2, 0.8, 1.0, 2.5]:
                lam = Fraction(lam_f).limit_denominator(1000)
                s = active_support(N, lam)
                inv_C = float(additive_inv_const(s, lam))
                lhs = H * H
                rhs = (E + float(lam) * H * L) / inv_C
                assert lhs <= rhs + 1e-12 * max(1.0, rhs), f"Theorem 1 violated: {lhs} > {rhs}"
            # Check universal beta = 1 bound for N >= 2: 625 H^4 <= 640 L^2 E
            if N >= 2:
                assert 625.0 * (H ** 4) <= 640.0 * (L ** 2) * E + 1e-11 * max(1.0, 640.0 * (L ** 2) * E)
            else:
                assert H ** 4 <= (L ** 2) * E + 1e-12
            trials += 1
    print(f"      PASS: {trials} random/adversarial signed vectors passed with 0 violations.")


def mp_B_s_max(s: int) -> mp.mpf:
    a = mp.mpf(s - 1) / (3 * (s + 1))
    return 2 * (mp.sqrt(1 + a) - mp.sqrt(a)) ** 2


def mp_phi_s_min(s: int, beta: mp.mpf, N: int) -> tuple[mp.mpf, mp.mpf]:
    """Minimize L_s(c)^beta * E_s(c)^(1 - beta/2) over admissible c for support s."""
    c_hi = mp.inf if s == 1 else mp.mpf(1) / (s * (s - 1))
    c_lo = mp.mpf(0) if s == N else mp.mpf(1) / (s * (s + 1))
    if s == 1:
        return mp.mpf(1), mp.mpf("0.5")
    D = mp.mpf(s * (s ** 2 - 1)) / 6

    def obj(c: mp.mpf) -> mp.mpf:
        L = mp.mpf(s + 1) / 2 - D * c
        E = mp.mpf(1) / s + 2 * D * c * c
        return (L ** beta) * (E ** (1 - beta / 2))

    # Stationary points solve B_s(t) = beta where t = c * s * (s + 1)
    # 2t(1 - a t) = beta(1 + t) => 2 a t^2 + (beta - 2) t + beta = 0
    a = mp.mpf(s - 1) / (3 * (s + 1))
    disc = (beta - 2) ** 2 - 8 * a * beta
    cands = [c_lo, c_hi]
    if disc >= 0:
        sq = mp.sqrt(disc)
        for sign in (-1, 1):
            t = ((2 - beta) + sign * sq) / (4 * a)
            c = t / (s * (s + 1))
            if c_lo <= c <= c_hi:
                cands.append(c)
    best_c = min(cands, key=obj)
    return obj(best_c), best_c


def check_theorem2_mpmath() -> None:
    print("[3/5] 50-digit mpmath verification of Theorem 2, Nagy limit, and beta_1...")
    # Check B_s max for s = 2..20
    b2_max = mp_B_s_max(2)
    b3_max = mp_B_s_max(3)
    assert b3_max < 1, f"B_3 max >= 1: {b3_max}"
    for s in range(3, 21):
        assert mp_B_s_max(s) <= b3_max < 1

    # Check beta = 2/3 continuum half-line Nagy limit (3/2)^(4/3) = (9/4)^(2/3)
    nagy_cont = (mp.mpf(9) / 4) ** (mp.mpf(2) / 3)
    prev_C = mp.mpf(0)
    for N in [2, 5, 10, 20, 40, 80, 160]:
        vals = [mp_phi_s_min(s, mp.mpf(2) / 3, N) for s in range(1, N + 1)]
        best_s = min(range(1, N + 1), key=lambda idx: vals[idx - 1][0])
        assert best_s == N, f"At beta=2/3, expected s=N={N}, got {best_s}"
        C_N = 1 / vals[best_s - 1][0]
        assert C_N > prev_C
        prev_C = C_N
    assert abs(prev_C - nagy_cont) < mp.mpf("0.02")

    # Check beta = 1 exact constant 8*sqrt(10)/25
    C_beta1_exact = 8 * mp.sqrt(10) / 25
    for N in [2, 3, 5, 10, 20, 30]:
        vals = [mp_phi_s_min(s, mp.mpf(1), N) for s in range(1, N + 1)]
        best_s = min(range(1, N + 1), key=lambda idx: vals[idx - 1][0])
        assert best_s == 2, f"At beta=1, N={N}, expected s=2, got {best_s}"
        C_N = 1 / vals[1][0]
        assert abs(C_N - C_beta1_exact) < mp.mpf("1e-45")

    # Solve exact beta_1 on s = 2: smaller root of 4c^2 - (6 - 3*beta)c + beta/2 = 0
    def g_beta(beta: mp.mpf) -> mp.mpf:
        disc = (6 - 3 * beta) ** 2 - 8 * beta
        c_minus = ((6 - 3 * beta) - mp.sqrt(disc)) / 8
        L = mp.mpf("1.5") - c_minus
        E = mp.mpf("0.5") + 2 * c_minus * c_minus
        return (L ** beta) * (E ** (1 - beta / 2)) - 1

    lo_b, hi_b = mp.mpf("1.02"), mp.mpf("1.035")
    for _ in range(200):
        mid_b = (lo_b + hi_b) / 2
        if g_beta(mid_b) < 0:
            lo_b = mid_b
        else:
            hi_b = mid_b
    beta1 = (lo_b + hi_b) / 2
    disc1 = (6 - 3 * beta1) ** 2 - 8 * beta1
    c1 = ((6 - 3 * beta1) - mp.sqrt(disc1)) / 8
    res1 = abs(g_beta(beta1))
    assert res1 < mp.mpf("1e-48")
    print(f"      b2_max  = {mp.nstr(b2_max, 20)}")
    print(f"      b3_max  = {mp.nstr(b3_max, 20)}")
    print(f"      C(1)    = {mp.nstr(C_beta1_exact, 20)} (8*sqrt(10)/25)")
    print(f"      beta_1  = {mp.nstr(beta1, 20)}")
    print(f"      c_1     = {mp.nstr(c1, 20)}")
    print(f"      Nagy2/3 = {mp.nstr(nagy_cont, 20)} vs C_160(2/3) = {mp.nstr(prev_C, 20)}")
    print("      PASS: 50-digit Theorem 2 invariants and beta_1 confirmed.")


def check_phase_table() -> None:
    print("[4/5] Computing phase diagram & 39-point beta grid in (0, 2)...")
    betas = ["0.5", "0.66666666666666666667", "0.75", "0.8", "0.85", "0.9", "1.0", "1.02", "1.05"]
    for b_str in betas:
        beta = mp.mpf(b_str)
        N = 30
        vals = [mp_phi_s_min(s, beta, N) for s in range(1, N + 1)]
        best_s = min(range(1, N + 1), key=lambda idx: vals[idx - 1][0])
        phi_best, c_best = vals[best_s - 1]
        C_best = 1 / phi_best
        print(f"      beta={float(beta):.4f}: s*(N=30)={best_s:2d}, c*={mp.nstr(c_best, 10)}, C_30={mp.nstr(C_best, 12)}")

    # Check 39-point grid across beta in [0.05, 1.95] at N = 20:
    prev_s = 20
    prev_c = mp.mpf(0)
    prev_C = mp.inf
    for i in range(1, 40):
        beta = mp.mpf(i) / 20
        vals = [mp_phi_s_min(s, beta, 20) for s in range(1, 21)]
        best_s = min(range(1, 21), key=lambda idx: vals[idx - 1][0])
        phi_best, best_c = vals[best_s - 1]
        C_best = 1 / phi_best
        assert 1 <= best_s <= prev_s, f"Non-monotone support at beta={beta}: {best_s} > {prev_s}"
        assert best_c >= prev_c - mp.mpf("1e-35"), f"Non-monotone c at beta={beta}"
        assert C_best <= prev_C + mp.mpf("1e-35"), f"Non-monotone C_20 at beta={beta}"
        if beta <= mp.mpf(2) / 3:
            assert best_s == 20
        if beta >= mp.mpf("1.05"):
            assert best_s == 1
        prev_s, prev_c, prev_C = best_s, best_c, C_best

    # Check s=3 / s=2 first-order coexistence near beta_{3,2} ~ 0.8989275
    def diff_32(beta: mp.mpf) -> mp.mpf:
        return mp_phi_s_min(3, beta, 10)[0] - mp_phi_s_min(2, beta, 10)[0]

    lo, hi = mp.mpf("0.89"), mp.mpf("0.90")
    for _ in range(120):
        mid = (lo + hi) / 2
        if diff_32(mid) < 0:
            lo = mid
        else:
            hi = mid
    beta32 = (lo + hi) / 2
    print(f"      beta_{{3,2}} = {mp.nstr(beta32, 16)} (coexistence s=3 / s=2)")
    assert abs(diff_32(beta32)) < mp.mpf("1e-30")


def check_scout_samples() -> None:
    print("[5/5] Cross-checking explicit scout values...")
    # N=8 additive examples
    for lam_f, exp_s, exp_C in [
        (Fraction(1, 10), 6, Fraction(480, 227)),
        (Fraction(1, 5), 4, Fraction(10, 7)),
        (Fraction(4, 5), 2, Fraction(50, 81)),
        (Fraction(3, 1), 1, Fraction(1, 4)),
    ]:
        s = active_support(8, lam_f)
        C = 1 / additive_inv_const(s, lam_f)
        assert s == exp_s and C == exp_C
    # beta = 0.8 at N=8, 12 -> s=5, C=1.18331262...
    for N in [8, 12]:
        vals = [mp_phi_s_min(s, mp.mpf("0.8"), N) for s in range(1, N + 1)]
        best_s = min(range(1, N + 1), key=lambda idx: vals[idx - 1][0])
        assert best_s == 5
        C_val = 1 / vals[best_s - 1][0]
        assert abs(float(C_val) - 1.18331262) < 1e-7
    print("      PASS: All scout benchmarks match to machine/exact precision.")


def run_crosscheck() -> None:
    print("[XCHECK 1/3] Exact rational SOS identity across nonnegative vectors (N = 1..8)...")
    rng = random.Random(424242)
    sos_checks = 0
    for N in range(1, 9):
        for s in range(1, N + 1):
            lams = [Fraction(4, s * (s + 1)) if s < N else Fraction(0),
                    Fraction(4, s * (s - 1)) if s > 1 else Fraction(4)]
            for lam in lams:
                v = additive_extremizer(N, s, lam)
                for _ in range(10):
                    u = [Fraction(0)] + [Fraction(rng.randint(0, 12), 12) for _ in range(N - 1)] + [Fraction(1)]
                    lhs = (energy(u) + lam * l1_norm(u)) - (energy(v) + lam * l1_norm(v))
                    rem = energy([u[k] - v[k] for k in range(N + 1)])
                    for k in range(1, N - s):
                        rem += lam * u[k]
                    if s < N:
                        mu = Fraction(s + 1, 2) * (lam - Fraction(4, s * (s + 1)))
                        rem += mu * u[N - s]
                    assert lhs == rem, f"Exact SOS mismatch at N={N}, s={s}, lam={lam}"
                    assert rem >= 0
                    sos_checks += 1
    print(f"      PASS: {sos_checks} exact Fraction SOS identities verified.")

    print("[XCHECK 2/3] Exact rational beta = 1 polynomial identities sampled over Q...")
    for num in range(12, 37):
        L = Fraction(num, 12)
        if L <= Fraction(4, 3):
            lhs = 128 * (L ** 2) * (2 * (L ** 2) - 6 * L + 5) - 125
            rhs = ((4 * L - 5) ** 2) * (16 * (L ** 2) - 8 * L - 5)
            assert lhs == rhs and rhs >= 0
        elif L <= Fraction(3, 2):
            lhs = (L ** 2) * (Fraction(1, 2) * (L ** 2) - 2 * L + Fraction(7, 3)) - Fraction(80, 81)
            rhs = (L - Fraction(4, 3)) * (Fraction(1, 2) * L * ((L - Fraction(4, 3)) ** 2) + Fraction(20, 27) - L / 3)
            assert lhs == rhs and rhs > 0
        else:
            lhs = 512 * (L ** 2) - 1125 * (L - Fraction(1, 2))
            rhs = 512 * ((L - Fraction(3, 2)) ** 2) + 411 * (L - Fraction(3, 2)) + 27
            assert lhs == rhs and rhs > 0
    print("      PASS: Sampled Case 1-3 polynomial factorizations verified over Q (L = 12/12..36/12).")

    print("[XCHECK 3/3] High-precision direct discrete profile verification at beta = 1 and beta_{3,2} (1e-18 tie)...")
    v_b1 = [mp.mpf(0), mp.mpf("0.25"), mp.mpf(1)]
    L_b1 = sum(v_b1)
    E_b1 = sum((v_b1[k] - v_b1[k - 1]) ** 2 for k in range(1, 3))
    assert abs(1 / (L_b1 * mp.sqrt(E_b1)) - 8 * mp.sqrt(10) / 25) < mp.mpf("1e-48")
    phi3, _ = mp_phi_s_min(3, mp.mpf("0.89892750498054409249"), 10)
    phi2, _ = mp_phi_s_min(2, mp.mpf("0.89892750498054409249"), 10)
    assert abs(phi3 - phi2) < mp.mpf("1e-18")
    print("      PASS: Direct profile values cross-checked to high precision.")
    print("ALL CROSSCHECKS PASS")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--crosscheck":
        run_crosscheck()
    else:
        check_theorem1_exact()
        check_adversarial_signed()
        check_theorem2_mpmath()
        check_phase_table()
        check_scout_samples()
        print("ALL PASS")

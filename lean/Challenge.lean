import Mathlib

namespace DiscreteGN

noncomputable def energy (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (u k - u (k - 1)) ^ 2

noncomputable def l1Norm (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, |u k|

noncomputable def linfNorm (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  if h : 1 ≤ N then
    (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr h) (fun k => |u k|)
  else 0

noncomputable def parabolaProfile (N s : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  if k ≤ N - s then 0
  else
    let j : ℝ := ((k - (N - s) : ℕ) : ℝ)
    j / (s : ℝ) - (lam / 4) * j * ((s : ℝ) - j)

noncomputable def invCAdd (s : ℕ) (lam : ℝ) : ℝ :=
  1 / (s : ℝ) + lam * ((s : ℝ) + 1) / 2 - lam ^ 2 * (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 48

theorem additive_free_boundary_cascade
    (N s : ℕ) (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam_lo : s < N → 4 / ((s : ℝ) * ((s : ℝ) + 1)) ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1)))
    (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    linfNorm N u ^ 2 * invCAdd s lam ≤ energy N u + lam * linfNorm N u * l1Norm N u := by
  sorry

theorem additive_extremizer_attains
    (N s : ℕ) (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1))) :
    parabolaProfile N s lam 0 = 0 ∧
      linfNorm N (parabolaProfile N s lam) = 1 ∧
      l1Norm N (parabolaProfile N s lam) =
        ((s : ℝ) + 1) / 2 - lam * (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 24 ∧
      energy N (parabolaProfile N s lam) =
        1 / (s : ℝ) + lam ^ 2 * (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 48 ∧
      energy N (parabolaProfile N s lam) +
        lam * linfNorm N (parabolaProfile N s lam) * l1Norm N (parabolaProfile N s lam) =
          invCAdd s lam := by
  sorry

theorem additive_switch_coincidence
    (N s : ℕ) (hs1 : 1 ≤ s) (hsN : s < N) (k : ℕ) (hk : k ≤ N)
    (lam : ℝ) (hlam : lam = 4 / ((s : ℝ) * ((s : ℝ) + 1))) :
    parabolaProfile N s lam k = parabolaProfile N (s + 1) lam k ∧
      invCAdd s lam = invCAdd (s + 1) lam := by
  sorry

theorem gn_beta_one_universal_sharp
    (N : ℕ) (hN : 2 ≤ N) (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    625 * linfNorm N u ^ 4 ≤ 640 * l1Norm N u ^ 2 * energy N u := by
  sorry

theorem gn_beta_one_attained
    (N : ℕ) (hN : 2 ≤ N) :
    parabolaProfile N 2 1 0 = 0 ∧
      linfNorm N (parabolaProfile N 2 1) = 1 ∧
      l1Norm N (parabolaProfile N 2 1) = 5 / 4 ∧
      energy N (parabolaProfile N 2 1) = 5 / 8 ∧
      625 * linfNorm N (parabolaProfile N 2 1) ^ 4 =
        640 * l1Norm N (parabolaProfile N 2 1) ^ 2 * energy N (parabolaProfile N 2 1) := by
  sorry

theorem b_s_lt_one_barrier
    (s : ℕ) (hs : 3 ≤ s) (t : ℝ) :
    2 * t * (1 - ((s : ℝ) - 1) / (3 * ((s : ℝ) + 1)) * t) < 1 + t := by
  sorry

end DiscreteGN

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

lemma energy_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ energy N u := by
  unfold energy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma l1Norm_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ l1Norm N u := by
  unfold l1Norm
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma linfNorm_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ linfNorm N u := by
  unfold linfNorm
  split_ifs with h
  · obtain ⟨k, hk⟩ := Finset.nonempty_Icc.mpr h
    exact le_trans (abs_nonneg (u k)) (Finset.le_sup' (fun k => |u k|) hk)
  · exact le_rfl

lemma abs_le_linfNorm {N : ℕ} {u : ℕ → ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    |u k| ≤ linfNorm N u := by
  unfold linfNorm
  have hN : 1 ≤ N := le_trans (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  split_ifs
  exact Finset.le_sup' (fun k => |u k|) hk

lemma exists_mem_eq_linfNorm {N : ℕ} (hN : 1 ≤ N) (u : ℕ → ℝ) :
    ∃ m ∈ Finset.Icc 1 N, |u m| = linfNorm N u := by
  unfold linfNorm
  split_ifs
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hN) (fun k => |u k|)
  exact ⟨m, hm, heq.symm⟩

end DiscreteGN

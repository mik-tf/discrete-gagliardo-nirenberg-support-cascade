import DiscreteGN.Defs

namespace DiscreteGN

lemma sum_Icc_one (s : ℕ) : (∑ _j ∈ Finset.Icc 1 s, (1 : ℝ)) = (s : ℝ) := by
  simp [Nat.card_Icc]

lemma sum_Icc_coe (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, (j : ℝ) = (s : ℝ) * ((s : ℝ) + 1) / 2 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

lemma sum_Icc_sq_coe (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, (j : ℝ) ^ 2 =
      (s : ℝ) * ((s : ℝ) + 1) * (2 * (s : ℝ) + 1) / 6 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

lemma sum_Icc_mul_sub (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, (j : ℝ) * ((s : ℝ) - (j : ℝ)) =
      (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 6 := by
  have h1 :
      ∑ j ∈ Finset.Icc 1 s, (j : ℝ) * ((s : ℝ) - (j : ℝ)) =
        (s : ℝ) * (∑ j ∈ Finset.Icc 1 s, (j : ℝ)) -
          ∑ j ∈ Finset.Icc 1 s, (j : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [h1, sum_Icc_coe, sum_Icc_sq_coe]
  ring

private noncomputable def fPoly (s : ℕ) (lam : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / (s : ℝ) - (lam / 4) * (j : ℝ) * ((s : ℝ) - (j : ℝ))

private lemma parabolaProfile_eq_fPoly {N s : ℕ} (lam : ℝ) {k : ℕ} (hk : N - s ≤ k) :
    parabolaProfile N s lam k = fPoly s lam (k - (N - s)) := by
  unfold parabolaProfile fPoly
  split_ifs with h
  · have : k - (N - s) = 0 := by omega
    rw [this]
    simp
  · rfl

lemma parabolaProfile_zero_left {N s : ℕ} (_hs : s ≤ N) (lam : ℝ) :
    parabolaProfile N s lam 0 = 0 := by
  unfold parabolaProfile
  split_ifs
  · rfl
  · omega

lemma parabolaProfile_at_N {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) (lam : ℝ) :
    parabolaProfile N s lam N = 1 := by
  rw [parabolaProfile_eq_fPoly lam (Nat.sub_le N s)]
  have hNs : N - (N - s) = s := by omega
  rw [hNs]
  unfold fPoly
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs0]
  ring

lemma parabolaProfile_nonneg {N s : ℕ} (_hs1 : 1 ≤ s) (hsN : s ≤ N)
    {lam : ℝ} (_hlam0 : 0 ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1)))
    {k : ℕ} (hk : k ≤ N) :
    0 ≤ parabolaProfile N s lam k := by
  unfold parabolaProfile
  split_ifs with h
  · exact le_rfl
  · set j := k - (N - s)
    have hj1 : 1 ≤ j := by omega
    have hj_le : j ≤ s := by omega
    by_cases hs_eq : s = 1
    · have hj_eq : j = 1 := by omega
      subst hs_eq
      simp [hj_eq]
    · have hs_gt : 1 < s := by omega
      have hhi := hlam_hi hs_gt
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
        have : (1 : ℝ) < s := by exact_mod_cast hs_gt
        linarith
      have h_sub_le : (s : ℝ) - (j : ℝ) ≤ (s : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith
      have h_prod : lam * ((s : ℝ) - (j : ℝ)) ≤ 4 / (s : ℝ) := by
        calc
          lam * ((s : ℝ) - (j : ℝ))
              ≤ (4 / ((s : ℝ) * ((s : ℝ) - 1))) * ((s : ℝ) - (j : ℝ)) :=
                mul_le_mul_of_nonneg_right hhi (by
                  have : (j : ℝ) ≤ s := by exact_mod_cast hj_le
                  linarith)
          _ ≤ (4 / ((s : ℝ) * ((s : ℝ) - 1))) * ((s : ℝ) - 1) :=
                mul_le_mul_of_nonneg_left h_sub_le (div_nonneg (by norm_num) (mul_nonneg hs_pos.le hs1_pos.le))
          _ = 4 / (s : ℝ) := by field_simp [hs_pos.ne', hs1_pos.ne']
      have h_div4 : (lam / 4) * ((s : ℝ) - (j : ℝ)) ≤ 1 / (s : ℝ) := by
        have h4 : (4 : ℝ) / (s : ℝ) = 4 * (1 / (s : ℝ)) := by ring
        linarith
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hmain : 0 ≤ (j : ℝ) * (1 / (s : ℝ) - (lam / 4) * ((s : ℝ) - (j : ℝ))) :=
        mul_nonneg hj_nn (sub_nonneg.mpr h_div4)
      linarith [show (j : ℝ) / (s : ℝ) - (lam / 4) * (j : ℝ) * ((s : ℝ) - (j : ℝ)) =
          (j : ℝ) * (1 / (s : ℝ) - (lam / 4) * ((s : ℝ) - (j : ℝ))) from by ring]

lemma parabolaProfile_le_one {N s : ℕ} (hs1 : 1 ≤ s) (_hsN : s ≤ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam) {k : ℕ} (hk : k ≤ N) :
    parabolaProfile N s lam k ≤ 1 := by
  unfold parabolaProfile
  split_ifs with h
  · norm_num
  · set j := k - (N - s)
    have hj_le : j ≤ s := by omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_le_r : (j : ℝ) ≤ s := by exact_mod_cast hj_le
    have h1 : (j : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr hj_le_r
    have h2 : 0 ≤ (lam / 4) * (j : ℝ) * ((s : ℝ) - (j : ℝ)) := by
      refine mul_nonneg (mul_nonneg (by linarith) hj_nn) (by linarith)
    linarith

lemma parabolaProfile_linf {N s : ℕ} (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1))) :
    linfNorm N (parabolaProfile N s lam) = 1 := by
  apply le_antisymm
  · unfold linfNorm
    split_ifs
    refine Finset.sup'_le _ _ (fun k hk => ?_)
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    rw [abs_of_nonneg (parabolaProfile_nonneg hs1 hsN hlam0 hlam_hi hk_le)]
    exact parabolaProfile_le_one hs1 hsN hlam0 hk_le
  · have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
    have hle := abs_le_linfNorm (u := parabolaProfile N s lam) hmem
    rw [parabolaProfile_at_N hs1 hsN lam, abs_one] at hle
    exact hle

lemma sum_Icc_shift (a b : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (a + 1) (a + b), g (k - a) = ∑ j ∈ Finset.Icc 1 b, g j := by
  refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    rfl

lemma sum_Icc_split {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 b, g k =
      (∑ k ∈ Finset.Icc 1 a, g k) + ∑ k ∈ Finset.Icc (a + 1) b, g k := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ n ih =>
    by_cases h_eq : a = n + 1
    · subst h_eq
      rw [Finset.Icc_eq_empty (by omega : ¬ n + 1 + 1 ≤ n + 1)]
      simp
    · have han : a ≤ n := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ n + 1)]
      rw [ih han]
      ring

lemma parabolaProfile_l1 {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1))) :
    l1Norm N (parabolaProfile N s lam) =
      ((s : ℝ) + 1) / 2 - lam * (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 24 := by
  unfold l1Norm
  have h_abs : ∑ k ∈ Finset.Icc 1 N, |parabolaProfile N s lam k| =
      ∑ k ∈ Finset.Icc 1 N, parabolaProfile N s lam k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact abs_of_nonneg (parabolaProfile_nonneg hs1 hsN hlam0 hlam_hi (Finset.mem_Icc.mp hk).2)
  rw [h_abs, sum_Icc_split (Nat.sub_le N s)]
  have hleft : ∑ k ∈ Finset.Icc 1 (N - s), parabolaProfile N s lam k = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    unfold parabolaProfile
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_Icc.mp hk).2 h
  rw [hleft, zero_add]
  have hNs : N - s + s = N := by omega
  have h_rng : Finset.Icc (N - s + 1) N = Finset.Icc (N - s + 1) (N - s + s) := by rw [hNs]
  rw [h_rng]
  have hright :
      ∑ k ∈ Finset.Icc (N - s + 1) (N - s + s), parabolaProfile N s lam k =
        ∑ j ∈ Finset.Icc 1 s, fPoly s lam j := by
    have hcongr :
        ∑ k ∈ Finset.Icc (N - s + 1) (N - s + s), parabolaProfile N s lam k =
          ∑ k ∈ Finset.Icc (N - s + 1) (N - s + s), fPoly s lam (k - (N - s)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      exact parabolaProfile_eq_fPoly lam (by have := (Finset.mem_Icc.mp hk).1; omega)
    rw [hcongr]
    exact sum_Icc_shift (N - s) s (fPoly s lam)
  rw [hright]
  unfold fPoly
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  have hmul :
      ∑ x ∈ Finset.Icc 1 s, (lam / 4) * (x : ℝ) * ((s : ℝ) - (x : ℝ)) =
        (lam / 4) * ∑ x ∈ Finset.Icc 1 s, (x : ℝ) * ((s : ℝ) - (x : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hmul, sum_Icc_coe, sum_Icc_mul_sub]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs0]
  ring

private lemma fPoly_diff {s : ℕ} (hs1 : 1 ≤ s) (lam : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    fPoly s lam j - fPoly s lam (j - 1) =
      1 / (s : ℝ) + (lam / 4) * (2 * (j : ℝ) - 1 - (s : ℝ)) := by
  unfold fPoly
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjm : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
  rw [hjm]
  field_simp [hs0]
  ring

lemma parabolaProfile_energy {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) (lam : ℝ) :
    energy N (parabolaProfile N s lam) =
      1 / (s : ℝ) + lam ^ 2 * (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 48 := by
  unfold energy
  rw [sum_Icc_split (Nat.sub_le N s)]
  have hleft :
      ∑ k ∈ Finset.Icc 1 (N - s),
        (parabolaProfile N s lam k - parabolaProfile N s lam (k - 1)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_le : k ≤ N - s := (Finset.mem_Icc.mp hk).2
    have hk1_le : k - 1 ≤ N - s := by omega
    unfold parabolaProfile
    split_ifs
    ring
  rw [hleft, zero_add]
  have hNs : N - s + s = N := by omega
  have h_rng : Finset.Icc (N - s + 1) N = Finset.Icc (N - s + 1) (N - s + s) := by rw [hNs]
  rw [h_rng]
  have hcongr :
      ∑ k ∈ Finset.Icc (N - s + 1) (N - s + s),
          (parabolaProfile N s lam k - parabolaProfile N s lam (k - 1)) ^ 2 =
        ∑ k ∈ Finset.Icc (N - s + 1) (N - s + s),
          (fPoly s lam (k - (N - s)) - fPoly s lam (k - (N - s) - 1)) ^ 2 := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : N - s ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk2 : N - s ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [parabolaProfile_eq_fPoly lam hk1, parabolaProfile_eq_fPoly lam hk2]
    have hsub : k - 1 - (N - s) = k - (N - s) - 1 := by omega
    rw [hsub]
  rw [hcongr, sum_Icc_shift (N - s) s (fun j => (fPoly s lam j - fPoly s lam (j - 1)) ^ 2)]
  have hdiff :
      ∑ j ∈ Finset.Icc 1 s, (fPoly s lam j - fPoly s lam (j - 1)) ^ 2 =
        ∑ j ∈ Finset.Icc 1 s,
          (1 / (s : ℝ) + (lam / 4) * (2 * (j : ℝ) - 1 - (s : ℝ))) ^ 2 := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [fPoly_diff hs1 lam (Finset.mem_Icc.mp hj).1]
  rw [hdiff]
  have hexp :
      ∑ j ∈ Finset.Icc 1 s,
          (1 / (s : ℝ) + (lam / 4) * (2 * (j : ℝ) - 1 - (s : ℝ))) ^ 2 =
        (∑ _j ∈ Finset.Icc 1 s, (1 / (s : ℝ) ^ 2 +
          2 * (1 / (s : ℝ)) * (lam / 4) * (-1 - (s : ℝ)) +
          (lam / 4) ^ 2 * (1 + (s : ℝ)) ^ 2)) +
        (4 * (1 / (s : ℝ)) * (lam / 4) - 2 * (lam / 4) ^ 2 * (2 * (1 + (s : ℝ)))) *
          (∑ j ∈ Finset.Icc 1 s, (j : ℝ)) +
        (4 * (lam / 4) ^ 2) * (∑ j ∈ Finset.Icc 1 s, (j : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hexp, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, sum_Icc_coe, sum_Icc_sq_coe]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((s + 1 - 1 : ℕ) : ℝ) = (s : ℝ) := by simp
  rw [hcast]
  field_simp [hs0]
  ring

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
  have hz := parabolaProfile_zero_left hsN lam
  have hinf := parabolaProfile_linf hN hs1 hsN hlam0 hlam_hi
  have hl1 := parabolaProfile_l1 hs1 hsN hlam0 hlam_hi
  have hen := parabolaProfile_energy hs1 hsN lam
  refine ⟨hz, hinf, hl1, hen, ?_⟩
  rw [hen, hinf, hl1]
  unfold invCAdd
  ring

theorem additive_switch_coincidence
    (N s : ℕ) (hs1 : 1 ≤ s) (hsN : s < N) (k : ℕ) (_hk : k ≤ N)
    (lam : ℝ) (hlam : lam = 4 / ((s : ℝ) * ((s : ℝ) + 1))) :
    parabolaProfile N s lam k = parabolaProfile N (s + 1) lam k ∧
      invCAdd s lam = invCAdd (s + 1) lam := by
  subst hlam
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · unfold parabolaProfile
    split_ifs with h1 h2 h3
    · rfl
    · have hsub : k - (N - (s + 1)) = 1 := by omega
      rw [hsub]
      simp only [Nat.cast_one, Nat.cast_add]
      field_simp [hs0, hs1_ne]
      ring
    · omega
    · have hsub : k - (N - (s + 1)) = k - (N - s) + 1 := by omega
      rw [hsub]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hs0, hs1_ne]
      ring
  · unfold invCAdd
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [hs0, hs1_ne]
    ring

private lemma sum_by_parts {N : ℕ} (hN : 1 ≤ N) (v w : ℕ → ℝ) (hw0 : w 0 = 0) (hwN : w N = 0) :
    ∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * (w k - w (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (N - 1), (2 * v k - v (k - 1) - v (k + 1)) * w k := by
  have hsplit1 :
      ∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * (w k - w (k - 1)) =
        (∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * w k) -
          ∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * w (k - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have ha :
      ∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * w k =
        ∑ k ∈ Finset.Icc 1 (N - 1), (v k - v (k - 1)) * w k := by
    have hN' : N - 1 + 1 = N := by omega
    conv_lhs => rw [← hN']
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1)]
    have htop : (v (N - 1 + 1) - v (N - 1 + 1 - 1)) * w (N - 1 + 1) = 0 := by
      rw [hN', hwN, mul_zero]
    rw [htop, add_zero]
  have hb :
      ∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * w (k - 1) =
        ∑ k ∈ Finset.Icc 1 (N - 1), (v (k + 1) - v k) * w k := by
    rw [sum_Icc_split hN]
    have hfirst : ∑ k ∈ Finset.Icc 1 1, (v k - v (k - 1)) * w (k - 1) = 0 := by
      simp [hw0]
    rw [hfirst, zero_add]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub : k - 1 + 1 = k := by omega
      rw [hsub]
  rw [hsplit1, ha, hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma parabolaProfile_lap_cancel {N s : ℕ} (hs1 : 1 ≤ s) (_hsN : s ≤ N) (lam : ℝ)
    {k : ℕ} (hk1 : N - s < k) (_hk2 : k ≤ N - 1) :
    lam + 2 * (2 * parabolaProfile N s lam k - parabolaProfile N s lam (k - 1) -
      parabolaProfile N s lam (k + 1)) = 0 := by
  have hk_ge : N - s ≤ k := by omega
  have hkm_ge : N - s ≤ k - 1 := by omega
  have hkp_ge : N - s ≤ k + 1 := by omega
  rw [parabolaProfile_eq_fPoly lam hk_ge, parabolaProfile_eq_fPoly lam hkm_ge,
    parabolaProfile_eq_fPoly lam hkp_ge]
  set j := k - (N - s)
  have hj_sub : k - 1 - (N - s) = j - 1 := by omega
  have hj_add : k + 1 - (N - s) = j + 1 := by omega
  rw [hj_sub, hj_add]
  have hj1 : 1 ≤ j := by omega
  unfold fPoly
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjm : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hjp : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [hjm, hjp]
  field_simp [hs0]
  ring

private lemma parabolaProfile_entrance_nonneg {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N)
    {lam : ℝ} (hlam_lo : 4 / ((s : ℝ) * ((s : ℝ) + 1)) ≤ lam) :
    0 ≤ lam + 2 * (2 * parabolaProfile N s lam (N - s) -
      parabolaProfile N s lam (N - s - 1) - parabolaProfile N s lam (N - s + 1)) := by
  have h1 : parabolaProfile N s lam (N - s) = 0 := by
    unfold parabolaProfile
    split_ifs <;> [rfl; omega]
  have h2 : parabolaProfile N s lam (N - s - 1) = 0 := by
    unfold parabolaProfile
    split_ifs <;> [rfl; omega]
  have h3 : parabolaProfile N s lam (N - s + 1) = 1 / (s : ℝ) - (lam / 4) * ((s : ℝ) - 1) := by
    rw [parabolaProfile_eq_fPoly lam (by omega)]
    have hsub : N - s + 1 - (N - s) = 1 := by omega
    rw [hsub]
    unfold fPoly
    rw [Nat.cast_one]
    ring
  rw [h1, h2, h3]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hmul : 4 / (s : ℝ) ≤ lam * ((s : ℝ) + 1) := by
    calc
      4 / (s : ℝ) = (4 / ((s : ℝ) * ((s : ℝ) + 1))) * ((s : ℝ) + 1) := by
        field_simp [hs_pos.ne', hs1_pos.ne']
      _ ≤ lam * ((s : ℝ) + 1) := mul_le_mul_of_nonneg_right hlam_lo hs1_pos.le
  have hid : lam + 2 * (2 * 0 - 0 - (1 / (s : ℝ) - lam / 4 * ((s : ℝ) - 1))) =
      (lam * ((s : ℝ) + 1) - 4 / (s : ℝ)) / 2 := by ring
  linarith

private lemma additive_nonneg_unit {N s : ℕ} (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_lo : s < N → 4 / ((s : ℝ) * ((s : ℝ) + 1)) ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1)))
    {u : ℕ → ℝ} (hu0 : u 0 = 0) (huN : u N = 1) (hu_nn : ∀ k, k ≤ N → 0 ≤ u k) :
    invCAdd s lam ≤ energy N u + lam * l1Norm N u := by
  set v := parabolaProfile N s lam
  have hv_att := additive_extremizer_attains N s hN hs1 hsN lam hlam0 hlam_hi
  have hv0 : v 0 = 0 := hv_att.1
  have hvN : v N = 1 := parabolaProfile_at_N hs1 hsN lam
  have hv_cost : energy N v + lam * l1Norm N v = invCAdd s lam := by
    have h4 := hv_att.2.2.2.2
    rw [hv_att.2.1, mul_one] at h4
    exact h4
  have hl1_u : l1Norm N u = ∑ k ∈ Finset.Icc 1 N, u k := by
    unfold l1Norm
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact abs_of_nonneg (hu_nn k (Finset.mem_Icc.mp hk).2)
  have hl1_v : l1Norm N v = ∑ k ∈ Finset.Icc 1 N, v k := by
    unfold l1Norm
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact abs_of_nonneg (parabolaProfile_nonneg hs1 hsN hlam0 hlam_hi (Finset.mem_Icc.mp hk).2)
  set w : ℕ → ℝ := fun k => u k - v k
  have hw0 : w 0 = 0 := by simp [w, hu0, hv0]
  have hwN : w N = 0 := by simp [w, huN, hvN]
  have hE_expand : energy N u - energy N v =
      energy N w + 2 * ∑ k ∈ Finset.Icc 1 N, (v k - v (k - 1)) * (w k - w (k - 1)) := by
    unfold energy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [w]
    ring
  have hSBP := sum_by_parts hN v w hw0 hwN
  have hl1_diff : l1Norm N u - l1Norm N v = ∑ k ∈ Finset.Icc 1 (N - 1), w k := by
    rw [hl1_u, hl1_v, ← Finset.sum_sub_distrib]
    have hN1 : N - 1 + 1 = N := by omega
    conv_lhs => rw [← hN1]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1)]
    have htop : u (N - 1 + 1) - v (N - 1 + 1) = 0 := by
      rw [hN1, huN, hvN, sub_self]
    rw [htop, add_zero]
  have h_identity :
      (energy N u + lam * l1Norm N u) - (energy N v + lam * l1Norm N v) =
        energy N w + ∑ k ∈ Finset.Icc 1 (N - 1),
          (lam + 2 * (2 * v k - v (k - 1) - v (k + 1))) * w k := by
    calc
      (energy N u + lam * l1Norm N u) - (energy N v + lam * l1Norm N v)
          = (energy N u - energy N v) + lam * (l1Norm N u - l1Norm N v) := by ring
      _ = energy N w + 2 * ∑ k ∈ Finset.Icc 1 (N - 1), (2 * v k - v (k - 1) - v (k + 1)) * w k +
            lam * ∑ k ∈ Finset.Icc 1 (N - 1), w k := by rw [hE_expand, hSBP, hl1_diff]
      _ = energy N w + ∑ k ∈ Finset.Icc 1 (N - 1),
            (lam + 2 * (2 * v k - v (k - 1) - v (k + 1))) * w k := by
          rw [Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => by ring)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
      (lam + 2 * (2 * v k - v (k - 1) - v (k + 1))) * w k := by
    refine Finset.sum_nonneg (fun k hk => ?_)
    have hk_mem := Finset.mem_Icc.mp hk
    by_cases hgt : N - s < k
    · have hzero := parabolaProfile_lap_cancel hs1 hsN lam hgt hk_mem.2
      change (lam + 2 * (2 * parabolaProfile N s lam k - parabolaProfile N s lam (k - 1) -
        parabolaProfile N s lam (k + 1))) * w k ≥ 0
      rw [hzero, zero_mul]
    · have hk_le : k ≤ N - s := by omega
      have hv_k : v k = 0 := by
        unfold v parabolaProfile
        split_ifs
        rfl
      have hw_k : w k = u k := by simp [w, hv_k]
      rw [hw_k]
      have hu_k : 0 ≤ u k := hu_nn k (by omega)
      refine mul_nonneg ?_ hu_k
      by_cases heq : k = N - s
      · subst heq
        have hs_lt : s < N := by omega
        exact parabolaProfile_entrance_nonneg hs1 hs_lt (hlam_lo hs_lt)
      · have hlt : k + 1 ≤ N - s := by omega
        have hkm : k - 1 ≤ N - s := by omega
        have h1 : v (k - 1) = 0 := by unfold v parabolaProfile; split_ifs; rfl
        have h2 : v (k + 1) = 0 := by unfold v parabolaProfile; split_ifs; rfl
        rw [hv_k, h1, h2]
        linarith
  have hEw := energy_nonneg N w
  linarith [h_identity, hv_cost]

theorem additive_free_boundary_cascade
    (N s : ℕ) (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam_lo : s < N → 4 / ((s : ℝ) * ((s : ℝ) + 1)) ≤ lam)
    (hlam_hi : 1 < s → lam ≤ 4 / ((s : ℝ) * ((s : ℝ) - 1)))
    (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    linfNorm N u ^ 2 * invCAdd s lam ≤ energy N u + lam * linfNorm N u * l1Norm N u := by
  set H := linfNorm N u
  have hH0 : 0 ≤ H := linfNorm_nonneg N u
  rcases eq_or_lt_of_le hH0 with hHz | hHpos
  · rw [← hHz]
    have hE0 : 0 ≤ energy N u := energy_nonneg N u
    nlinarith
  · obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_linfNorm hN u
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm_mem).2
    set d := N - m
    set uT : ℕ → ℝ := fun k => if k ≤ d then 0 else |u (k - d)| / H
    have huT0 : uT 0 = 0 := by simp [uT]
    have huTN : uT N = 1 := by
      have hNd : ¬ N ≤ d := by omega
      simp [uT, hNd]
      have hsub : N - d = m := by omega
      rw [hsub, hm_eq, div_self hHpos.ne']
    have huT_nn : ∀ k, k ≤ N → 0 ≤ uT k := by
      intro k _
      dsimp [uT]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) hH0
    have hunit := additive_nonneg_unit hN hs1 hsN hlam0 hlam_lo hlam_hi huT0 huTN huT_nn
    have hE_uT : energy N uT ≤ energy N u / H ^ 2 := by
      unfold energy
      rw [sum_Icc_split (Nat.sub_le N m)]
      have hleft : ∑ k ∈ Finset.Icc 1 (N - m), (uT k - uT (k - 1)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk_le : k ≤ d := (Finset.mem_Icc.mp hk).2
        have hk1_le : k - 1 ≤ d := by omega
        simp [uT, hk_le, hk1_le]
      rw [hleft, zero_add]
      have hdm : d + m = N := by omega
      have h_rng : Finset.Icc (d + 1) N = Finset.Icc (d + 1) (d + m) := by rw [hdm]
      rw [h_rng]
      have h_shift :
          ∑ k ∈ Finset.Icc (d + 1) (d + m), (uT k - uT (k - 1)) ^ 2 =
            ∑ j ∈ Finset.Icc 1 m, (|u j| - |u (j - 1)|) ^ 2 / H ^ 2 := by
        have hcongr :
            ∑ k ∈ Finset.Icc (d + 1) (d + m), (uT k - uT (k - 1)) ^ 2 =
              ∑ k ∈ Finset.Icc (d + 1) (d + m),
                (|u (k - d)| - |u (k - d - 1)|) ^ 2 / H ^ 2 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkd : ¬ k ≤ d := by have := (Finset.mem_Icc.mp hk).1; omega
          dsimp [uT]
          by_cases hk1 : k - 1 ≤ d
          · simp only [hkd, hk1, ↓reduceIte]
            have hsub : k - d - 1 = 0 := by omega
            rw [hsub, hu0, abs_zero]
            ring
          · simp only [hkd, hk1, ↓reduceIte]
            have hsub : k - 1 - d = k - d - 1 := by omega
            rw [hsub]
            ring
        rw [hcongr]
        exact sum_Icc_shift d m (fun j => (|u j| - |u (j - 1)|) ^ 2 / H ^ 2)
      rw [h_shift, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg H)
      calc
        ∑ j ∈ Finset.Icc 1 m, (|u j| - |u (j - 1)|) ^ 2
            ≤ ∑ j ∈ Finset.Icc 1 m, (u j - u (j - 1)) ^ 2 := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have h_abs : |(|u j| - |u (j - 1)|)| ≤ |u j - u (j - 1)| :=
                abs_abs_sub_abs_le_abs_sub (u j) (u (j - 1))
              have hsq : |(|u j| - |u (j - 1)|)| ^ 2 ≤ |u j - u (j - 1)| ^ 2 := by
                nlinarith [abs_nonneg (|u j| - |u (j - 1)|)]
              simpa [sq_abs] using hsq
        _ ≤ ∑ j ∈ Finset.Icc 1 N, (u j - u (j - 1)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN)
                (fun _ _ _ => sq_nonneg _)
    have hL_uT : l1Norm N uT ≤ l1Norm N u / H := by
      unfold l1Norm
      rw [sum_Icc_split (Nat.sub_le N m)]
      have hleft : ∑ k ∈ Finset.Icc 1 (N - m), |uT k| = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk_le : k ≤ d := (Finset.mem_Icc.mp hk).2
        simp [uT, hk_le]
      rw [hleft, zero_add]
      have hdm : d + m = N := by omega
      have h_rng : Finset.Icc (d + 1) N = Finset.Icc (d + 1) (d + m) := by rw [hdm]
      rw [h_rng]
      have h_shift :
          ∑ k ∈ Finset.Icc (d + 1) (d + m), |uT k| = ∑ j ∈ Finset.Icc 1 m, |u j| / H := by
        have hcongr :
            ∑ k ∈ Finset.Icc (d + 1) (d + m), |uT k| =
              ∑ k ∈ Finset.Icc (d + 1) (d + m), |u (k - d)| / H := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkd : ¬ k ≤ d := by have := (Finset.mem_Icc.mp hk).1; omega
          dsimp [uT]
          simp only [hkd, ↓reduceIte, abs_div, abs_abs, abs_of_pos hHpos]
        rw [hcongr]
        exact sum_Icc_shift d m (fun j => |u j| / H)
      rw [h_shift, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hH0
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN)
        (fun _ _ _ => abs_nonneg _)
    have hcomb : invCAdd s lam ≤ energy N u / H ^ 2 + lam * (l1Norm N u / H) :=
      le_trans hunit (add_le_add hE_uT (mul_le_mul_of_nonneg_left hL_uT hlam0))
    have hH2pos : 0 < H ^ 2 := sq_pos_of_pos hHpos
    have hmul := mul_le_mul_of_nonneg_left hcomb hH2pos.le
    calc
      H ^ 2 * invCAdd s lam
          ≤ H ^ 2 * (energy N u / H ^ 2 + lam * (l1Norm N u / H)) := hmul
      _ = energy N u + lam * H * l1Norm N u := by
          field_simp [hHpos.ne']

end DiscreteGN

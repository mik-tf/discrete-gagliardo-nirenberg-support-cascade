import DiscreteGN.Additive

namespace DiscreteGN

theorem b_s_lt_one_barrier (s : ℕ) (hs : 3 ≤ s) (t : ℝ) :
    2 * t * (1 - ((s : ℝ) - 1) / (3 * ((s : ℝ) + 1)) * t) < 1 + t := by
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [← sub_pos]
  have hid :
      1 + t - 2 * t * (1 - ((s : ℝ) - 1) / (3 * ((s : ℝ) + 1)) * t) =
        (2 * ((s : ℝ) - 1) * t ^ 2 - 3 * ((s : ℝ) + 1) * t + 3 * ((s : ℝ) + 1)) /
          (3 * ((s : ℝ) + 1)) := by
    field_simp [hs1.ne']
    ring
  rw [hid]
  refine div_pos ?_ (by positivity)
  have hsq :
      8 * ((s : ℝ) - 1) *
          (2 * ((s : ℝ) - 1) * t ^ 2 - 3 * ((s : ℝ) + 1) * t + 3 * ((s : ℝ) + 1)) =
        (4 * ((s : ℝ) - 1) * t - 3 * ((s : ℝ) + 1)) ^ 2 +
          3 * ((s : ℝ) + 1) * (5 * (s : ℝ) - 11) := by
    ring
  have hpos_num : 0 < (4 * ((s : ℝ) - 1) * t - 3 * ((s : ℝ) + 1)) ^ 2 +
      3 * ((s : ℝ) + 1) * (5 * (s : ℝ) - 11) := by
    have h1 : 0 ≤ (4 * ((s : ℝ) - 1) * t - 3 * ((s : ℝ) + 1)) ^ 2 := sq_nonneg _
    have h2 : 0 < 3 * ((s : ℝ) + 1) * (5 * (s : ℝ) - 11) := by nlinarith
    linarith
  have hc : 0 < 8 * ((s : ℝ) - 1) := by linarith
  nlinarith

private lemma poly_step_three_halves (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (a ^ 3 - b ^ 3) ^ 2 ≤ (9 / 8 : ℝ) * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 := by
  rw [← sub_nonneg]
  have hid :
      (9 / 8 : ℝ) * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 - (a ^ 3 - b ^ 3) ^ 2 =
        (1 / 8 : ℝ) * (a - b) ^ 4 * (a ^ 2 + 4 * a * b + b ^ 2) := by
    ring
  rw [hid]
  have h1 : 0 ≤ (1 / 8 : ℝ) * (a - b) ^ 4 := by positivity
  have h2 : 0 ≤ a ^ 2 + 4 * a * b + b ^ 2 := by nlinarith
  exact mul_nonneg h1 h2

private lemma sum_Icc_shift_one {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ k ∈ Finset.Icc 1 N, g (k - 1) = ∑ k ∈ Finset.Icc 1 (N - 1), g k := by
  have hsplit : ∑ k ∈ Finset.Icc 1 N, g (k - 1) =
      (∑ k ∈ Finset.Icc 1 1, g (k - 1)) + ∑ k ∈ Finset.Icc 2 N, g (k - 1) := by
    clear hg0
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
        rw [ih (by omega)]
        ring
  rw [hsplit]
  have hfirst : ∑ k ∈ Finset.Icc 1 1, g (k - 1) = 0 := by simp [hg0]
  rw [hfirst, zero_add]
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _; rfl

private lemma discrete_three_halves_bound {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ → ℝ} (hu0 : u 0 = 0) (huN : u N = 1) (hu_nn : ∀ k, k ≤ N → 0 ≤ u k) :
    4 ≤ 9 * (l1Norm N u - 1 / 2) * energy N u := by
  have hl1_u : l1Norm N u = ∑ k ∈ Finset.Icc 1 N, u k := by
    unfold l1Norm
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact abs_of_nonneg (hu_nn k (Finset.mem_Icc.mp hk).2)
  have hsum_avg : ∑ k ∈ Finset.Icc 1 N, (u k + u (k - 1)) / 2 = l1Norm N u - 1 / 2 := by
    rw [hl1_u]
    have hsplit :
        ∑ k ∈ Finset.Icc 1 N, (u k + u (k - 1)) / 2 =
          ((∑ k ∈ Finset.Icc 1 N, u k) + ∑ k ∈ Finset.Icc 1 N, u (k - 1)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    rw [hsplit, sum_Icc_shift_one hN u hu0]
    have hright : ∑ k ∈ Finset.Icc 1 N, u k = (∑ k ∈ Finset.Icc 1 (N - 1), u k) + 1 := by
      have hN1 : N - 1 + 1 = N := by omega
      conv_lhs => rw [← hN1]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1), hN1, huN]
    linarith
  set r : ℕ → ℝ := fun k => Real.sqrt (u k)
  have hr_sq : ∀ k, k ≤ N → r k ^ 2 = u k := fun k hk => Real.sq_sqrt (hu_nn k hk)
  have hr0 : r 0 = 0 := by simp [r, hu0]
  have hrN : r N = 1 := by simp [r, huN]
  have htel : ∑ k ∈ Finset.Icc 1 N, (r k ^ 3 - r (k - 1) ^ 3) = 1 := by
    have htel_aux : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (r k ^ 3 - r (k - 1) ^ 3) = r m ^ 3 - r 0 ^ 3 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
        simp only [Nat.add_sub_cancel]
        ring
    rw [htel_aux N, hr0, hrN]
    norm_num
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      |r k ^ 3 - r (k - 1) ^ 3| ≤ (3 / 2 : ℝ) * Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)| := by
    intro k hk
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hkm_le : k - 1 ≤ N := by omega
    have hpoly := poly_step_three_halves (r k) (r (k - 1)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hr_sq k hk_le, hr_sq (k - 1) hkm_le] at hpoly
    have hsq_rhs :
        ((3 / 2 : ℝ) * Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|) ^ 2 =
          (9 / 8 : ℝ) * (u k + u (k - 1)) * (u k - u (k - 1)) ^ 2 := by
      have havg_nn : 0 ≤ (u k + u (k - 1)) / 2 := by
        linarith [hu_nn k hk_le, hu_nn (k - 1) hkm_le]
      rw [mul_pow, mul_pow, Real.sq_sqrt havg_nn, sq_abs]
      ring
    have hsq_le : |r k ^ 3 - r (k - 1) ^ 3| ^ 2 ≤
        ((3 / 2 : ℝ) * Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|) ^ 2 := by
      rw [sq_abs, hsq_rhs]
      exact hpoly
    have hrhs_nn : 0 ≤ (3 / 2 : ℝ) * Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)| := by
      positivity
    nlinarith [sq_nonneg (|r k ^ 3 - r (k - 1) ^ 3| -
      (3 / 2 : ℝ) * Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|),
      abs_nonneg (r k ^ 3 - r (k - 1) ^ 3)]
  have hsum_le : 1 ≤ (3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
      Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)| := by
    calc
      (1 : ℝ) = |∑ k ∈ Finset.Icc 1 N, (r k ^ 3 - r (k - 1) ^ 3)| := by rw [htel, abs_one]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, |r k ^ 3 - r (k - 1) ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (3 / 2 : ℝ) * Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)| :=
          Finset.sum_le_sum hstep
      _ = (3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun k => Real.sqrt ((u k + u (k - 1)) / 2)) (fun k => |u k - u (k - 1)|)
  have hcs1 : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt ((u k + u (k - 1)) / 2)) ^ 2 = l1Norm N u - 1 / 2 := by
    rw [← hsum_avg]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    exact Real.sq_sqrt (by linarith [hu_nn k hk_le, hu_nn (k - 1) (by omega)])
  have hcs2 : ∑ k ∈ Finset.Icc 1 N, |u k - u (k - 1)| ^ 2 = energy N u := by
    unfold energy
    refine Finset.sum_congr rfl (fun k _ => sq_abs _)
  rw [hcs1, hcs2] at hcs
  have hsq_1 : 1 ≤ (9 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 N,
      Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|) ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|) ^ 2 := by
      nlinarith
    linarith [show ((3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|) ^ 2 =
        (9 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 N,
          Real.sqrt ((u k + u (k - 1)) / 2) * |u k - u (k - 1)|) ^ 2 from by ring]
  nlinarith

private lemma beta_one_unit_N2 {u : ℕ → ℝ} (hu0 : u 0 = 0) (hu2 : u 2 = 1) (hu1 : 0 ≤ u 1) :
    125 ≤ 128 * l1Norm 2 u ^ 2 * energy 2 u := by
  have hl1 : l1Norm 2 u = u 1 + 1 := by
    unfold l1Norm
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    simp [abs_of_nonneg hu1, hu2]
  have hen : energy 2 u = u 1 ^ 2 + (1 - u 1) ^ 2 := by
    unfold energy
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    simp [hu0, hu2]
  rw [hl1, hen]
  have hid : 128 * (u 1 + 1) ^ 2 * (u 1 ^ 2 + (1 - u 1) ^ 2) - 125 =
      (4 * u 1 - 1) ^ 2 * (16 * u 1 ^ 2 + 24 * u 1 + 3) := by ring
  nlinarith [sq_nonneg (4 * u 1 - 1)]

private lemma beta_one_unit {N : ℕ} (hN : 2 ≤ N)
    {u : ℕ → ℝ} (hu0 : u 0 = 0) (huN : u N = 1)
    (hu_nn : ∀ k, k ≤ N → 0 ≤ u k) (hu_le : ∀ k, k ≤ N → u k ≤ 1) :
    125 ≤ 128 * l1Norm N u ^ 2 * energy N u := by
  set L := l1Norm N u
  set E := energy N u
  have hinf_eq : linfNorm N u = 1 := by
    apply le_antisymm
    · unfold linfNorm
      split_ifs
      · refine Finset.sup'_le _ _ (fun k hk => ?_)
        have hk_le := (Finset.mem_Icc.mp hk).2
        rw [abs_of_nonneg (hu_nn k hk_le)]
        exact hu_le k hk_le
      · omega
    · have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hle := abs_le_linfNorm (u := u) hmem
      rw [huN, abs_one] at hle
      exact hle
  have hL_ge_1 : 1 ≤ L := by
    have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hle : |u N| ≤ L := Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hmem
    rw [huN, abs_one] at hle
    exact hle
  by_cases hL1 : L ≤ 4 / 3
  · set lam := 6 - 4 * L
    have hlam0 : 0 ≤ lam := by linarith
    have hlam_lo : 2 < N → 4 / ((2 : ℝ) * ((2 : ℝ) + 1)) ≤ lam := fun _ => by norm_num; linarith
    have hlam_hi : 1 < 2 → lam ≤ 4 / ((2 : ℝ) * ((2 : ℝ) - 1)) := fun _ => by norm_num; linarith
    have hadd := additive_free_boundary_cascade N 2 (by omega) (by omega) hN lam hlam0 hlam_lo hlam_hi u hu0
    rw [hinf_eq] at hadd
    have hinv : invCAdd 2 lam = 2 * L ^ 2 - 6 * L + 5 + lam * L := by
      unfold invCAdd lam
      norm_num
      ring
    have hE_ge : 2 * L ^ 2 - 6 * L + 5 ≤ E := by linarith [hadd, hinv]
    have hpoly : 125 ≤ 128 * L ^ 2 * (2 * L ^ 2 - 6 * L + 5) := by
      have hid : 128 * L ^ 2 * (2 * L ^ 2 - 6 * L + 5) - 125 =
          (4 * L - 5) ^ 2 * (16 * L ^ 2 - 8 * L - 5) := by ring
      have hpos : 0 ≤ 16 * L ^ 2 - 8 * L - 5 := by nlinarith
      nlinarith [sq_nonneg (4 * L - 5)]
    nlinarith [sq_nonneg L]
  · by_cases hL2 : L ≤ 3 / 2
    · by_cases hN2 : N = 2
      · subst hN2
        exact beta_one_unit_N2 hu0 huN (hu_nn 1 (by omega))
      · have hN3 : 3 ≤ N := by omega
        set lam := 2 - L
        have hlam0 : 0 ≤ lam := by linarith
        have hlam_lo : 3 < N → 4 / ((3 : ℝ) * ((3 : ℝ) + 1)) ≤ lam := fun _ => by norm_num; linarith
        have hlam_hi : 1 < 3 → lam ≤ 4 / ((3 : ℝ) * ((3 : ℝ) - 1)) := fun _ => by norm_num; linarith
        have hadd := additive_free_boundary_cascade N 3 (by omega) (by omega) hN3 lam hlam0 hlam_lo hlam_hi u hu0
        rw [hinf_eq] at hadd
        have hinv : invCAdd 3 lam = (L ^ 2 / 2 - 2 * L + 7 / 3) + lam * L := by
          unfold invCAdd lam
          norm_num
          ring
        have hE_ge : L ^ 2 / 2 - 2 * L + 7 / 3 ≤ E := by linarith [hadd, hinv]
        have hpoly : 80 / 81 ≤ L ^ 2 * (L ^ 2 / 2 - 2 * L + 7 / 3) := by
          have hid : L ^ 2 * (L ^ 2 / 2 - 2 * L + 7 / 3) - 80 / 81 =
              (L - 4 / 3) * ((1 / 2) * L * (L - 4 / 3) ^ 2 + (20 / 27 - L / 3)) := by ring
          have h1 : 0 ≤ L - 4 / 3 := by linarith
          have h2 : 0 ≤ (1 / 2) * L * (L - 4 / 3) ^ 2 := by positivity
          have h3 : 0 ≤ 20 / 27 - L / 3 := by linarith
          nlinarith
        have h125 : 125 ≤ 128 * L ^ 2 * (L ^ 2 / 2 - 2 * L + 7 / 3) := by linarith
        nlinarith [sq_nonneg L]
    · have h3h := discrete_three_halves_bound (by omega : 1 ≤ N) hu0 huN hu_nn
      have hden_pos : 0 < 9 * (L - 1 / 2) := by linarith
      have h512 : 125 * (9 * (L - 1 / 2)) ≤ 512 * L ^ 2 := by
        have hid : 512 * L ^ 2 - 125 * (9 * (L - 1 / 2)) =
            512 * (L - 3 / 2) ^ 2 + 411 * (L - 3 / 2) + 27 := by ring
        nlinarith [sq_nonneg (L - 3 / 2)]
      nlinarith [mul_le_mul_of_nonneg_left h3h (sq_nonneg L)]

theorem gn_beta_one_universal_sharp
    (N : ℕ) (hN : 2 ≤ N) (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    625 * linfNorm N u ^ 4 ≤ 640 * l1Norm N u ^ 2 * energy N u := by
  set H := linfNorm N u
  have hH0 : 0 ≤ H := linfNorm_nonneg N u
  rcases eq_or_lt_of_le hH0 with hHz | hHpos
  · rw [← hHz]
    have hE0 : 0 ≤ energy N u := energy_nonneg N u
    have hL0 : 0 ≤ l1Norm N u := l1Norm_nonneg N u
    nlinarith [sq_nonneg (l1Norm N u)]
  · obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_linfNorm (by omega : 1 ≤ N) u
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
      intro k _; dsimp [uT]; split_ifs; exact le_rfl; exact div_nonneg (abs_nonneg _) hH0
    have huT_le : ∀ k, k ≤ N → uT k ≤ 1 := by
      intro k hk
      dsimp [uT]
      split_ifs with hkd
      · norm_num
      · rw [div_le_one hHpos]
        have hmem_kd : k - d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact abs_le_linfNorm hmem_kd
    have hunit := beta_one_unit hN huT0 huTN huT_nn huT_le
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
    have hL_sq : l1Norm N uT ^ 2 ≤ (l1Norm N u / H) ^ 2 := by
      have hL0 : 0 ≤ l1Norm N uT := l1Norm_nonneg N uT
      nlinarith
    have hE0 : 0 ≤ energy N uT := energy_nonneg N uT
    have hprod : l1Norm N uT ^ 2 * energy N uT ≤ (l1Norm N u / H) ^ 2 * (energy N u / H ^ 2) :=
      mul_le_mul hL_sq hE_uT hE0 (by positivity)
    have h125 : 125 ≤ 128 * ((l1Norm N u / H) ^ 2 * (energy N u / H ^ 2)) := by
      linarith
    have hH4 : 0 < H ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h125 hH4.le
    have hid : H ^ 4 * (128 * ((l1Norm N u / H) ^ 2 * (energy N u / H ^ 2))) =
        128 * l1Norm N u ^ 2 * energy N u := by
      field_simp [hHpos.ne']
    linarith

theorem gn_beta_one_attained
    (N : ℕ) (hN : 2 ≤ N) :
    parabolaProfile N 2 1 0 = 0 ∧
      linfNorm N (parabolaProfile N 2 1) = 1 ∧
      l1Norm N (parabolaProfile N 2 1) = 5 / 4 ∧
      energy N (parabolaProfile N 2 1) = 5 / 8 ∧
      625 * linfNorm N (parabolaProfile N 2 1) ^ 4 =
        640 * l1Norm N (parabolaProfile N 2 1) ^ 2 * energy N (parabolaProfile N 2 1) := by
  have hatt := additive_extremizer_attains N 2 (by omega) (by omega) hN 1 (by norm_num)
    (fun _ => by norm_num)
  have hz := hatt.1
  have hinf := hatt.2.1
  have hl1 : l1Norm N (parabolaProfile N 2 1) = 5 / 4 := by
    rw [hatt.2.2.1]
    norm_num
  have hen : energy N (parabolaProfile N 2 1) = 5 / 8 := by
    rw [hatt.2.2.2.1]
    norm_num
  refine ⟨hz, hinf, hl1, hen, ?_⟩
  rw [hinf, hl1, hen]
  norm_num

end DiscreteGN

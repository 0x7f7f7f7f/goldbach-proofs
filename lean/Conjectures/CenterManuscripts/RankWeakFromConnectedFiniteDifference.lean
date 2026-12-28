import Mathlib
theorem fdSumSplit (f g : ℕ → ℂ) : ∀ n : ℕ,
    ∑ t ∈ Finset.range n, (f t + g t) =
      (∑ t ∈ Finset.range n, f t) + ∑ t ∈ Finset.range n, g t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring
theorem fdBinom (x : ℂ) : ∀ m : ℕ, (x + 1) ^ m =
    ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℂ) * x ^ t := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have step1 : (∑ t ∈ Finset.range (m + 1),
          (Nat.choose m t : ℂ) * x ^ t) * (x + 1) =
        (∑ t ∈ Finset.range (m + 1),
          (Nat.choose m t : ℂ) * x ^ (t + 1)) +
        ∑ t ∈ Finset.range (m + 1),
          (Nat.choose m t : ℂ) * x ^ t := by
      rw [Finset.sum_mul]
      calc ∑ t ∈ Finset.range (m + 1),
            ((Nat.choose m t : ℂ) * x ^ t) * (x + 1)
          = ∑ t ∈ Finset.range (m + 1),
            ((Nat.choose m t : ℂ) * x ^ (t + 1) +
              (Nat.choose m t : ℂ) * x ^ t) :=
            Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ t ∈ Finset.range (m + 1),
              (Nat.choose m t : ℂ) * x ^ (t + 1)) +
            ∑ t ∈ Finset.range (m + 1),
              (Nat.choose m t : ℂ) * x ^ t :=
            fdSumSplit _ _ _
    have step2 : ∑ t ∈ Finset.range (m + 1 + 1),
          (Nat.choose (m + 1) t : ℂ) * x ^ t =
        1 + ∑ t ∈ Finset.range (m + 1),
          ((Nat.choose m t : ℂ) + (Nat.choose m (t + 1) : ℂ)) *
            x ^ (t + 1) := by
      rw [Finset.sum_range_succ']
      have hcongr : ∑ t ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (t + 1) : ℂ) * x ^ (t + 1) =
          ∑ t ∈ Finset.range (m + 1),
            ((Nat.choose m t : ℂ) + (Nat.choose m (t + 1) : ℂ)) *
              x ^ (t + 1) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      rw [hcongr]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      ring
    have step3 : ∑ t ∈ Finset.range (m + 1),
          (Nat.choose m t : ℂ) * x ^ t =
        1 + ∑ t ∈ Finset.range (m + 1),
          (Nat.choose m (t + 1) : ℂ) * x ^ (t + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hlast : (Nat.choose m (m + 1) : ℂ) * x ^ (m + 1) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
        simp
      rw [hlast]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        zero_add]
      ring
    rw [pow_succ, ih, step1, step3, step2]
    have hcongr : (∑ t ∈ Finset.range (m + 1),
          ((Nat.choose m t : ℂ) + (Nat.choose m (t + 1) : ℂ)) *
            x ^ (t + 1)) =
        ∑ t ∈ Finset.range (m + 1),
          ((Nat.choose m t : ℂ) * x ^ (t + 1) +
            (Nat.choose m (t + 1) : ℂ) * x ^ (t + 1)) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [hcongr, show ∀ a b : ℂ, a + (1 + b) = 1 + (a + b) from
      fun a b => by ring, ← fdSumSplit]
def fdT (n m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ m
theorem fdTSucc (n m : ℕ) : fdT (n + 1) m =
    fdT n m - ∑ t ∈ Finset.range (m + 1),
      (Nat.choose m t : ℂ) * fdT n t := by
  have hA : (∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * ((j : ℂ) + 1) ^ m) =
      ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℂ) * fdT n t := by
    have hexp : ∀ j : ℕ, ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
          ((j : ℂ) + 1) ^ m =
        ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℂ) *
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ t) := by
      intro j
      rw [fdBinom (j : ℂ) m, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    rfl
  have hB : (∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * (Nat.choose n (j + 1) : ℂ)) *
          ((j : ℂ) + 1) ^ m) =
      - (fdT n m - (0 : ℂ) ^ m) := by
    have hfd : fdT n m = (∑ j ∈ Finset.range n,
          ((-1 : ℂ) ^ (j + 1) * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) + (0 : ℂ) ^ m := by
      unfold fdT
      rw [Finset.sum_range_succ']
      have hcongr : ∑ j ∈ Finset.range n,
            ((-1 : ℂ) ^ (j + 1) * (Nat.choose n (j + 1) : ℂ)) *
              ((j + 1 : ℕ) : ℂ) ^ m =
          ∑ j ∈ Finset.range n,
            ((-1 : ℂ) ^ (j + 1) * (Nat.choose n (j + 1) : ℂ)) *
              ((j : ℂ) + 1) ^ m := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      rw [hcongr]
      simp
    have hsum : (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) =
        ∑ j ∈ Finset.range n,
          - (((-1 : ℂ) ^ (j + 1) * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) := by
      rw [Finset.sum_range_succ]
      have hlast : ((-1 : ℂ) ^ n * (Nat.choose n (n + 1) : ℂ)) *
            ((n : ℂ) + 1) ^ m = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
        simp
      rw [hlast, show ∀ a : ℂ, a + 0 = a from fun a => by ring]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [hsum, Finset.sum_neg_distrib, hfd]
    ring
  have hexpand : fdT (n + 1) m =
      - (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * ((j : ℂ) + 1) ^ m) -
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) + (0 : ℂ) ^ m := by
    unfold fdT
    rw [Finset.sum_range_succ']
    have hterm : ∀ j : ℕ, ((-1 : ℂ) ^ (j + 1) *
          (Nat.choose (n + 1) (j + 1) : ℂ)) * ((j + 1 : ℕ) : ℂ) ^ m =
        - (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * ((j : ℂ) + 1) ^ m) +
          - (((-1 : ℂ) ^ j * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) := by
      intro j
      rw [Nat.choose_succ_succ, pow_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), fdSumSplit,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      one_mul]
    ring
  rw [hexpand, hA, hB]
  ring
theorem fdTMain : ∀ n : ℕ, (∀ m : ℕ, m < n → fdT n m = 0) ∧
    fdT n n = (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro m hm
      omega
    · simp [fdT]
  | succ n ih =>
    constructor
    · intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [fdTSucc]
        have hsum : ∑ t ∈ Finset.range (m + 1),
            (Nat.choose m t : ℂ) * fdT n t = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          have htlt : t < n := by
            have := Finset.mem_range.mp ht
            omega
          rw [ih.1 t htlt]
          simp
        rw [ih.1 m hlt, hsum]
        simp
      · rw [heq, fdTSucc]
        have hsum : ∑ t ∈ Finset.range (n + 1),
            (Nat.choose n t : ℂ) * fdT n t = fdT n n := by
          rw [Finset.sum_range_succ]
          have hzero : ∑ t ∈ Finset.range n,
              (Nat.choose n t : ℂ) * fdT n t = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [ih.1 t (Finset.mem_range.mp ht)]
            simp
          rw [hzero]
          simp
        rw [hsum]
        simp
    · rw [fdTSucc]
      have hsum : ∑ t ∈ Finset.range (n + 1 + 1),
            (Nat.choose (n + 1) t : ℂ) * fdT n t =
          (Nat.choose (n + 1) n : ℂ) * fdT n n + fdT n (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hzero : ∑ t ∈ Finset.range n,
            (Nat.choose (n + 1) t : ℂ) * fdT n t = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          rw [ih.1 t (Finset.mem_range.mp ht)]
          simp
        rw [hzero]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, zero_add]
      rw [hsum, ih.2, Nat.choose_succ_self_right, Nat.factorial_succ,
        pow_succ]
      push_cast
      ring
theorem fdLocalData {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z := by
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hnorm_ev : ∀ᶠ z : ℂ in nhds 1, ‖g z‖ ≤ 2 * ‖g 1‖ :=
    hgana.continuousAt.norm.eventually
      (eventually_le_nhds (by linarith))
  have hev : ∀ᶠ z : ℂ in nhds 1, L z = (z - 1) ^ n • g z ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ContinuousAt g z := by
    filter_upwards [hLg, hnorm_ev, hgana.eventually_analyticAt]
      with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3.continuousAt⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨min δ 1, lt_min hδpos one_pos, min_le_right δ 1,
    fun z hz => hδ (lt_of_lt_of_le hz (min_le_left δ 1))⟩
theorem fdTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hk : k < n) :
    Filter.Tendsto (fun h : ℝ => ((h ^ k)⁻¹ : ℝ) •
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
          L (1 + (j : ℂ) * (h : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδ1, hδ⟩ := fdLocalData hgana hg1 hLg
  set C : ℝ := 2 * ‖g 1‖ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * (j : ℝ) ^ n with hCdef
  have hCnn : (0 : ℝ) ≤ C := by
    rw [hCdef]
    positivity
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖((h ^ k)⁻¹ : ℝ) • ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
          L (1 + (j : ℂ) * (h : ℂ))‖ ≤ C * h := by
    have hsmall : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        h ∈ Set.Ioi 0 ∧ h < 1 ∧ h < δ / (k + 1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (by positivity : (0 : ℝ) <
            δ / (k + 1 : ℝ)))] with h h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hsmall] with h hh
    obtain ⟨hh0, hh1, hhδ⟩ := hh
    have hpos : (0 : ℝ) < h := hh0
    have hpoint : ∀ j : ℕ, j ≤ k →
        ‖L (1 + (j : ℂ) * (h : ℂ))‖ ≤
          (j : ℝ) ^ n * h ^ n * (2 * ‖g 1‖) := by
      intro j hj
      have hjh : (j : ℝ) * h < δ := by
        have h1 : (j : ℝ) * h ≤ (k : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hpos.le
        have h2 : ((k : ℝ) + 1) * h < δ := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hlt := (lt_div_iff₀ hk1).mp hhδ
          linarith [hlt]
        nlinarith [h1, h2, hpos]
      have hdist : dist (1 + (j : ℂ) * (h : ℂ)) 1 < δ := by
        have heq : dist (1 + (j : ℂ) * (h : ℂ)) 1 = (j : ℝ) * h := by
          rw [dist_eq_norm]
          have hsub : (1 + (j : ℂ) * (h : ℂ)) - 1 =
              ((j : ℝ) * h : ℝ) := by
            push_cast
            ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
        rw [heq]
        exact hjh
      obtain ⟨hLz, hgz, -⟩ := hδ _ hdist
      rw [hLz]
      have hsub : (1 + (j : ℂ) * (h : ℂ)) - 1 =
          ((j : ℝ) * h : ℝ) := by
        push_cast
        ring
      rw [hsub]
      calc ‖(((j : ℝ) * h : ℝ) : ℂ) ^ n • g (1 + (j : ℂ) * (h : ℂ))‖
          = ((j : ℝ) * h) ^ n * ‖g (1 + (j : ℂ) * (h : ℂ))‖ := by
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)]
        _ ≤ ((j : ℝ) * h) ^ n * (2 * ‖g 1‖) :=
            mul_le_mul_of_nonneg_left hgz (by positivity)
        _ = (j : ℝ) ^ n * h ^ n * (2 * ‖g 1‖) := by
            rw [mul_pow]
    have hsum_bound : ‖∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
            L (1 + (j : ℂ) * (h : ℂ))‖ ≤ C * h ^ n := by
      calc ‖∑ j ∈ Finset.range (k + 1),
              ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
                L (1 + (j : ℂ) * (h : ℂ))‖
          ≤ ∑ j ∈ Finset.range (k + 1),
              ‖((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
                L (1 + (j : ℂ) * (h : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) *
                ((j : ℝ) ^ n * h ^ n * (2 * ‖g 1‖)) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjk : j ≤ k := by
              have := Finset.mem_range.mp hj
              omega
            rw [norm_smul, norm_mul, norm_pow]
            have hnorm1 : ‖(-1 : ℂ)‖ = 1 := by simp
            rw [hnorm1, one_pow, one_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hpoint j hjk)
              (by positivity)
        _ = C * h ^ n := by
            rw [hCdef, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
    calc ‖((h ^ k)⁻¹ : ℝ) • ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
              L (1 + (j : ℂ) * (h : ℂ))‖
        = (h ^ k)⁻¹ * ‖∑ j ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) •
              L (1 + (j : ℂ) * (h : ℂ))‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
      _ ≤ (h ^ k)⁻¹ * (C * h ^ n) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ ≤ C * h := by
          rw [inv_mul_eq_div, div_le_iff₀ (pow_pos hpos k)]
          have hpow : h ^ n ≤ h ^ (k + 1) :=
            pow_le_pow_of_le_one hpos.le hh1.le (by omega)
          calc C * h ^ n ≤ C * h ^ (k + 1) :=
                mul_le_mul_of_nonneg_left hpow hCnn
            _ = C * h * h ^ k := by
                rw [pow_succ]
                ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall
    fun h => norm_nonneg _) hev
  have hid : Filter.Tendsto (fun h : ℝ => h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using tendsto_const_nhds.mul hid
theorem fdTendstoSum {f : ℕ → ℝ → ℂ} {g : ℕ → ℂ} :
    ∀ s : Finset ℕ, (∀ j ∈ s, Filter.Tendsto (f j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g j))) →
      Filter.Tendsto (fun h : ℝ => ∑ j ∈ s, f j h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j ∈ s, g j)) := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    simpa using tendsto_const_nhds (x := (0 : ℂ))
  | insert a s ha ih =>
    intro hf
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hsum := h1.add h2
    simpa [Finset.sum_insert ha] using hsum
theorem fdNotTendstoZero {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ¬ Filter.Tendsto (fun h : ℝ => ((h ^ n)⁻¹ : ℝ) •
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
          L (1 + (j : ℂ) * (h : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδ1, hδ⟩ := fdLocalData hgana hg1 hLg
  have hlim_sum : Filter.Tendsto (fun h : ℝ =>
        ∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ n) •
            g (1 + (j : ℂ) * (h : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1)) := by
    have hterm : ∀ j : ℕ, Filter.Tendsto (fun h : ℝ =>
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ n) •
            g (1 + (j : ℂ) * (h : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((( -1 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
          (j : ℂ) ^ n) • g 1)) := by
      intro j
      apply Filter.Tendsto.const_smul
      apply hgana.continuousAt.tendsto.comp
      have hcont : Continuous fun h : ℝ =>
          (1 : ℂ) + (j : ℂ) * (h : ℂ) :=
        continuous_const.add
          (continuous_const.mul Complex.continuous_ofReal)
      have htend : Filter.Tendsto (fun h : ℝ =>
            (1 : ℂ) + (j : ℂ) * (h : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact htend
    have hsum := fdTendstoSum (Finset.range (n + 1))
      (fun j _ => hterm j)
    have hvalue : (∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ n) •
            g 1) =
        ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1 := by
      rw [← Finset.sum_smul]
      congr 1
      exact (fdTMain n).2
    rwa [hvalue] at hsum
  have heq_ev : (fun h : ℝ =>
        ∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ n) •
            g (1 + (j : ℂ) * (h : ℂ))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun h : ℝ => ((h ^ n)⁻¹ : ℝ) •
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
            L (1 + (j : ℂ) * (h : ℂ))) := by
    have hsmall : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        h ∈ Set.Ioi 0 ∧ h < δ / (n + 1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (by positivity : (0 : ℝ) <
            δ / (n + 1 : ℝ)))] with h h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hsmall] with h hh
    obtain ⟨hh0, hhδ⟩ := hh
    have hpos : (0 : ℝ) < h := hh0
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    have hjh : (j : ℝ) * h < δ := by
      have h1 : (j : ℝ) * h ≤ (n : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hpos.le
      have h2 : ((n : ℝ) + 1) * h < δ := by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt := (lt_div_iff₀ hn1).mp hhδ
        linarith [hlt]
      nlinarith [h1, h2, hpos]
    have hdist : dist (1 + (j : ℂ) * (h : ℂ)) 1 < δ := by
      have heq : dist (1 + (j : ℂ) * (h : ℂ)) 1 = (j : ℝ) * h := by
        rw [dist_eq_norm]
        have hsub : (1 + (j : ℂ) * (h : ℂ)) - 1 =
            ((j : ℝ) * h : ℝ) := by
          push_cast
          ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      rw [heq]
      exact hjh
    obtain ⟨hLz, -, -⟩ := hδ _ hdist
    rw [hLz]
    have hsub : (1 + (j : ℂ) * (h : ℂ)) - 1 = (j : ℂ) * (h : ℂ) := by
      ring
    rw [hsub]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [mul_pow]
    have hhne : (h : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp
  have hlim := hlim_sum.congr' heq_ev
  intro hzero
  have huniq := tendsto_nhds_unique hlim hzero
  have hne : ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1 ≠ 0 := by
    apply smul_ne_zero _ hg1
    apply mul_ne_zero (pow_ne_zero n (by norm_num))
    exact_mod_cast (Nat.factorial_pos n).ne'
  exact hne huniq
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedFiniteDifference : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun h : ℝ => ((h ^ k)⁻¹ : ℝ) • ∑ j ∈ Finset.range (k + 1), ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) • L (1 + (j : ℂ) * (h : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (Module.finrank ℤ E.toAffine.Point = k → ¬ Filter.Tendsto (fun h : ℝ => ((h ^ k)⁻¹ : ℝ) • ∑ j ∈ Finset.range (k + 1), ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) • L (1 + (j : ℂ) * (h : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero,
    hLagree, hLne, hLana, hcorr, L', hL'mero, hL'agree⟩ := h E
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨w, hw1, hw2⟩ :=
      (hLne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hgana, hg1, hLg⟩ :=
    hLana.analyticOrderAt_eq_natCast.mp hn.symm
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point)
      with hlt | heq | hgt
    · exfalso
      exact fdNotTendstoZero hgana hg1 hLg ((hcorr n).1 hlt)
    · exact heq
    · exfalso
      exact (hcorr (Module.finrank ℤ E.toAffine.Point)).2 rfl
        (fdTendstoZero hgana hg1 hLg hgt)
  have hdiff_mero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_event : ∀ᶠ z : ℂ in nhds s0, 3 / 2 < z.re :=
      (Complex.continuous_re.tendsto s0).eventually
        (eventually_gt_nhds hs0re)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hUopen.mem_nhds hs0U),
      hre_event.filter_mono nhdsWithin_le_nhds] with z hzU hzre
    simp [Pi.sub_apply, hLagree z hzU hzre, hL'agree z hzre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ :=
    hdiff_mero.meromorphicOrderAt_eq_top_of_isPreconnected
      hUconn.isPreconnected hs0U h1U htop_s0
  have heq_punct : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop_1] with z hz
    have hz' : L z - L' z = 0 := by simpa [Pi.sub_apply] using hz
    exact sub_eq_zero.mp hz'
  refine ⟨L', ⟨hL'mero, hL'agree⟩, ?_⟩
  rw [← meromorphicOrderAt_congr heq_punct,
    hLana.meromorphicOrderAt_eq, ← hn]
  simp [hnr]

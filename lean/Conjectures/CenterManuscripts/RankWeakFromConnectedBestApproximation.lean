import Mathlib
theorem baSumSplit (f g : ℕ → ℂ) : ∀ n : ℕ,
    ∑ t ∈ Finset.range n, (f t + g t) =
      (∑ t ∈ Finset.range n, f t) + ∑ t ∈ Finset.range n, g t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring
theorem baBinom (x : ℂ) : ∀ m : ℕ, (x + 1) ^ m =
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
            baSumSplit _ _ _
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
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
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
      fun a b => by ring, ← baSumSplit]
def baT (n m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ m
theorem baTSucc (n m : ℕ) : baT (n + 1) m =
    baT n m - ∑ t ∈ Finset.range (m + 1),
      (Nat.choose m t : ℂ) * baT n t := by
  have hA : (∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * ((j : ℂ) + 1) ^ m) =
      ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℂ) * baT n t := by
    have hexp : ∀ j : ℕ, ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
          ((j : ℂ) + 1) ^ m =
        ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℂ) *
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ t) := by
      intro j
      rw [baBinom (j : ℂ) m, Finset.mul_sum]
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
      - (baT n m - (0 : ℂ) ^ m) := by
    have hba : baT n m = (∑ j ∈ Finset.range n,
          ((-1 : ℂ) ^ (j + 1) * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) + (0 : ℂ) ^ m := by
      unfold baT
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
    rw [hsum, Finset.sum_neg_distrib, hba]
    ring
  have hexpand : baT (n + 1) m =
      - (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * ((j : ℂ) + 1) ^ m) -
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n (j + 1) : ℂ)) *
            ((j : ℂ) + 1) ^ m) + (0 : ℂ) ^ m := by
    unfold baT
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
    rw [Finset.sum_congr rfl (fun j _ => hterm j), baSumSplit,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      one_mul]
    ring
  rw [hexpand, hA, hB]
  ring
theorem baTMain : ∀ n : ℕ, (∀ m : ℕ, m < n → baT n m = 0) ∧
    baT n n = (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro m hm
      omega
    · simp [baT]
  | succ n ih =>
    constructor
    · intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [baTSucc]
        have hsum : ∑ t ∈ Finset.range (m + 1),
            (Nat.choose m t : ℂ) * baT n t = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          have htlt : t < n := by
            have := Finset.mem_range.mp ht
            omega
          rw [ih.1 t htlt]
          simp
        rw [ih.1 m hlt, hsum]
        simp
      · rw [heq, baTSucc]
        have hsum : ∑ t ∈ Finset.range (n + 1),
            (Nat.choose n t : ℂ) * baT n t = baT n n := by
          rw [Finset.sum_range_succ]
          have hzero : ∑ t ∈ Finset.range n,
              (Nat.choose n t : ℂ) * baT n t = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [ih.1 t (Finset.mem_range.mp ht)]
            simp
          rw [hzero]
          simp
        rw [hsum]
        simp
    · rw [baTSucc]
      have hsum : ∑ t ∈ Finset.range (n + 1 + 1),
            (Nat.choose (n + 1) t : ℂ) * baT n t =
          (Nat.choose (n + 1) n : ℂ) * baT n n + baT n (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hzero : ∑ t ∈ Finset.range n,
            (Nat.choose (n + 1) t : ℂ) * baT n t = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          rw [ih.1 t (Finset.mem_range.mp ht)]
          simp
        rw [hzero]
        simp
      rw [hsum, ih.2, Nat.choose_succ_self_right, Nat.factorial_succ,
        pow_succ]
      push_cast
      ring
theorem baLocalData {L g : ℂ → ℂ} {n : ℕ}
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
theorem baTendstoSum {f : ℕ → ℝ → ℂ} {g : ℕ → ℂ} :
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
noncomputable def baErr (L : ℂ → ℂ) (k : ℕ) (r : ℝ) : ℝ :=
  ⨅ p : {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0},
    ⨆ t : Set.Icc (0 : ℝ) r,
      ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖
theorem baBddAbove {L g : ℂ → ℂ} {n : ℕ} {δ r : ℝ}
    (hδ : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z)
    (hr : r < δ) (p : Polynomial ℂ) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) r =>
      ‖L (1 + (t.1 : ℂ)) - p.eval (t.1 : ℂ)‖) := by
  have hcont : ContinuousOn
      (fun t : ℝ => ‖L (1 + (t : ℂ)) - p.eval (t : ℂ)‖)
      (Set.Icc 0 r) := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub
    · intro t ht
      apply ContinuousAt.continuousWithinAt
      have htδ : t < δ := lt_of_le_of_lt ht.2 hr
      have hdist : dist (1 + (t : ℂ)) 1 = t := by
        rw [dist_eq_norm]
        have hsub : (1 + (t : ℂ)) - 1 = (t : ℂ) := by ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
      have hLcont : ContinuousAt L (1 + (t : ℂ)) := by
        have hev : L =ᶠ[nhds (1 + (t : ℂ))]
            fun z : ℂ => (z - 1) ^ n • g z := by
          have hball : ∀ᶠ z : ℂ in nhds (1 + (t : ℂ)),
              dist z (1 + (t : ℂ)) < δ - t :=
            Metric.ball_mem_nhds _ (sub_pos.mpr htδ)
          filter_upwards [hball] with z hz
          apply (hδ z _).1
          have htri := dist_triangle z (1 + (t : ℂ)) 1
          rw [hdist] at htri
          linarith
        have hgcont : ContinuousAt g (1 + (t : ℂ)) :=
          (hδ _ (by rw [hdist]; exact htδ)).2.2
        have hexpr : ContinuousAt
            (fun z : ℂ => (z - 1) ^ n • g z) (1 + (t : ℂ)) :=
          ((continuousAt_id.sub continuousAt_const).pow n).smul
            hgcont
        exact hexpr.congr hev.symm
      have hpath : ContinuousAt (fun t : ℝ => (1 : ℂ) + (t : ℂ)) t := by
        fun_prop
      have hcomp : ContinuousAt
          (L ∘ fun t : ℝ => (1 : ℂ) + (t : ℂ)) t :=
        ContinuousAt.comp (f := fun t : ℝ => (1 : ℂ) + (t : ℂ))
          hLcont hpath
      exact hcomp
    · exact (p.continuous.comp
        Complex.continuous_ofReal).continuousOn
  have hb := isCompact_Icc.bddAbove_image hcont
  apply hb.mono
  rintro _ ⟨t, rfl⟩
  exact ⟨t.1, t.2, rfl⟩
theorem baSupNonneg {L g : ℂ → ℂ} {n : ℕ} {δ r : ℝ}
    (hδ : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z)
    (hr : r < δ) (hr0 : (0 : ℝ) ≤ r) (p : Polynomial ℂ) :
    (0 : ℝ) ≤ ⨆ t : Set.Icc (0 : ℝ) r,
      ‖L (1 + (t.1 : ℂ)) - p.eval (t.1 : ℂ)‖ :=
  le_trans (norm_nonneg _)
    (le_ciSup (baBddAbove hδ hr p) ⟨0, ⟨le_rfl, hr0⟩⟩)
theorem baErrNonneg {L g : ℂ → ℂ} {n k : ℕ} {δ r : ℝ}
    (hδ : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z)
    (hr : r < δ) (hr0 : (0 : ℝ) ≤ r) :
    (0 : ℝ) ≤ baErr L k r := by
  haveI : Nonempty
      {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0} :=
    ⟨⟨0, fun j _ => by simp⟩⟩
  unfold baErr
  apply le_ciInf
  intro p
  exact baSupNonneg hδ hr hr0 p.1
theorem baErrLe {L g : ℂ → ℂ} {n k : ℕ} {δ r : ℝ}
    (hδ : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z)
    (hr : r < δ) (hr0 : (0 : ℝ) ≤ r)
    (p : {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0}) :
    baErr L k r ≤ ⨆ t : Set.Icc (0 : ℝ) r,
      ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖ := by
  unfold baErr
  apply ciInf_le _ p
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact baSupNonneg hδ hr hr0 q.1
theorem baLeErr {L : ℂ → ℂ} {k : ℕ} {r c : ℝ}
    (hc : ∀ p : {p : Polynomial ℂ //
        ∀ j : ℕ, k ≤ j → p.coeff j = 0},
      c ≤ ⨆ t : Set.Icc (0 : ℝ) r,
        ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖) :
    c ≤ baErr L k r := by
  haveI : Nonempty
      {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0} :=
    ⟨⟨0, fun j _ => by simp⟩⟩
  unfold baErr
  exact le_ciInf hc
theorem baSupLe {L : ℂ → ℂ} {r C : ℝ} (hr0 : (0 : ℝ) ≤ r)
    (p : Polynomial ℂ)
    (hC : ∀ t : Set.Icc (0 : ℝ) r,
      ‖L (1 + (t.1 : ℂ)) - p.eval (t.1 : ℂ)‖ ≤ C) :
    (⨆ t : Set.Icc (0 : ℝ) r,
      ‖L (1 + (t.1 : ℂ)) - p.eval (t.1 : ℂ)‖) ≤ C := by
  haveI : Nonempty (Set.Icc (0 : ℝ) r) := ⟨⟨0, ⟨le_rfl, hr0⟩⟩⟩
  exact ciSup_le hC
theorem baPointBound {L g : ℂ → ℂ} {n : ℕ} {δ t : ℝ}
    (hδ : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z)
    (ht0 : (0 : ℝ) ≤ t) (htδ : t < δ) :
    ‖L (1 + (t : ℂ))‖ ≤ t ^ n * (2 * ‖g 1‖) := by
  have hdist : dist (1 + (t : ℂ)) 1 = t := by
    rw [dist_eq_norm]
    have hsub : (1 + (t : ℂ)) - 1 = (t : ℂ) := by ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0]
  obtain ⟨hLz, hgz, -⟩ := hδ _ (by rw [hdist]; exact htδ)
  rw [hLz]
  have hsub : (1 + (t : ℂ)) - 1 = (t : ℂ) := by ring
  rw [hsub, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht0]
  exact mul_le_mul_of_nonneg_left hgz (by positivity)
theorem baTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hk : k < n) :
    Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) * baErr L k r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδ1, hδ⟩ := baLocalData hgana hg1 hLg
  set C : ℝ := 2 * ‖g 1‖ with hCdef
  have hCnn : (0 : ℝ) ≤ C := by
    rw [hCdef]
    positivity
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖((r ^ k)⁻¹ : ℝ) * baErr L k r‖ ≤ C * r := by
    have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        r ∈ Set.Ioi 0 ∧ r < δ ∧ r < 1 := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds hδpos),
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))]
        with r h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hsmall] with r hr
    obtain ⟨hr0, hrδ, hr1⟩ := hr
    have hrpos : (0 : ℝ) < r := hr0
    have hErrBound : baErr L k r ≤ C * r ^ n := by
      have h1 := baErrLe hδ hrδ hrpos.le
        (⟨0, fun j _ => by simp⟩ :
          {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0})
      have h2 : (⨆ t : Set.Icc (0 : ℝ) r,
            ‖L (1 + (t.1 : ℂ)) -
              (0 : Polynomial ℂ).eval (t.1 : ℂ)‖) ≤ C * r ^ n := by
        apply baSupLe hrpos.le
        intro t
        simp only [Polynomial.eval_zero, sub_zero]
        calc ‖L (1 + (t.1 : ℂ))‖
            ≤ t.1 ^ n * (2 * ‖g 1‖) :=
              baPointBound hδ t.2.1
                (lt_of_le_of_lt t.2.2 hrδ)
          _ ≤ r ^ n * (2 * ‖g 1‖) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ t.2.1 t.2.2 n) (by positivity)
          _ = C * r ^ n := by
              rw [hCdef]
              ring
      exact le_trans h1 h2
    calc ‖((r ^ k)⁻¹ : ℝ) * baErr L k r‖
        = (r ^ k)⁻¹ * baErr L k r := by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (by positivity)
              (baErrNonneg hδ hrδ hrpos.le))]
      _ ≤ (r ^ k)⁻¹ * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left hErrBound (by positivity)
      _ ≤ C * r := by
          rw [inv_mul_eq_div, div_le_iff₀ (pow_pos hrpos k)]
          have hpow : r ^ n ≤ r ^ (k + 1) :=
            pow_le_pow_of_le_one hrpos.le hr1.le (by omega)
          calc C * r ^ n ≤ C * r ^ (k + 1) :=
                mul_le_mul_of_nonneg_left hpow hCnn
            _ = C * r * r ^ k := by
                rw [pow_succ]
                ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall
    fun r => norm_nonneg _) hev
  have hid : Filter.Tendsto (fun r : ℝ => r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using tendsto_const_nhds.mul hid
theorem baEvalSum {p : Polynomial ℂ} {n : ℕ}
    (hp : ∀ j : ℕ, n ≤ j → p.coeff j = 0) (x : ℂ) :
    p.eval x = ∑ m ∈ Finset.range n, p.coeff m * x ^ m := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hnat : p.natDegree < n := by
      by_contra hge
      push_neg at hge
      have h0 := hp p.natDegree hge
      have hlead : p.leadingCoeff = 0 := h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hlead
    exact Polynomial.eval_eq_sum_range' hnat x
theorem baPolyDiff {p : Polynomial ℂ} {n : ℕ}
    (hp : ∀ j : ℕ, n ≤ j → p.coeff j = 0) (h : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
        p.eval ((j : ℂ) * (h : ℂ)) = 0 := by
  calc ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
          p.eval ((j : ℂ) * (h : ℂ))
      = ∑ j ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range n,
            (p.coeff m * (h : ℂ) ^ m) *
              (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
                (j : ℂ) ^ m) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [baEvalSum hp, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [smul_eq_mul, mul_pow]
        ring
    _ = ∑ m ∈ Finset.range n,
          ∑ j ∈ Finset.range (n + 1),
            (p.coeff m * (h : ℂ) ^ m) *
              (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
                (j : ℂ) ^ m) := Finset.sum_comm
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        rw [← Finset.mul_sum]
        have hT : (∑ j ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
                (j : ℂ) ^ m) = 0 :=
          (baTMain n).1 m (Finset.mem_range.mp hm)
        rw [hT]
        simp
theorem baDeltaLim {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    Filter.Tendsto (fun h : ℝ => ((h ^ n)⁻¹ : ℝ) •
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
          L (1 + (j : ℂ) * (h : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1)) := by
  obtain ⟨δ, hδpos, hδ1, hδ⟩ := baLocalData hgana hg1 hLg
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
    have hsum := baTendstoSum (Finset.range (n + 1))
      (fun j _ => hterm j)
    have hvalue : (∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (j : ℂ) ^ n) •
            g 1) =
        ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1 := by
      rw [← Finset.sum_smul]
      congr 1
      exact (baTMain n).2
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
  exact hlim
theorem baNotTendstoZero {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ¬ Filter.Tendsto (fun r : ℝ => ((r ^ n)⁻¹ : ℝ) * baErr L n r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδ1, hδ⟩ := baLocalData hgana hg1 hLg
  have hlim := baDeltaLim hgana hg1 hLg
  have hne : ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1 ≠ 0 := by
    apply smul_ne_zero _ hg1
    apply mul_ne_zero (pow_ne_zero n (by norm_num))
    exact_mod_cast (Nat.factorial_pos n).ne'
  have hposlim : (0 : ℝ) <
      ‖((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1‖ :=
    norm_pos_iff.mpr hne
  have hevΔ : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) • g 1‖ / 2 ≤
        ‖((h ^ n)⁻¹ : ℝ) • ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
            L (1 + (j : ℂ) * (h : ℂ))‖ :=
    hlim.norm.eventually (eventually_ge_nhds (by linarith))
  obtain ⟨η, hηpos, hη⟩ :=
    Metric.mem_nhdsWithin_iff.mp hevΔ
  set c : ℝ := (‖((-1 : ℂ) ^ n *
    (Nat.factorial n : ℂ)) • g 1‖ / 2) /
    ((2 : ℝ) ^ n * ((n : ℝ) + 1) ^ n) with hcdef
  have hcpos : (0 : ℝ) < c := by
    rw [hcdef]
    positivity
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      c ≤ ((r ^ n)⁻¹ : ℝ) * baErr L n r := by
    have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        r ∈ Set.Ioi 0 ∧ r < δ ∧ r < ((n : ℝ) + 1) * η := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds hδpos),
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (by positivity :
            (0 : ℝ) < ((n : ℝ) + 1) * η))]
        with r h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hsmall] with r hr
    obtain ⟨hr0, hrδ, hrη⟩ := hr
    have hrpos : (0 : ℝ) < r := hr0
    set h : ℝ := r / ((n : ℝ) + 1) with hhdef
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hhpos : (0 : ℝ) < h := by
      rw [hhdef]
      positivity
    have hhη : h < η := by
      rw [hhdef, div_lt_iff₀ hn1]
      linarith [hrη]
    have hΔlower : (‖((-1 : ℂ) ^ n *
          (Nat.factorial n : ℂ)) • g 1‖ / 2) * h ^ n ≤
        ‖∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
            L (1 + (j : ℂ) * (h : ℂ))‖ := by
      have hdisth : dist h 0 < η := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hhpos]
        exact hhη
      have h1 : ‖((-1 : ℂ) ^ n *
            (Nat.factorial n : ℂ)) • g 1‖ / 2 ≤
          ‖((h ^ n)⁻¹ : ℝ) • ∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
              L (1 + (j : ℂ) * (h : ℂ))‖ :=
        hη ⟨hdisth, hhpos⟩
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (h ^ n)⁻¹ by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ h ^ n by positivity)
      have h3 : h ^ n * ((h ^ n)⁻¹ *
          ‖∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
              L (1 + (j : ℂ) * (h : ℂ))‖) =
          ‖∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
              L (1 + (j : ℂ) * (h : ℂ))‖ := by
        rw [← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero n hhpos.ne'), one_mul]
      rw [h3] at h2
      have h4 : h ^ n * (‖((-1 : ℂ) ^ n *
            (Nat.factorial n : ℂ))‖ * ‖g 1‖ / 2) =
          (‖((-1 : ℂ) ^ n *
            (Nat.factorial n : ℂ)) • g 1‖ / 2) * h ^ n := by
        rw [norm_smul]
        ring
      rw [h4] at h2
      exact h2
    have hsupBound : ∀ p : {p : Polynomial ℂ //
          ∀ j : ℕ, n ≤ j → p.coeff j = 0},
        c * r ^ n ≤ ⨆ t : Set.Icc (0 : ℝ) r,
          ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖ := by
      intro p
      have hΔupper : ‖∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
              L (1 + (j : ℂ) * (h : ℂ))‖ ≤
          (2 : ℝ) ^ n * (⨆ t : Set.Icc (0 : ℝ) r,
            ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖) := by
        have heq : (∑ j ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
                L (1 + (j : ℂ) * (h : ℂ))) =
            ∑ j ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
                (L (1 + (j : ℂ) * (h : ℂ)) -
                  p.1.eval ((j : ℂ) * (h : ℂ))) := by
          rw [Finset.sum_congr rfl (fun j _ =>
            smul_sub ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ))
              (L (1 + (j : ℂ) * (h : ℂ)))
              (p.1.eval ((j : ℂ) * (h : ℂ))))]
          rw [Finset.sum_sub_distrib, baPolyDiff p.2 h]
          simp
        rw [heq]
        calc ‖∑ j ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
                (L (1 + (j : ℂ) * (h : ℂ)) -
                  p.1.eval ((j : ℂ) * (h : ℂ)))‖
            ≤ ∑ j ∈ Finset.range (n + 1),
                ‖((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) •
                  (L (1 + (j : ℂ) * (h : ℂ)) -
                    p.1.eval ((j : ℂ) * (h : ℂ)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (n + 1),
                (Nat.choose n j : ℝ) *
                  (⨆ t : Set.Icc (0 : ℝ) r,
                    ‖L (1 + (t.1 : ℂ)) -
                      p.1.eval (t.1 : ℂ)‖) := by
              apply Finset.sum_le_sum
              intro j hj
              have hjn : j ≤ n := by
                have := Finset.mem_range.mp hj
                omega
              have hterm : ‖L (1 + (j : ℂ) * (h : ℂ)) -
                    p.1.eval ((j : ℂ) * (h : ℂ))‖ ≤
                  ⨆ t : Set.Icc (0 : ℝ) r,
                    ‖L (1 + (t.1 : ℂ)) -
                      p.1.eval (t.1 : ℂ)‖ := by
                have hcast : (((j : ℝ) * h : ℝ) : ℂ) =
                    (j : ℂ) * (h : ℂ) := by
                  push_cast
                  ring
                have hle := le_ciSup (baBddAbove hδ hrδ p.1)
                  (⟨(j : ℝ) * h, ⟨by positivity, by
                    have hjh : (j : ℝ) * h ≤ (n : ℝ) * h :=
                      mul_le_mul_of_nonneg_right
                        (by exact_mod_cast hjn) hhpos.le
                    have hnh : (n : ℝ) * h ≤ r := by
                      rw [hhdef, ← mul_div_assoc,
                        div_le_iff₀ hn1]
                      nlinarith [hrpos]
                    linarith⟩⟩ : Set.Icc (0 : ℝ) r)
                rw [hcast] at hle
                exact hle
              rw [norm_smul, norm_mul, norm_pow]
              have hnorm1 : ‖(-1 : ℂ)‖ = 1 := by simp
              rw [hnorm1, one_pow, one_mul, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left hterm
                (by positivity)
          _ = (2 : ℝ) ^ n * (⨆ t : Set.Icc (0 : ℝ) r,
                ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖) := by
              rw [← Finset.sum_mul]
              congr 1
              have hsum : (∑ j ∈ Finset.range (n + 1),
                    (Nat.choose n j : ℝ)) = (2 : ℝ) ^ n := by
                exact_mod_cast Nat.sum_range_choose n
              exact hsum
      have hcomb : (‖((-1 : ℂ) ^ n *
            (Nat.factorial n : ℂ)) • g 1‖ / 2) * h ^ n ≤
          (2 : ℝ) ^ n * (⨆ t : Set.Icc (0 : ℝ) r,
            ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖) :=
        le_trans hΔlower hΔupper
      have hceq : c * r ^ n =
          ((‖((-1 : ℂ) ^ n *
            (Nat.factorial n : ℂ)) • g 1‖ / 2) * h ^ n) /
            (2 : ℝ) ^ n := by
        rw [hcdef, hhdef, div_pow]
        have hn1ne : ((n : ℝ) + 1) ^ n ≠ 0 :=
          pow_ne_zero n (by positivity)
        have h2ne : (2 : ℝ) ^ n ≠ 0 :=
          pow_ne_zero n (by norm_num)
        field_simp [hn1ne, h2ne]
      rw [hceq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      calc (‖((-1 : ℂ) ^ n *
              (Nat.factorial n : ℂ)) • g 1‖ / 2) * h ^ n
          ≤ (2 : ℝ) ^ n * (⨆ t : Set.Icc (0 : ℝ) r,
              ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖) := hcomb
        _ = (⨆ t : Set.Icc (0 : ℝ) r,
              ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖) *
              (2 : ℝ) ^ n := by ring
    have hErr : c * r ^ n ≤ baErr L n r := baLeErr hsupBound
    calc c = (r ^ n)⁻¹ * (c * r ^ n) := by
          rw [mul_comm c (r ^ n), ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero n hrpos.ne'), one_mul]
      _ ≤ (r ^ n)⁻¹ * baErr L n r :=
          mul_le_mul_of_nonneg_left hErr (by positivity)
  intro hzero
  obtain ⟨r, hr1, hr2⟩ :=
    (hev.and (hzero.eventually
      (eventually_lt_nhds hcpos))).exists
  linarith
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedBestApproximation : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) * (⨅ p : {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0}, ⨆ t : Set.Icc (0 : ℝ) r, ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (Module.finrank ℤ E.toAffine.Point = k → ¬ Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) * (⨅ p : {p : Polynomial ℂ // ∀ j : ℕ, k ≤ j → p.coeff j = 0}, ⨆ t : Set.Icc (0 : ℝ) r, ‖L (1 + (t.1 : ℂ)) - p.1.eval (t.1 : ℂ)‖)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero,
    hLagree, hLne, hLana, hcorr, L', hL'mero, hL'agree⟩ := h E
  have hcorr' : ∀ k : ℕ,
      (k < Module.finrank ℤ E.toAffine.Point →
        Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) *
          baErr L k r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (Module.finrank ℤ E.toAffine.Point = k →
        ¬ Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) *
          baErr L k r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
    hcorr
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
      exact baNotTendstoZero hgana hg1 hLg ((hcorr' n).1 hlt)
    · exact heq
    · exfalso
      exact (hcorr' (Module.finrank ℤ E.toAffine.Point)).2 rfl
        (baTendstoZero hgana hg1 hLg hgt)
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

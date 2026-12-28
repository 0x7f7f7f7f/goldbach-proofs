import Mathlib
theorem hkLocalData {L g : ℂ → ℂ} {n : ℕ}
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
theorem hkEntryLim {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (m : ℕ) :
    Filter.Tendsto (fun r : ℝ =>
      (((r ^ (m + n + 1))⁻¹ : ℝ) : ℂ) *
        ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ m * L (1 + (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (g 1 / ((m + n + 1 : ℕ) : ℂ))) := by
  obtain ⟨δ0, hδ0pos, hδ0le, hδ0⟩ := hkLocalData hgana hg1 hLg
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δg, hδgpos, hδg⟩ :=
    Metric.continuousAt_iff.mp hgana.continuousAt (ε / 2)
      (by linarith)
  refine ⟨min δ0 δg, lt_min hδ0pos hδgpos, ?_⟩
  intro r hrpos hrdist
  rw [Set.mem_Ioi] at hrpos
  have hrlt : r < min δ0 δg := by
    have hdist : dist r 0 = r := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hrpos]
    rw [hdist] at hrdist
    exact hrdist
  have hrδ0 : r < δ0 := lt_of_lt_of_le hrlt (min_le_left δ0 δg)
  have hrδg : r < δg := lt_of_lt_of_le hrlt (min_le_right δ0 δg)
  set p : ℕ := m + n with hp
  have hI1 : (∫ t in Set.Ioc (0 : ℝ) r,
        (t : ℂ) ^ m * L (1 + (t : ℂ))) =
      ∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * g (1 + (t : ℂ)) := by
    rw [← intervalIntegral.integral_of_le hrpos.le]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hrpos.le] at ht
    have htδ : dist (1 + (t : ℂ)) 1 < δ0 := by
      have hdist : dist (1 + (t : ℂ)) 1 = t := by
        rw [dist_eq_norm]
        have hsub : (1 : ℂ) + (t : ℂ) - 1 = (t : ℂ) := by ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
      rw [hdist]
      exact lt_of_le_of_lt ht.2 hrδ0
    have hLval := (hδ0 (1 + (t : ℂ)) htδ).1
    show (t : ℂ) ^ m * L (1 + (t : ℂ)) =
      (t : ℂ) ^ p * g (1 + (t : ℂ))
    rw [hLval]
    have hsub : (1 : ℂ) + (t : ℂ) - 1 = (t : ℂ) := by ring
    rw [hsub, smul_eq_mul, hp, pow_add]
    ring
  have hgcontOn : ContinuousOn g (Metric.ball 1 δ0) := by
    intro z hz
    rw [Metric.mem_ball] at hz
    exact (hδ0 z hz).2.2.continuousWithinAt
  have hmap : Set.MapsTo (fun t : ℝ => 1 + (t : ℂ))
      (Set.Icc (0 : ℝ) r) (Metric.ball 1 δ0) := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (1 : ℂ) + (t : ℂ) - 1 = (t : ℂ) := by ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hrδ0
  have hcont1 : ContinuousOn
      (fun t : ℝ => (t : ℂ) ^ p * g (1 + (t : ℂ)))
      (Set.Icc (0 : ℝ) r) := by
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.pow p).continuousOn
    · exact hgcontOn.comp
        (continuousOn_const.add Complex.continuous_ofReal.continuousOn)
        hmap
  have hint1 : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ p * g (1 + (t : ℂ)))
      MeasureTheory.volume 0 r :=
    hcont1.intervalIntegrable_of_Icc hrpos.le
  have hint2 : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ p * g 1)
      MeasureTheory.volume 0 r :=
    ((Complex.continuous_ofReal.pow p).mul continuous_const).intervalIntegrable
      0 r
  have hI2 : (∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * g 1) =
      (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) * g 1 := by
    rw [intervalIntegral.integral_mul_const]
    have hpow : (∫ t in (0 : ℝ)..r, (t : ℂ) ^ p) =
        (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) := by
      have hcongr : (∫ t in (0 : ℝ)..r, (t : ℂ) ^ p) =
          ∫ t in (0 : ℝ)..r, ((t ^ p : ℝ) : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t _
        push_cast
        ring
      rw [hcongr, intervalIntegral.integral_ofReal, integral_pow]
      have hzero : (0 : ℝ) ^ (p + 1) = 0 :=
        zero_pow (Nat.succ_ne_zero p)
      have hden : ((p : ℕ) : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hzero, hden]
      push_cast
      ring
    rw [hpow]
  have hdiff : (∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * g (1 + (t : ℂ))) -
        (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) * g 1 =
      ∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * (g (1 + (t : ℂ)) - g 1) := by
    rw [← hI2, ← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hbound : ‖(∫ t in (0 : ℝ)..r,
        (t : ℂ) ^ p * g (1 + (t : ℂ))) -
        (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) * g 1‖ ≤
      r ^ (p + 1) * (ε / 2) := by
    rw [hdiff]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := r)
      (f := fun t : ℝ => (t : ℂ) ^ p * (g (1 + (t : ℂ)) - g 1))
      (C := r ^ p * (ε / 2)) ?_
    · have habs : |(r : ℝ) - 0| = r := by
        rw [sub_zero, abs_of_pos hrpos]
      rw [habs] at hnorm
      have hpow : (r ^ p * (ε / 2)) * r = r ^ (p + 1) * (ε / 2) := by
        rw [pow_succ]
        ring
      rw [hpow] at hnorm
      exact hnorm
    · intro t ht
      rw [Set.uIoc_of_le hrpos.le] at ht
      have hdistg : dist (g (1 + (t : ℂ))) (g 1) < ε / 2 := by
        apply hδg
        have hdist : dist (1 + (t : ℂ)) 1 = t := by
          rw [dist_eq_norm]
          have hsub : (1 : ℂ) + (t : ℂ) - 1 = (t : ℂ) := by ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht.1]
        rw [hdist]
        exact lt_of_le_of_lt ht.2 hrδg
      rw [dist_eq_norm] at hdistg
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      apply mul_le_mul _ hdistg.le (by positivity)
        (pow_nonneg hrpos.le p)
      exact pow_le_pow_left₀ ht.1.le ht.2 p
  rw [dist_eq_norm, hI1]
  have hcast : (((r ^ (m + n + 1))⁻¹ : ℝ) : ℂ) =
      (((r ^ (p + 1))⁻¹ : ℝ) : ℂ) := by
    rw [hp]
  rw [hcast]
  have hrpow : (0 : ℝ) < r ^ (p + 1) := pow_pos hrpos (p + 1)
  have hfactor : (((r ^ (p + 1))⁻¹ : ℝ) : ℂ) *
        (∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * g (1 + (t : ℂ))) -
        g 1 / ((m + n + 1 : ℕ) : ℂ) =
      (((r ^ (p + 1))⁻¹ : ℝ) : ℂ) *
        ((∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * g (1 + (t : ℂ))) -
          (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) * g 1) := by
    have hne1 : (((r ^ (p + 1)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt hrpow
    have hne2 : ((p + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero p
    have hmn : m + n + 1 = p + 1 := by rw [hp]
    have hAB : (((r ^ (p + 1))⁻¹ : ℝ) : ℂ) *
          (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) =
        ((p + 1 : ℕ) : ℂ)⁻¹ := by
      push_cast
      field_simp
      exact div_self (pow_ne_zero (p + 1) (by exact_mod_cast ne_of_gt hrpos))
    rw [hmn, div_eq_mul_inv, ← hAB]
    ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hrpow)]
  calc (r ^ (p + 1))⁻¹ *
        ‖(∫ t in (0 : ℝ)..r, (t : ℂ) ^ p * g (1 + (t : ℂ))) -
          (((r ^ (p + 1) / (p + 1 : ℕ) : ℝ)) : ℂ) * g 1‖
      ≤ (r ^ (p + 1))⁻¹ * (r ^ (p + 1) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hrpow.le)
    _ = ε / 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hrpow), one_mul]
    _ < ε := by linarith
theorem hkContinuousSum {α β ι : Type} [DecidableEq ι] [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) :
    (∀ i ∈ s, Continuous (f i)) →
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction with
  | empty =>
    intro _
    simpa using continuous_const
  | insert a s ha ih =>
    intro hf
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
theorem hkContinuousProd {α ι : Type} [DecidableEq ι] [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) :
    (∀ i ∈ s, Continuous (f i)) →
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction with
  | empty =>
    intro _
    simpa using continuous_const
  | insert a s ha ih =>
    intro hf
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
theorem hkIntegralSum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) :
    (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) →
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  induction s using Finset.induction with
  | empty =>
    intro _
    simp
  | insert a s ha ih =>
    intro hf
    have hcong0 : (∫ t in (0 : ℝ)..1, ∑ i ∈ insert a s, f i t) =
        ∫ t in (0 : ℝ)..1, (f a t + ∑ i ∈ s, f i t) :=
      intervalIntegral.integral_congr
        (fun t _ => Finset.sum_insert ha)
    rw [hcong0, Finset.sum_insert ha]
    have hsum_int0 : IntervalIntegrable (∑ i ∈ s, f i)
        MeasureTheory.volume 0 1 :=
      IntervalIntegrable.sum s
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum_int : IntervalIntegrable (fun t => ∑ i ∈ s, f i t)
        MeasureTheory.volume 0 1 := by
      convert hsum_int0 using 1
      funext t
      rw [Finset.sum_apply]
    have hcong : (∫ t in (0 : ℝ)..1,
          (f a t + ∑ i ∈ s, f i t)) =
        (∫ t in (0 : ℝ)..1, f a t) +
          ∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t :=
      intervalIntegral.integral_add
        (hf a (Finset.mem_insert_self a s)) hsum_int
    rw [hcong, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
theorem hkHilbertPosDef (n : ℕ) :
    Matrix.PosDef (fun i j : Fin (n + 1) =>
      (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹) := by
  constructor
  · ext i j
    have hexp : n + j.1 + i.1 + 1 = n + i.1 + j.1 + 1 := by omega
    show star (((n + j.1 + i.1 + 1 : ℕ) : ℝ))⁻¹ =
      (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹
    rw [star_trivial, hexp]
  · intro x hx
    obtain ⟨i0, hi0⟩ : ∃ i : Fin (n + 1), x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hx (Finsupp.ext fun i => by rw [hcon i]; rfl)
    set Q : ℝ → ℝ := fun t => ∑ i : Fin (n + 1), x i * t ^ i.1 with hQ
    have hQcont : Continuous Q := by
      rw [hQ]
      apply hkContinuousSum
      intro i _
      exact continuous_const.mul (continuous_id.pow i.1)
    have hcoeff : (∑ i : Fin (n + 1),
          Polynomial.C (x i) * Polynomial.X ^ i.1).coeff i0.1 =
        x i0 := by
      have hsum := map_sum (Polynomial.lcoeff ℝ i0.1)
        (fun i : Fin (n + 1) =>
          Polynomial.C (x i) * Polynomial.X ^ i.1) Finset.univ
      simp only [Polynomial.lcoeff_apply] at hsum
      rw [hsum, Finset.sum_eq_single i0]
      · simp
      · intro j _ hji
        have hval : i0.1 ≠ j.1 := by
          intro hval
          exact hji (Fin.ext hval.symm)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    have hpoint : ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Q t ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      set P : Polynomial ℝ :=
        ∑ i : Fin (n + 1), Polynomial.C (x i) * Polynomial.X ^ i.1
        with hP
      have heval : ∀ t : ℝ, P.eval t = Q t := by
        intro t
        have hsum : Polynomial.eval t
              (∑ i : Fin (n + 1),
                Polynomial.C (x i) * Polynomial.X ^ i.1) =
            ∑ i : Fin (n + 1), Polynomial.eval t
              (Polynomial.C (x i) * Polynomial.X ^ i.1) :=
          map_sum (Polynomial.evalRingHom t)
            (fun i : Fin (n + 1) =>
              Polynomial.C (x i) * Polynomial.X ^ i.1) Finset.univ
        rw [hP, hQ, hsum]
        apply Finset.sum_congr rfl
        intro i _
        simp
      have hPzero : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply Set.Infinite.mono _ (Set.Ioo_infinite zero_lt_one)
        intro t ht
        show P.IsRoot t
        rw [Polynomial.IsRoot.def, heval]
        exact hcon t ht
      have hcoeffP : P.coeff i0.1 = x i0 := hcoeff
      rw [hPzero] at hcoeffP
      simp at hcoeffP
      exact hi0 hcoeffP.symm
    have hquad : x.sum (fun i xi => x.sum (fun j xj =>
          star xi * (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹ * xj)) =
        ∫ t in (0 : ℝ)..1, t ^ n * (Q t) ^ 2 := by
      have hLHS : x.sum (fun i xi => x.sum (fun j xj =>
              star xi * (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹ * xj)) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (x i * x j) * (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Finsupp.sum_fintype]
        · apply Finset.sum_congr rfl
          intro i _
          rw [Finsupp.sum_fintype]
          · apply Finset.sum_congr rfl
            intro j _
            rw [star_trivial]
            ring
          · intro j
            simp
        · intro i
          simp
      have hexp : ∀ t : ℝ, t ^ n * (Q t) ^ 2 =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (x i * x j) * t ^ (n + i.1 + j.1) := by
        intro t
        rw [hQ, sq, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add, pow_add]
        ring
      have hRHS : (∫ t in (0 : ℝ)..1, t ^ n * (Q t) ^ 2) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (x i * x j) * (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹ := by
        rw [intervalIntegral.integral_congr (fun t _ => hexp t)]
        rw [hkIntegralSum]
        · apply Finset.sum_congr rfl
          intro i _
          rw [hkIntegralSum]
          · apply Finset.sum_congr rfl
            intro j _
            rw [intervalIntegral.integral_const_mul, integral_pow]
            have hone : (1 : ℝ) ^ (n + i.1 + j.1 + 1) -
                (0 : ℝ) ^ (n + i.1 + j.1 + 1) = 1 := by
              simp
            have hden : ((n + i.1 + j.1 : ℕ) : ℝ) + 1 =
                ((n + i.1 + j.1 + 1 : ℕ) : ℝ) := by
              push_cast
              ring
            rw [hone, hden, one_div]
          · intro j _
            exact (continuous_const.mul
              (continuous_id.pow (n + i.1 + j.1))).intervalIntegrable
              0 1
        · intro i _
          have hsum : IntervalIntegrable
              (∑ j ∈ Finset.univ, fun t : ℝ =>
                (x i * x j) * t ^ (n + i.1 + j.1))
              MeasureTheory.volume 0 1 :=
            IntervalIntegrable.sum Finset.univ (fun j _ =>
              (continuous_const.mul
                (continuous_id.pow (n + i.1 + j.1))).intervalIntegrable
                0 1)
          convert hsum using 1
          funext t
          rw [Finset.sum_apply]
      rw [hLHS, hRHS]
    show 0 < x.sum (fun i xi => x.sum (fun j xj =>
      star xi * (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹ * xj))
    rw [hquad]
    obtain ⟨t0, ht0, hQt0⟩ := hpoint
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · exact ((continuous_id.pow n).mul (hQcont.pow 2)).continuousOn
    · intro t ht
      apply mul_nonneg (pow_nonneg ht.1.le n) (sq_nonneg (Q t))
    · exact ⟨t0, ⟨ht0.1.le, ht0.2.le⟩, mul_pos (pow_pos ht0.1 n)
        (sq_pos_of_ne_zero hQt0)⟩
theorem hkHilbertDetNe (n : ℕ) :
    Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
      (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)) ≠ 0 := by
  have hreal : (0 : ℝ) < Matrix.det (Matrix.of
      (fun i j : Fin (n + 1) =>
        (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹)) :=
    (hkHilbertPosDef n).det_pos
  have hmap : Matrix.of (fun i j : Fin (n + 1) =>
        (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹) =
      RingHom.mapMatrix Complex.ofRealHom
        (Matrix.of (fun i j : Fin (n + 1) =>
          (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹)) := by
    ext i j
    show (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹ =
      Complex.ofRealHom (((n + i.1 + j.1 + 1 : ℕ) : ℝ))⁻¹
    rw [map_inv₀, map_natCast]
  rw [hmap, ← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hreal)
theorem hkContinuousDet (k : ℕ) :
    Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℂ → ℂ) := by
  have hfun : (Matrix.det : Matrix (Fin k) (Fin k) ℂ → ℂ) =
      fun M => ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i := by
    funext M
    rw [Matrix.det_apply]
  rw [hfun]
  apply hkContinuousSum
  intro σ _
  apply Continuous.smul continuous_const
  apply hkContinuousProd
  intro i _
  exact (continuous_apply i).comp (continuous_apply (σ i))
theorem hkEntryLimK {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hk : k < n) (i j : Fin (k + 1)) :
    Filter.Tendsto (fun r : ℝ =>
      (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
        ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
          L (1 + (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbase := hkEntryLim hgana hg1 hLg (i.1 + j.1)
  have hfactor : Filter.Tendsto (fun r : ℝ => ((r ^ (n - k) : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpos : 0 < n - k := Nat.sub_pos_of_lt hk
    have h1 : Filter.Tendsto (fun r : ℝ => r ^ (n - k))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Filter.Tendsto (fun r : ℝ => r ^ (n - k))
          (nhds 0) (nhds (0 ^ (n - k))) :=
        (continuous_id.pow (n - k)).tendsto 0
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos)] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
  have hprod := hfactor.mul hbase
  rw [zero_mul] at hprod
  apply hprod.congr'
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((r ^ (n - k) : ℝ) : ℂ) *
        ((((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
          ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
            L (1 + (t : ℂ))) =
        (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
          ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
            L (1 + (t : ℂ)) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1, one_pos, ?_⟩
    intro r _ hrpos
    rw [Set.mem_Ioi] at hrpos
    have hexp : i.1 + j.1 + n + 1 =
        (i.1 + j.1 + k + 1) + (n - k) := by omega
    have hcast : (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) =
        (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
          (((r ^ (n - k))⁻¹ : ℝ) : ℂ) := by
      rw [hexp, pow_add, mul_inv]
      push_cast
      ring
    rw [hcast]
    have hcancel : ((r ^ (n - k) : ℝ) : ℂ) *
          (((r ^ (n - k))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt (pow_pos hrpos (n - k))),
        Complex.ofReal_one]
    have hrearr : ((r ^ (n - k) : ℝ) : ℂ) *
          ((((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
            (((r ^ (n - k))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))) =
        (((r ^ (n - k) : ℝ) : ℂ) *
          (((r ^ (n - k))⁻¹ : ℝ) : ℂ)) *
          ((((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))) := by
      ring
    rw [hrearr, hcancel, one_mul]
  exact hev
theorem hkDetTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hk : k < n) :
    Filter.Tendsto (fun r : ℝ => Matrix.det
        (fun i j : Fin (k + 1) =>
          (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hentry : Filter.Tendsto (fun r : ℝ =>
        ((fun i j : Fin (k + 1) =>
          (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    simpa using hkEntryLimK hgana hg1 hLg hk i j
  have hdet := ((hkContinuousDet (k + 1)).tendsto 0).comp hentry
  rw [Matrix.det_zero] at hdet
  exact hdet
theorem hkDetNotTendstoZero {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ¬ Filter.Tendsto (fun r : ℝ => Matrix.det
        (fun i j : Fin (n + 1) =>
          (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hentry : Filter.Tendsto (fun r : ℝ =>
        ((fun i j : Fin (n + 1) =>
          (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun i j : Fin (n + 1) =>
        g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hbase := hkEntryLim hgana hg1 hLg (i.1 + j.1)
    have hcast : ((i.1 + j.1 + n + 1 : ℕ) : ℂ) =
        ((n + i.1 + j.1 + 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : i.1 + j.1 + n + 1 =
        n + i.1 + j.1 + 1)
    rw [hcast, div_eq_mul_inv] at hbase
    exact hbase
  have hdet := ((hkContinuousDet (n + 1)).tendsto _).comp hentry
  intro hzero
  have hdetval : Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
        g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)) =
      g 1 ^ (n + 1) * Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
        (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)) := by
    rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.of_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin,
      ← mul_smul_comm]
  have hne : Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
        g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)) ≠ 0 := by
    rw [hdetval]
    exact mul_ne_zero (pow_ne_zero (n + 1) hg1) (hkHilbertDetNe n)
  have hnormpos : (0 : ℝ) < ‖Matrix.det (Matrix.of
        (fun i j : Fin (n + 1) =>
          g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))‖ :=
    norm_pos_iff.mpr hne
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hdet
      (‖Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
        g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))‖ / 2)
      (by linarith)
  obtain ⟨δ2, hδ2pos, hδ2⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hzero
      (‖Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
        g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))‖ / 2)
      (by linarith)
  set r : ℝ := min δ1 δ2 / 2 with hrdef
  have hrpos : (0 : ℝ) < r := by
    rw [hrdef]
    positivity
  have hrmem : r ∈ Set.Ioi (0 : ℝ) := hrpos
  have hrdist1 : dist r 0 < δ1 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hrpos, hrdef]
    have hmin : min δ1 δ2 ≤ δ1 := min_le_left δ1 δ2
    linarith [hδ1pos, hmin]
  have hrdist2 : dist r 0 < δ2 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hrpos, hrdef]
    have hmin : min δ1 δ2 ≤ δ2 := min_le_right δ1 δ2
    linarith [hδ2pos, hmin]
  have h1 : dist (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ)))))
        (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))) <
      ‖Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))‖ / 2 :=
    hδ1 hrmem hrdist1
  have h2 : dist (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
              L (1 + (t : ℂ))))) 0 <
      ‖Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))‖ / 2 :=
    hδ2 hrmem hrdist2
  have htri : dist (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹))) 0 ≤
        dist (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
          g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)))
          (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
            (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
              ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
                L (1 + (t : ℂ))))) +
        dist (Matrix.det (Matrix.of (fun i j : Fin (n + 1) =>
            (((r ^ (i.1 + j.1 + n + 1))⁻¹ : ℝ) : ℂ) *
              ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
                L (1 + (t : ℂ))))) 0 :=
    dist_triangle _ _ _
  rw [dist_zero_right, dist_comm (Matrix.det (Matrix.of
    (fun i j : Fin (n + 1) =>
      g 1 * (((n + i.1 + j.1 + 1 : ℕ) : ℂ))⁻¹)))] at htri
  linarith
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedHankelMoment : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun r : ℝ => Matrix.det (fun i j : Fin (k + 1) => (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) * ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) * L (1 + (t : ℂ)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (Module.finrank ℤ E.toAffine.Point = k → ¬ Filter.Tendsto (fun r : ℝ => Matrix.det (fun i j : Fin (k + 1) => (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) * ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) * L (1 + (t : ℂ)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero,
    hLagree, hLne, hLana, hcorr, L', hL'mero, hL'agree⟩ := h E
  have hcorr' : ∀ k : ℕ,
      (k < Module.finrank ℤ E.toAffine.Point →
        Filter.Tendsto (fun r : ℝ => Matrix.det
            (fun i j : Fin (k + 1) =>
              (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
                ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
                  L (1 + (t : ℂ))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (Module.finrank ℤ E.toAffine.Point = k →
        ¬ Filter.Tendsto (fun r : ℝ => Matrix.det
            (fun i j : Fin (k + 1) =>
              (((r ^ (i.1 + j.1 + k + 1))⁻¹ : ℝ) : ℂ) *
                ∫ t in Set.Ioc (0 : ℝ) r, (t : ℂ) ^ (i.1 + j.1) *
                  L (1 + (t : ℂ))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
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
      exact hkDetNotTendstoZero hgana hg1 hLg ((hcorr' n).1 hlt)
    · exact heq
    · exfalso
      exact (hcorr' (Module.finrank ℤ E.toAffine.Point)).2 rfl
        (hkDetTendstoZero hgana hg1 hLg hgt)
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

import Mathlib
import Conjectures.Bsd.ClosureHwClipcovMixedMassBound

noncomputable section

open MeasureTheory ProbabilityTheory

theorem Conjectures.Bsd.ClosureHwMixedboundMassFifth : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ), Conjectures.Bsd.SeedTests.Window.MixedBound S θ d (Conjectures.Bsd.SeedTests.Window.mass S d / 5) ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ (∀ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5) ∧ (∀ (φ a b : ℝ), |Conjectures.Bsd.SeedTests.Window.clipCov φ a b| ≤ 2) ∧ 0 ≤ Conjectures.Bsd.SeedTests.Window.mass S d := by
  intro S θ d
  have hf99 := Conjectures.Bsd.ClosureHwClipcovMixedMassBound S θ d 0 0
  have hmass : 0 ≤ Conjectures.Bsd.SeedTests.Window.mass S d := hf99.2.2.1
  have hK : |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 := hf99.2.2.2.2.1
  have hclip_le : ∀ a x : ℝ, |Conjectures.Bsd.SeedTests.Window.clip a x| ≤ |x| :=
    fun a x => (Conjectures.Bsd.ClosureHwClipcovMixedMassBound S θ d a 0).1 x |>.2
  have hclip_meas : ∀ a : ℝ, Measurable (Conjectures.Bsd.SeedTests.Window.clip a) := by
    intro a
    unfold Conjectures.Bsd.SeedTests.Window.clip
    fun_prop
  have hmean : ∫ x, x ∂Conjectures.Bsd.SeedTests.Window.gauss = 0 := integral_id_gaussianReal
  have hsq : ∫ x, x ^ 2 ∂Conjectures.Bsd.SeedTests.Window.gauss = 2 := by
    have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (2 : NNReal))
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [hmean] using h
  have hint_sq : Integrable (fun x => x ^ 2) Conjectures.Bsd.SeedTests.Window.gauss := by
    by_contra h
    rw [integral_undef h] at hsq
    norm_num at hsq
  have hint_id : Integrable (fun x => x) Conjectures.Bsd.SeedTests.Window.gauss := by
    exact (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hmem1 : MemLp (fun z : ℝ × ℝ => z.1) 2 (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) := by
    simpa using (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_fst (μ := Conjectures.Bsd.SeedTests.Window.gauss) (ν := Conjectures.Bsd.SeedTests.Window.gauss))
  have hmem2 : MemLp (fun z : ℝ × ℝ => z.2) 2 (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) := by
    simpa using (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_snd (μ := Conjectures.Bsd.SeedTests.Window.gauss) (ν := Conjectures.Bsd.SeedTests.Window.gauss))
  have hcov : ∀ φ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.clipCov φ a b| ≤ 2 := by
    intro φ a b
    have hmemlin : MemLp (fun z : ℝ × ℝ => Real.cos φ * z.1 + Real.sin φ * z.2)
        2 (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) :=
      (hmem1.const_mul _).add (hmem2.const_mul _)
    have hint_g : Integrable
        (fun z : ℝ × ℝ => (z.1 ^ 2 + (Real.cos φ * z.1 + Real.sin φ * z.2) ^ 2) / 2)
        (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) :=
      (hmem1.integrable_sq.add hmemlin.integrable_sq).div_const 2
    have hint_fst_sq : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) :=
      hmem1.integrable_sq
    have hint_snd_sq : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) :=
      hmem2.integrable_sq
    have hint_cross : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) :=
      hmem1.integrable_mul hmem2
    have hInt_fst : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) = 2 := by
      have h := integral_map (μ := Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) (f := fun x : ℝ => x ^ 2)
        measurable_fst.aemeasurable (by fun_prop)
      rw [(measurePreserving_fst (μ := Conjectures.Bsd.SeedTests.Window.gauss) (ν := Conjectures.Bsd.SeedTests.Window.gauss)).map_eq] at h
      rw [← h, hsq]
    have hInt_snd : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) = 2 := by
      have h := integral_map (μ := Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) (f := fun x : ℝ => x ^ 2)
        measurable_snd.aemeasurable (by fun_prop)
      rw [(measurePreserving_snd (μ := Conjectures.Bsd.SeedTests.Window.gauss) (ν := Conjectures.Bsd.SeedTests.Window.gauss)).map_eq] at h
      rw [← h, hsq]
    have hInt_cross : ∫ z : ℝ × ℝ, z.1 * z.2 ∂(Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) = 0 := by
      rw [integral_prod_mul (fun x => x) (fun y => y), hmean]
      simp
    have hInt_lin : ∫ z : ℝ × ℝ, (Real.cos φ * z.1 + Real.sin φ * z.2) ^ 2
        ∂(Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) = 2 := by
      have hexp : (fun z : ℝ × ℝ => (Real.cos φ * z.1 + Real.sin φ * z.2) ^ 2) =
          fun z : ℝ × ℝ => Real.cos φ ^ 2 * z.1 ^ 2 +
            (2 * Real.cos φ * Real.sin φ) * (z.1 * z.2) +
            Real.sin φ ^ 2 * z.2 ^ 2 := by
        funext z
        ring
      have hi1 : Integrable (fun z : ℝ × ℝ => Real.cos φ ^ 2 * z.1 ^ 2 +
          (2 * Real.cos φ * Real.sin φ) * (z.1 * z.2)) (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) :=
        (hint_fst_sq.const_mul _).add (hint_cross.const_mul _)
      have hi2 : Integrable (fun z : ℝ × ℝ => Real.sin φ ^ 2 * z.2 ^ 2)
          (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) := hint_snd_sq.const_mul _
      have hi3 : Integrable (fun z : ℝ × ℝ => Real.cos φ ^ 2 * z.1 ^ 2)
          (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) := hint_fst_sq.const_mul _
      have hi4 : Integrable
          (fun z : ℝ × ℝ => (2 * Real.cos φ * Real.sin φ) * (z.1 * z.2))
          (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) := hint_cross.const_mul _
      rw [hexp, integral_add hi1 hi2, integral_add hi3 hi4,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hInt_fst, hInt_cross, hInt_snd]
      have hcs := Real.sin_sq_add_cos_sq φ
      linarith only [hcs]
    have hInt_g : ∫ z : ℝ × ℝ,
        (z.1 ^ 2 + (Real.cos φ * z.1 + Real.sin φ * z.2) ^ 2) / 2
        ∂(Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) = 2 := by
      rw [integral_div, integral_add hint_fst_sq hmemlin.integrable_sq,
        hInt_fst, hInt_lin]
      norm_num
    have heq : Conjectures.Bsd.SeedTests.Window.clipCov φ a b = ∫ z : ℝ × ℝ,
        Conjectures.Bsd.SeedTests.Window.clip a z.1 * Conjectures.Bsd.SeedTests.Window.clip b (Real.cos φ * z.1 + Real.sin φ * z.2)
        ∂(Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss) := by
      have hmeas : Measurable (Conjectures.Bsd.SeedTests.Window.pairAt φ) := by
        unfold Conjectures.Bsd.SeedTests.Window.pairAt
        fun_prop
      have hf : AEStronglyMeasurable
          (fun z : ℝ × ℝ => Conjectures.Bsd.SeedTests.Window.clip a z.1 * Conjectures.Bsd.SeedTests.Window.clip b z.2)
          ((Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss).map (Conjectures.Bsd.SeedTests.Window.pairAt φ)) :=
        (((hclip_meas a).comp measurable_fst).mul
          ((hclip_meas b).comp measurable_snd)).aestronglyMeasurable
      unfold Conjectures.Bsd.SeedTests.Window.clipCov Conjectures.Bsd.SeedTests.Window.pair
      rw [integral_map hmeas.aemeasurable hf]
      rfl
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hint_g
      (Filter.Eventually.of_forall fun z => ?_)).trans_eq hInt_g
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hclip_le a z.1)
      (hclip_le b (Real.cos φ * z.1 + Real.sin φ * z.2))
      (abs_nonneg _) (abs_nonneg _)).trans ?_
    have h := two_mul_le_add_sq |z.1| |Real.cos φ * z.1 + Real.sin φ * z.2|
    rw [sq_abs, sq_abs] at h
    linarith only [h]
  have hmixed : ∀ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 := by
    intro a b
    have htent : ∀ x : ℝ, 0 ≤ Conjectures.Bsd.SeedTests.Window.tent x ∧ Conjectures.Bsd.SeedTests.Window.tent x ≤ Conjectures.Bsd.SeedTests.Window.width := by
      intro x
      unfold Conjectures.Bsd.SeedTests.Window.tent
      exact ⟨le_max_right _ _, max_le (by linarith [abs_nonneg x])
        Conjectures.Bsd.SeedTests.Window.width_pos.le⟩
    have hterm : ∀ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d,
        |Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b| ≤
          Conjectures.Bsd.SeedTests.Window.width * (Conjectures.Bsd.SeedTests.Window.weight q * 2) := by
      intro q _
      have hw := (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
      have ht := htent (d - Conjectures.Bsd.SeedTests.Window.shift q)
      have h1 : |Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b| =
          Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg ht.1]
      rw [h1]
      calc Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|
          ≤ Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.width * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hw) (hcov _ a b)
              (abs_nonneg _) (mul_nonneg hw Conjectures.Bsd.SeedTests.Window.width_pos.le)
        _ = Conjectures.Bsd.SeedTests.Window.width * (Conjectures.Bsd.SeedTests.Window.weight q * 2) := by ring
    have hbound : |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.width * 2 * Conjectures.Bsd.SeedTests.Window.mass S d := by
      calc |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b|
          = |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
              Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b| := rfl
        _ ≤ ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, |Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
              Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.width * (Conjectures.Bsd.SeedTests.Window.weight q * 2) :=
            Finset.sum_le_sum hterm
        _ = Conjectures.Bsd.SeedTests.Window.width * 2 * Conjectures.Bsd.SeedTests.Window.mass S d := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            show Conjectures.Bsd.SeedTests.Window.width * ((∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) * 2) =
              Conjectures.Bsd.SeedTests.Window.width * 2 * (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q)
            ring
    have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
    rw [hw] at hbound
    linarith only [hbound]
  exact ⟨⟨hK, hmixed⟩, hK, hmixed, hcov, hmass⟩

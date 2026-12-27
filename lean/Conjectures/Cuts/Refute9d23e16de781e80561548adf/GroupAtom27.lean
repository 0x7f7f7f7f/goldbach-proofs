import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupWeight27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedSharp27

open Real MeasureTheory Finset

namespace P61.Base.Packet
noncomputable section

variable {B : Base} {D : B.BlockKernel} {τ R U c₀ c₁ x : ℝ} {i t : ℕ × ℤ}
  {E : Finset (ℕ × ℤ)} {g : ℕ × ℤ → ℝ → ℂ} {G : ℕ × ℤ → ℝ}
  {target : ℕ × ℤ → ℂ} {k : ℕ}

def multiplier (B : Base) (τ R U : ℝ) : ℝ :=
  lossFactor B τ R U * fourierLoss

theorem multiplier_nonneg (B : Base) (τ : ℝ) (hR : 0 ≤ R) (hU : 0 ≤ U) :
    0 ≤ multiplier B τ R U := by
  have ht := transfer_pos τ
  have hf : 0 < fourierLoss := by norm_num [fourierLoss]
  unfold multiplier lossFactor
  positivity

private theorem cost_mul (z : ℝ) :
    cost (z * c₀) (z * c₁) x k = z * cost c₀ c₁ x k := by
  unfold cost
  split <;> ring

theorem leading (hi : B.Valid i) (a : ℂ) {j : ℕ}
    (hμ : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) :
    ‖a / B.firstFactor j i‖ * B.α⁻¹ ^ (j+1) ≤ ‖a‖ * B.mass i ^ 2 := by
  rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ (B.firstFactor_pos hi hμ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.firstFactor_mass hi hμ) (norm_nonneg _)

def ProductEstimate (D : B.BlockKernel) (τ : ℝ)
    (g : ℕ × ℤ → ℝ → ℂ) (G : ℕ × ℤ → ℝ) (i t : ℕ × ℤ) (c₀ c₁ x : ℝ) : Prop :=
  ∀ {k : ℕ} (u : Word k) (b : Bool) (d : ℕ),
    gevrey (width B τ k) (amplitude D (g i) u b (interior B τ i) d t)
      (B.α⁻¹ ^ (interior B τ i + 1) * G i * B.mass t * gain B τ i k * cost c₀ c₁ x k)

private theorem bound_atom (hτ : 0 < τ) (hi : B.Valid i) (hU : 0 ≤ U)
    (hg : 0 ≤ G i) (hG : B.mass i ^ 5 * G i ≤ U * exp (√(scale B τ i) / 4))
    (ha : ‖target i‖ * weight B τ i ≤ R)
    (hμ : |B.mu i| * B.α⁻¹ ^ (interior B τ i + 1) ≤ 1 / 4)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hx : 0 ≤ x)
    (hr : ∀ y, g i y ≠ 0 → |y| < 1/2)
    (hP : ProductEstimate D τ g G i t c₀ c₁ x)
    (u : Word k) (b : Bool) (d : ℕ) :
    IntegrableOn (atom D (scaled B τ target g i) u b (interior B τ i) d t)
      (Set.Icc (-(1/2 : ℝ)) (1/2)) ∧
    ‖∫ y in Set.Icc (-(1/2 : ℝ)) (1/2),
      atom D (scaled B τ target g i) u b (interior B τ i) d t y‖ * weight B τ t ≤
      cost (multiplier B τ R U * c₀) (multiplier B τ R U * c₁) x k * (B.mass i)⁻¹ ^ 2 := by
  let f := amplitude D (g i) u b (interior B τ i) d t
  let z := frequency B t i k
  let j := interior B τ i
  let a := target i / B.firstFactor j i
  let C := B.α⁻¹ ^ (j + 1) * G i * B.mass t * gain B τ i k * cost c₀ c₁ x k
  have hf : gevrey (width B τ k) f C := hP u b d
  have hs (y : ℝ) (hy : f y ≠ 0) : |y| < 1/2 := hr y (by
    intro he
    exact hy (by simp [f, amplitude, he]))
  have he : atom D (scaled B τ target g i) u b j d t =
      fun y => a * (f y * e (z * y)) :=
    funext (atom_modulated D τ target g t i u b d)
  rw [he]
  refine ⟨((SeedDecay.integrable_line hf hs z).const_mul _).integrableOn, ?_⟩
  have he' (y : ℝ) (hy : y ∉ Set.Icc (-(1/2 : ℝ)) (1/2)) : f y * e (z * y) = 0 := by
    have hzero : f y = 0 := by_contra fun hn => hy (abs_le.mp (hs y hn).le)
    rw [hzero, zero_mul]
  have hF : ‖∫ y, f y * e (z*y)‖ ≤ C * fourierLoss * decay B τ t i k := by
    refine (SeedDecay.sharp_line hf hs (show (0 : ℝ) ≤ 63/64 by norm_num)
      (by norm_num) z).trans ?_
    rw [fourierLoss, ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (decay_le hτ B t i k)
      (div_nonneg hf.nonneg (by norm_num))

  have hw : 0 ≤ weight B τ t := (exp_pos _).le
  have hc : 0 ≤ cost c₀ c₁ x k := by unfold cost; split <;> positivity
  have ht : 0 ≤ B.mass t := abs_nonneg _
  have hd : 0 ≤ decay B τ t i k := (exp_pos _).le
  have hq := B.q_pos
  have hn : 0 ≤ gain B τ i k := by unfold gain; split <;> positivity
  have hl : 0 ≤ fourierLoss := by norm_num [fourierLoss]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero he', norm_mul, cost_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (norm_nonneg _)) hw).trans ?_
  let P := B.mass t * decay B τ t i k * gain B τ i k * weight B τ t
  have hP' : 0 ≤ P := by unfold P; positivity
  calc
    _ = ‖a‖ * B.α⁻¹ ^ (j + 1) * (G i * P) * (fourierLoss * cost c₀ c₁ x k) := by
      unfold C P
      ring
    _ ≤ ‖target i‖ * B.mass i ^ 2 * (G i * P) * (fourierLoss * cost c₀ c₁ x k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (leading hi (target i) hμ) (by positivity)) (by positivity)
    _ ≤ lossFactor B τ R U * (B.mass i)⁻¹ ^ 2 * (fourierLoss * cost c₀ c₁ x k) := by
      rw [← mul_assoc _ (G i)]
      exact mul_le_mul_of_nonneg_right (pay_source hτ hi hU hg hG ha t k) (by positivity)
    _ = _ := by unfold multiplier; ring

theorem Tests.of_gevrey (hτ : 0 < τ) (hU : 0 ≤ U) (hv : ∀ i ∈ E, B.Valid i)
    (ha : InBall E (weight B τ) R target)
    (hμ : ∀ i ∈ E, |B.mu i| * B.α⁻¹ ^ (interior B τ i + 1) ≤ 1 / 4)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hx : 0 ≤ x)
    (hg : ∀ i ∈ E, 0 ≤ G i)
    (hG : ∀ i ∈ E, B.mass i ^ 5 * G i ≤ U * exp (√(scale B τ i) / 4))
    (hr : ∀ i ∈ E, ∀ y, g i y ≠ 0 → |y| < 1/2)
    (hcont : ∀ i ∈ E, Continuous (g i))
    (he : ∀ i ∈ E, (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2),
      modulated B (g i) i y * e (-(B.lam t / B.q) * y)) = if t = i then 1 else 0)
    (hP : ∀ i ∈ E, ProductEstimate D τ g G i t c₀ c₁ x) :
    Tests D E (interior B τ) (scaled B τ target g) t (target t) (weight B τ t)
      (multiplier B τ R U * c₀) (multiplier B τ R U * c₁) x := by
  refine ⟨?_, ?_, fun i hi _ => bound_atom hτ (hv i hi) hU (hg i hi) (hG i hi)
    (ha.2 i hi) (hμ i hi) hc₀ hc₁ hx (hr i hi) (hP i hi)⟩
  · intro i hi
    have h := hcont i hi
    apply Continuous.integrableOn_Icc
    unfold scaled modulated e
    fun_prop
  · intro i hi
    simp only [scaled, mul_assoc, integral_const_mul]
    rw [he i hi]
    by_cases ht : t = i
    · subst t
      simp
    · simp [ht, Ne.symm ht]

end
end P61.Base.Packet

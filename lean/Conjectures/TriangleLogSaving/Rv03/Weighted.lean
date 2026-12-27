import Conjectures.TriangleLogSaving.Rv03.Mixed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integral estimates on one complex rectangle. No joint density is needed. -/
noncomputable section
namespace TriangleRv03
open MeasureTheory

def rho (a : ℂ) := 1 + spike a + |lg a| ^ 7
def four (a b c d : ℂ) := rho a + rho b + rho c + rho d

lemma rho_one (a : ℂ) : 1 ≤ rho a :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (spike_nn a)) (by positivity)

lemma rho_nn (a : ℂ) : 0 ≤ rho a := zero_le_one.trans (rho_one a)

lemma lg_le (a : ℂ) : |lg a| ≤ rho a := by
  rcases le_total |lg a| 1 with h|h
  · exact h.trans (rho_one a)
  exact (le_self_pow₀ h (by decide : (7:ℕ) ≠ 0)).trans
    (le_add_of_nonneg_left (by have := spike_nn a; positivity))

lemma lg_sq_le (a : ℂ) : |lg a|^2 ≤ rho a := by
  rcases le_total |lg a| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (rho_one a)
  exact (pow_le_pow_right₀ h (by decide : 2 ≤ (7:ℕ))).trans
    (le_add_of_nonneg_left (by have := spike_nn a; positivity))

lemma four_nn (a b c d : ℂ) : 0 ≤ four a b c d := by
  unfold four
  linarith only [rho_nn a, rho_nn b, rho_nn c, rho_nn d]

lemma four_each (a b c d : ℂ) :
    rho a ≤ four a b c d ∧ rho b ≤ four a b c d ∧
    rho c ≤ four a b c d ∧ rho d ≤ four a b c d := by
  unfold four
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [rho_nn a, rho_nn b, rho_nn c, rho_nn d]

lemma loss_le (a b c d : ℂ) : loss a b c d ≤ four a b c d := by
  have h (x : ℂ) : 1 + spike x ≤ rho x := le_add_of_nonneg_right (by positivity)
  exact add_le_add (add_le_add (add_le_add (h a) (h b)) (h c)) (h d)

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

lemma integral_square (hv : ν.real Set.univ ≤ 100) {f R : α → ℝ} {C : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hR : Integrable R ν)
    (h : ∀ᵐ z ∂ν, f z^2 ≤ C * R z) :
    (∫ z, f z ∂ν)^2 ≤ 100 * C * ∫ z, R z ∂ν := by
  let I := ∫ z, f z ∂ν
  have hi : 0 ≤ I := integral_nonneg hf
  have he : (∫ z, 2 * I * f z ∂ν) ≤ ∫ z, (100*C*R z + I^2/100) ∂ν := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall
      (fun z => mul_nonneg (by positivity) (hf z)))
      ((hR.const_mul _).add (integrable_const _)) ?_
    filter_upwards [h] with z hz
    linarith only [sq_nonneg (I-100*f z),hz]
  rw [integral_const_mul, integral_add (hR.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at he
  change 2*I*I ≤ _ at he
  change I^2 ≤ _
  linarith only [he, mul_le_mul_of_nonneg_right hv (sq_nonneg I)]

lemma integral_pair (hv : ν.real Set.univ ≤ 100) {f g T R : α → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (ht : ∀ z, 0 ≤ T z) (hr : ∀ z, 0 ≤ R z)
    (ht' : Integrable T ν) (hr' : Integrable R ν) (hi : Integrable (fun z => T z * R z) ν)
    (h : ∀ᵐ z ∂ν, ∀ w, f z * g w ≤ C * T z * (R z + R w)) :
    (∫ z, f z ∂ν) * (∫ w, g w ∂ν) ≤
      100 * C * ((∫ z, T z * R z ∂ν) + (∫ z, T z ∂ν) * ∫ z, R z ∂ν) := by
  have h₁ : (∫ z, f z * (∫ w, g w ∂ν) ∂ν) ≤
      ∫ z, 100 * C * (T z * R z + T z * ∫ w, R w ∂ν) ∂ν := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall
      (fun z => mul_nonneg (hf z) (integral_nonneg hg)))
      ((hi.add (ht'.mul_const _)).const_mul _) ?_
    filter_upwards [h] with z hz
    have hh : (∫ w, f z * g w ∂ν) ≤ ∫ w, C * T z * (R z + R w) ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall
        (fun w => mul_nonneg (hf z) (hg w))) (((integrable_const _).add hr').const_mul _)
        (Filter.Eventually.of_forall hz)
    rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hr',
      integral_const, smul_eq_mul] at hh
    apply hh.trans
    rw [show 100 * C * (T z * R z + T z * ∫ w, R w ∂ν) =
      C * T z * (100 * R z + 100 * ∫ w, R w ∂ν) by ring]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hv (hr z))
        (le_mul_of_one_le_left (integral_nonneg hr) (by norm_num))) (mul_nonneg hc (ht z))
  rwa [integral_mul_const,integral_const_mul,integral_add hi (ht'.mul_const _),
    integral_mul_const] at h₁

def cost (ν : Measure α) (T R : α → ℝ) :=
  (∫ z, (T z + ∫ w, T w ∂ν) * R z ∂ν)

lemma cost_eq {T R : α → ℝ} (hr : Integrable R ν)
    (hi : Integrable (fun z => T z * R z) ν) :
    cost ν T R = (∫ z, T z * R z ∂ν) + (∫ z, T z ∂ν) * ∫ z, R z ∂ν := by
  unfold cost
  simp_rw [add_mul]
  rw [integral_add hi (hr.const_mul _),integral_const_mul]

lemma cost_nn {T R : α → ℝ} (ht : ∀ z, 0 ≤ T z) (hr : ∀ z, 0 ≤ R z) :
    0 ≤ cost ν T R :=
  integral_nonneg fun z => mul_nonneg (le_add_of_le_of_nonneg (ht z) (integral_nonneg ht)) (hr z)

lemma cost_le {T R : α → ℝ} (ht : ∀ z, 0 ≤ T z) (hr : ∀ z, 0 ≤ R z)
    (hr' : Integrable R ν) (hi : Integrable (fun z => T z * R z) ν) :
    (∫ z, T z * R z ∂ν) ≤ cost ν T R := by
  rw [cost_eq hr' hi]
  exact le_add_of_nonneg_right (mul_nonneg (integral_nonneg ht) (integral_nonneg hr))

structure Reading (ν : Measure α) (B : ℝ) (f : α → ℂ) (w : ℂ) (v : ℝ) : Prop where
  nz : ∀ᵐ z ∂ν, f z ≠ 0
  int : Integrable (fun z => rho (f z)) ν
  bound : ‖w‖ + |v| ≤ B * (∫ z, |lg (f z)| ∂ν)

lemma Reading.single {f : α → ℂ} {w : ℂ} {v B : ℝ}
    (h : Reading ν B f w v) (hv : ν.real Set.univ ≤ 100) (hb : 1 ≤ B) :
    |‖w‖^2 - v| ≤ 101 * B^2 * ∫ z, rho (f z) ∂ν := by
  have hB := zero_le_one.trans hb
  have hI : 0 ≤ ∫ z, rho (f z) ∂ν := integral_nonneg fun z => rho_nn _
  have hl : (∫ z, |lg (f z)| ∂ν) ≤ (∫ z, rho (f z) ∂ν) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) h.int
      (Filter.Eventually.of_forall fun _ => lg_le _)
  have hs := integral_square (C := 1) hv (f := fun z => |lg (f z)|)
    (fun _ => abs_nonneg _) h.int (Filter.Eventually.of_forall fun z => by
      simpa only [one_mul] using lg_sq_le (f z))
  have hw := pow_le_pow_left₀ (norm_nonneg w)
    ((le_add_of_nonneg_right (abs_nonneg v)).trans h.bound) 2
  rw [mul_pow] at hw
  have hd := (le_add_of_nonneg_left (norm_nonneg w)).trans h.bound
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith only [hw,hd,mul_le_mul_of_nonneg_left hs (sq_nonneg B),
    mul_le_mul_of_nonneg_left hl hB,
    mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) hI]

end TriangleRv03

import Conjectures.Cuts.Refute9d23e16de781e80561548adf.MixDensity

open Finset ComplexConjugate

namespace P61.Base

def InBall (E : Finset (ℕ × ℤ)) (W : ℕ × ℤ → ℝ) (R : ℝ) (a : ℕ × ℤ → ℂ) : Prop :=
  (∀ i ∈ E, a (barFreq i) = conj (a i)) ∧ ∀ i ∈ E, ‖a i‖ * W i ≤ R

structure Realizes (B : Base) (E : Finset (ℕ × ℤ)) (W : ℕ × ℤ → ℝ)
    (R : ℝ) (L Q : ℕ) : Prop where
  radius : 0 < R
  weight : ∀ i ∈ E, 1 ≤ W i
  length : L ≤ Q
  approx : ∀ a, InBall E W R a → ∃ ρ : WordDensity, B.Consistent ρ Q ∧
    ∀ i ∈ E, ‖B.coeff ρ L i - a i‖ * W i ≤ 2 / 3 * R

variable {B : Base} {E : Finset (ℕ × ℤ)} {W : ℕ × ℤ → ℝ} {R : ℝ} {L Q : ℕ}

namespace Realizes

theorem of_remainder (hR : 0 < R) (hw : ∀ i ∈ E, 1 ≤ W i) (hL : L ≤ Q)
    (z : ℕ × ℤ → ℂ) (hz : ∀ i ∈ E, ‖z i‖ * W i ≤ R / 3)
    (h : ∀ a, InBall E W R a → ∃ ρ : WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖B.coeff ρ L i - z i - a i‖ * W i ≤ R / 3) :
    B.Realizes E W R L Q := by
  refine ⟨hR, hw, hL, ?_⟩
  intro a ha
  obtain ⟨ρ, hρ, he⟩ := h a ha
  refine ⟨ρ, hρ, ?_⟩
  intro i hi
  rw [show B.coeff ρ L i - a i = (B.coeff ρ L i - z i - a i) + z i by abel]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by linarith [hw i hi])).trans ?_
  rw [add_mul]
  linarith [he i hi, hz i hi]

theorem step (h : B.Realizes E W R L Q) {t : ℝ} (ht : 0 < t)
    {ρ : WordDensity} (hρ : B.Consistent ρ Q)
    (hu : ∀ i ∈ E, ‖B.coeff ρ L i‖ * W i ≤ t * R) :
    ∃ ρ' : WordDensity, B.Consistent ρ' Q ∧
      ∀ i ∈ E, ‖B.coeff ρ' L i‖ * W i ≤ (t * (2 / 3)) * R := by
  let a := fun i => -(t⁻¹ • B.coeff ρ L i)
  have ha : InBall E W R a := by
    constructor
    · intro i _
      simp only [a, B.coeff_bar, map_neg, RCLike.conj_smul]
    · intro i hi
      rw [show a i = -(t⁻¹ • B.coeff ρ L i) from rfl, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_assoc, inv_mul_le_iff₀ ht]
      exact hu i hi
  obtain ⟨σ, hσ, hs⟩ := h.approx a ha
  let p := 1 / (1 + t)
  let q := t / (1 + t)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hsum : p + q = 1 := by
    unfold p q
    rw [← add_div, div_self (by positivity)]
  have hqp : q * t⁻¹ = p := by unfold p q; field_simp
  have hqt : q ≤ t := div_le_self ht.le (le_add_of_nonneg_right ht.le)
  refine ⟨mixDensity p q ρ σ, hρ.mix hσ hp hq hsum, ?_⟩
  intro i hi
  have he : B.coeff (mixDensity p q ρ σ) L i = q • (B.coeff σ L i - a i) := by
    unfold a
    rw [coeff_mix hρ hσ h.length, sub_neg_eq_add, smul_add, smul_smul, hqp, add_comm]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, mul_assoc, mul_assoc t]
  exact (mul_le_mul_of_nonneg_left (hs i hi) hq).trans
    (mul_le_mul_of_nonneg_right hqt (by have := h.radius; positivity))

theorem iterate (h : B.Realizes E W R L Q) (n : ℕ) :
    ∃ ρ : WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖B.coeff ρ L i‖ * W i ≤ (2 / 3) ^ n * R := by
  induction n with
  | zero =>
    have ha : InBall E W R (fun _ => 0) := by
      exact ⟨by simp, fun _ _ => by simpa using h.radius.le⟩
    obtain ⟨ρ, hρ, hs⟩ := h.approx _ ha
    refine ⟨ρ, hρ, fun i hi => ?_⟩
    have hi' := hs i hi
    rw [sub_zero] at hi'
    rw [pow_zero]
    linarith [h.radius]
  | succ n ih =>
    obtain ⟨ρ, hρ, hs⟩ := ih
    rw [pow_succ]
    exact h.step (by positivity) hρ hs

theorem small (h : B.Realizes E W R L Q) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : WordDensity, B.Consistent ρ Q ∧ ∀ i ∈ E, ‖B.coeff ρ L i‖ ≤ η := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη h.radius) (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨ρ, hρ, hs⟩ := h.iterate n
  refine ⟨ρ, hρ, fun i hi => ?_⟩
  exact (le_mul_of_one_le_right (norm_nonneg _) (h.weight i hi)).trans
    ((hs i hi).trans ((lt_div_iff₀ h.radius).mp hn).le)

end Realizes

def TargetLaws (B : Base) : Prop :=
  ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀ : ℕ, ∃ L ≥ L₀, ∀ Q ≥ L, ∃ W R, B.Realizes E W R L Q

theorem TargetLaws.densityLaws (h : B.TargetLaws) : B.DensityLaws := by
  intro N hN η hη L₀
  let E := B.freqSet N ∪ (B.freqSet N).image barFreq
  have he : E.Nonempty := by
    refine ⟨B.reduced 1, mem_union_left _ (B.reduced_mem (by decide) ?_)⟩
    exact Nat.succ_le_of_lt hN
  have hv : ∀ i ∈ E, B.Valid i := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact B.freqSet_valid hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [Valid, barFreq, neg_ne_zero, dvd_neg] using B.freqSet_valid hj
  have hb : ∀ i ∈ E, barFreq i ∈ E := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [barFreq_barFreq]
    exact mem_union_left _ hj
  obtain ⟨L, hL, hw⟩ := h E he hv hb L₀
  refine ⟨L, hL, fun Q hQ => ?_⟩
  obtain ⟨W, R, hr⟩ := hw Q (by omega)
  obtain ⟨ρ, hρ, hs⟩ := hr.small hη
  exact ⟨ρ, hρ, fun i hi => hs i (mem_union_left _ hi)⟩

end P61.Base

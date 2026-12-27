import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.MarkedLattices
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RealClasses
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Hecke

section
/- The two facts below about a CM marking use the arithmetic forms and
the Hecke representatives of the Serre uniformity library. Their proofs
adapt the kernel restriction of S13Hecke and the sheet separation of
S27Matrix (lsernau/abc-lean, Apache-2.0, Copyright 2026 Anthropic, PBC).
Here the level-one form of weight two also tracks the multiplier on
tangent spaces, distinguishing the two conjugate endomorphisms. -/

namespace HqqTwin.CM
noncomputable section
open Matrix UpperHalfPlane Modular Modular.HqqCM ModularForm Finset
open scoped Classical MatrixGroups

variable {m N p q : ℕ} [NeZero N] {g : ℂ ≃+* ℂ} {M : MatMod N}
    {X Y : MatInt} {z w : ℍ}

def Regular (z : ℍ) := E₄ z * E₆ z ≠ 0

lemma regular_at (h : Pair p q) (hx : Mark (p*q) z X) : Regular z := by
  intro he
  obtain ⟨c,h₄,h₆,hc⟩ : ∃ c : ℍ, c ^ 4 * E₄ z = E₄ z ∧ c ^ 6 * E₆ z = E₆ z ∧
      (c = ρ ∨ c = UpperHalfPlane.I) := by
    rcases mul_eq_zero.mp he with h4|h6
    · refine ⟨ρ,by simp [h4],?_,Or.inl rfl⟩
      have hp : (ρ : ℂ)^3 = 1 := by linear_combination ((ρ : ℂ)-1) * ρ_sq
      rw [show (6 : ℕ) = 3*2 by decide,pow_mul,hp,one_pow,one_mul]
    · exact ⟨UpperHalfPlane.I,by simp,by simp [h6],Or.inr rfl⟩
  obtain ⟨γ,_,hden⟩ := exists_smul_eq_and_denom_eq h₄ h₆
  obtain ⟨ha,_,hr⟩ := mark_shape (prod_pos h) hx
  obtain ⟨hI,hρ⟩ := denom_exclude h ha hr (γ 1 0) (γ 1 1)
  rw [ModularGroup.denom_apply] at hden
  rcases hc with rfl|rfl
  · exact hρ hden
  · exact hI hden

lemma lower_galois (h : IsGaloisMatrix g z w M) [NeZero m] (dvd : m ∣ N) :
    IsGaloisMatrix g z w (lower dvd M) := by
  intro f hf
  obtain ⟨F,hF,e⟩ := hf.exists_of_dvd dvd
  have he := h F hF
  rw [e,e,map_one] at he
  exact he

private lemma preserves_nonzero (h : IsGaloisMatrix g z w M) (hz : Regular z) :
    Regular w := by
  let f := fun _ : MatMod N => levelOneMonomial N 3 2 (-2)
  have hf : f ∈ arithmeticForms N 0 := levelOneMonomial_mem_arithmeticForms 3 2 (-2)
  have ne : f 1 z ≠ 0 := by
    obtain ⟨hn,hk⟩ := mul_ne_zero_iff.mp hz
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) (pow_ne_zero 2 hk))
      (zpow_ne_zero _ (discriminant_ne_zero z))
  have he := (map_ne_zero_iff g g.injective).mpr ne
  rw [h f hf] at he
  intro hw
  rcases mul_eq_zero.mp hw with h' | h' <;> exact he (by simp [f,h'])

private lemma distinguish (hz : Regular z) {M₁ M₂ : MatMod N}
    (he : ∀ f ∈ arithmeticForms N 0, f M₁ z = f M₂ z) : M₁ = M₂ ∨ M₁ = -M₂ := by
  by_contra hn
  obtain ⟨k,f,hf,hsep⟩ := exists_mem_arithmeticForms_ne hn
  obtain ⟨F,hF,hv⟩ := hf.exists_apply_eq_mul_div k k k (by ring)
  have ha := (he F hF).symm
  obtain ⟨h₄,h₆⟩ := mul_ne_zero_iff.mp hz
  simp [hv,discriminant_ne_zero,h₄,h₆,hsep z] at ha

/-- On a non-exceptional curve, the two level bases determine the
isogeny matrix up to the sign of its differential. -/
lemma galois_end (h : IsGaloisMatrix g z w M) (hz : Regular z) (hx : IsIsogeny X z z) :
    ∃ Y, IsIsogeny Y w w ∧ Y.det = X.det ∧ M * red N X = red N Y * M := by
  obtain ⟨Y,hy,hd,he⟩ := h.exists_isIsogeny_map_apply_reduce_eq hx h.map_jInvariant
  have H : ∀ f ∈ arithmeticForms N 0, f (M * red N X) w = f (red N Y * M) w :=
    fun f hf => (h.map_apply hf (reduce N X)).symm.trans (he f hf)
  rcases distinguish (preserves_nonzero h hz) H with e|e
  · exact ⟨Y,hy,hd,e⟩
  · refine ⟨-Y,?_,(negate_det Y).trans hd,by rw [map_neg,neg_mul,e]⟩
    simpa only [neg_one_zsmul] using
      (isIsogeny_smul_iff (X := Y) (show (-1 : ℤ) ≠ 0 by decide)).mpr hy

/-- A ratio of two weight-two forms is transported exactly at any point
where the auxiliary weight-ten factor and the denominator are nonzero. -/
lemma weight_two_ratio (h : IsGaloisMatrix g z w M) (hz : Regular z)
    {f F : MatMod N → QSeriesFunction N} (hf : IsArithmeticForm 2 f)
    (hF : IsArithmeticForm 2 F) :
    g (f 1 z / F 1 z) = f M w / F M w := by
  obtain ⟨A,hA,hA'⟩ := hf.exists_apply_eq_mul_div 1 1 1 (by decide)
  obtain ⟨B,hB,hB'⟩ := hF.exists_apply_eq_mul_div 1 1 1 (by decide)
  have eq (τ : ℍ) (hτ : Regular τ) (U : MatMod N) :
      f U τ / F U τ = A U τ / B U τ := by
    rw [hA',hB',pow_one,pow_one,pow_one,div_div_div_cancel_right₀ (discriminant_ne_zero τ),
      mul_div_mul_left _ _ hτ]
  rw [eq z hz, map_div₀, h A hA, h B hB, eq w (preserves_nonzero h hz)]

private def weightTwo (N : ℕ) [NeZero N] := levelOneMonomial N 2 1 (-1)

private lemma weightTwo_form (N : ℕ) [NeZero N] :
    IsArithmeticForm 2 (fun _ : MatMod N => weightTwo N) := by
  change (fun _ => levelOneMonomial N 2 1 (-1)) ∈ arithmeticForms N 2
  exact levelOneMonomial_mem_arithmeticForms (N := N) 2 1 (-1)

private lemma weightTwo_ne (N : ℕ) [NeZero N] (hz : Regular z) : weightTwo N z ≠ 0 := by
  obtain ⟨h4,h6⟩ := mul_ne_zero_iff.mp hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h4) (pow_ne_zero 1 h6))
    (zpow_ne_zero _ (discriminant_ne_zero z))

private def cut (d : m ∣ N) (X : IM) (W : MatMod N) : QSeriesFunction N :=
  if lower d W * red m X.adjugate = 0 then weightTwo N else 0

private lemma cut_form (d : m ∣ N) (X : IM) : IsArithmeticForm 2 (cut d X) := by
  refine (weightTwo_form N).ite_zero (fun W => lower d W * red m X.adjugate = 0) ?_
  intro U W hu
  rw [map_mul,Matrix.mul_assoc,(hu.map (lower d)).mul_right_eq_zero]

/-- Evaluation of the Hecke sum at a specified kernel. -/
private lemma select_term (d : m ∣ N) (hm : 0 < m) (hu : IsUnit M)
    (he : M * red N X = red N Y * M) (hd : Y.det = m) (w : ℍ) :
    heckeOperator (cut_form d X).mem_forms m M w = slash 2 Y (weightTwo N) w := by
  obtain ⟨Z,hz,γ,hγ⟩ := exists_eq_mul_heckeReps hm hd
  have eq (W : IM) : lower d (red N W * M) * red m X.adjugate = 0 ↔
      reduce m W * reduce m Z.adjugate = 0 := by
    rw [kernel_change hu d he,hγ,kernel_of_basis]
    rfl
  have law : slash 2 γ (weightTwo N) = weightTwo N :=
    slash_coe_eq_iff.mpr (fun z => (weightTwo_form N).mem_forms γ 1 z)
  rw [heckeOperator_apply]
  calc
    _ = ∑ W ∈ heckeReps m with reduce m W * reduce m Z.adjugate = 0,
        slash 2 W (weightTwo N) w := by
      rw [sum_filter]
      refine sum_congr rfl fun W _ => ?_
      change slash 2 W (cut d X (red N W * M)) w = _
      unfold cut
      by_cases hv : reduce m W * reduce m Z.adjugate = 0
      · rw [ite_eq_left ((eq W).mpr hv),ite_eq_left hv]
      · rw [ite_eq_right (mt (eq W).mp hv),ite_eq_right hv]
        simp [slash]
    _ = slash 2 Z (weightTwo N) w := sum_heckeReps_adjugate hz _
    _ = _ := by rw [hγ,slash_mul γ (det_pos_of_mem_heckeReps hz),law]

lemma multiplier_sq (h : IsGaloisMatrix g z w M) (hz : Regular z)
    (hx : IsIsogeny X z z) (hy : IsIsogeny Y w w)
    (he : M * red N X = red N Y * M) (hd : Y.det = X.det)
    (d : X.det.natAbs ∣ N) :
    (g (rowValue X 1 z))^2 = rowValue Y 1 w ^ 2 := by
  let m := X.det.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hx.1.ne'
  have ed : X.det = (m : ℤ) := by
    have := hx.1
    unfold m
    omega
  have ht := weight_two_ratio h hz ((cut_form d X).heckeOperator m) (weightTwo_form N)
  rw [show (heckeOperator (cut_form d X).mem_forms m 1 z) =
      slash 2 X (weightTwo N) z from select_term d hm isUnit_one (by simp) ed z,
    select_term d hm h.isUnit he (hd.trans ed)] at ht
  simp only [slash, hx.2, hy.2, hd, mul_div_cancel_right₀ _ (weightTwo_ne N hz),
    mul_div_cancel_right₀ _ (weightTwo_ne N (preserves_nonzero h hz)),
    zpow_ofNat, map_pow, map_div₀, map_intCast, div_pow] at ht
  have hn : (X.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hx.1.ne'
  rw [div_eq_mul_inv,div_eq_mul_inv] at ht
  exact inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hn) ht)

end
end HqqTwin.CM
end

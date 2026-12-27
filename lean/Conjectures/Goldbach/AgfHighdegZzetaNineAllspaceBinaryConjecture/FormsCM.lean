import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Rays
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ConductorBounds

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ConductorBounds in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open Finset
open scoped Classical BigOperators
namespace NineCM.Band
open NineCM.Field Supply

abbrev Axis := Fin 6
abbrev Space := Axis → ℝ

def axisVec : Axis → Triple :=
  ![((1,0,0),0),((0,1,0),0),((0,0,1),0),(0,(1,0,0)),(0,(0,1,0)),(0,(0,0,1))]

def vals (v : Triple) : Axis → ℤ := ![v.1.1,v.1.2.1,v.1.2.2,v.2.1,v.2.2.1,v.2.2.2]
lemma vals_le {v : Triple} {r : ℝ} (h : ‖v‖ ≤ r) (i : Axis) : |(vals v i : ℝ)| ≤ r := by
  rw [Prod.norm_def,max_le_iff,Cubic81.Supply.height_iff,Cubic81.Supply.height_iff] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

lemma axes_short (i : Axis) : ‖axisVec i‖ ≤ 1 := by
  fin_cases i <;> norm_num [axisVec,Prod.norm_def]

lemma vals_expand (v : Triple) : ∑ i, (vals v i) • axisVec i = v := by
  rcases v with ⟨⟨a,b,c⟩,d,e,f⟩
  ext <;> simp [Fin.sum_univ_succ,vals,axisVec]

abbrev Tone := AddChar Triple ℂ
def Unitary (k : Tone) : Prop := ∀ v, ‖k v‖ = 1

def angular (k : Tone) : Space := fun i => Complex.arg (k (axisVec i))

def phaseForm (w : Space) : Triple →+ ℝ where
  toFun v := ∑ i, (vals v i:ℝ)*w i
  map_zero' := by simp [Fin.sum_univ_succ,vals]
  map_add' x y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp [vals,add_mul]

export Cubic81.Band (expI expI_small expI_angle)
lemma tone_angle {k : Tone} (hu : Unitary k) (v : Triple) :
    expI (phaseForm (angular k) v) = k v := by
  have he (i : Axis) : expI (angular k i) = k (axisVec i) := expI_angle (hu _)
  have hv := congrArg k (vals_expand v)
  change expI (∑ i, (vals v i:ℝ)*angular k i) = _
  conv_rhs => rw [←hv]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← zsmul_eq_mul,
    AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow,he]

lemma small_form {L : ℕ} (hL : 0 < L) {w : Space}
    (hw : ∀ i, |w i| ≤ 1/(64*L)) {v : Triple} (hv : ‖v‖ ≤ 2*(L:ℝ)) :
    |phaseForm w v| < 1 := by
  change |∑ i, (vals v i:ℝ)*w i| < 1
  have he (i : Axis) : |(vals v i:ℝ)*w i| ≤ (2*(L:ℝ))*(1/(64*L)) := by
    rw [abs_mul]
    exact mul_le_mul (vals_le hv i) (hw i) (abs_nonneg _) (by positivity)
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => he i)).trans_lt
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  norm_num

def widen : ℕ := ⌈Mid.product_ceiling.choose⌉₊ + 1
lemma widen_pos : 0 < widen := Nat.succ_pos _

lemma basis_prod_height {L : ℕ} {y : Triple} (hy : ‖y‖ ≤ 2*(L:ℝ)) (i : Axis) :
    ‖prod y (axisVec i)‖ ≤ 2*((widen*L:ℕ):ℝ) := by
  have h := Mid.product_ceiling.choose_spec
  have he : Mid.product_ceiling.choose ≤ (widen:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  apply (h.2 y (axisVec i)).trans
  refine (mul_le_mul (mul_le_mul he hy (norm_nonneg _) (by positivity))
    (axes_short i) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul];ring


def mulBy (y : Triple) : Triple →+ Triple where
  toFun v := prod y v
  map_zero' := by simpa using prod_sub y 0 0
  map_add' x z := by
    have h := prod_sub y (x+z) z
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm


lemma form_unique {y : Triple} (hy : y ≠ 0) {f : Triple →+ ℝ}
    (h : ∀ i, f (prod y (axisVec i)) = 0) (v : Triple) : f v = 0 := by
  have hz (x : Triple) : f (prod y x) = 0 := by
    have he (i : Axis) : (f.comp (mulBy y)) (axisVec i) = 0 := h i
    have hs := congrArg (f.comp (mulBy y)) (vals_expand x)
    simp only [map_sum,map_zsmul,he,smul_zero,sum_const_zero] at hs
    exact hs.symm
  let I := Ideal.span {ofTriple y}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (of_ne hy)
  have hn := Ideal.absNorm_eq_zero_iff.not.mpr hI
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp
    (Ideal.mul_mem_right (ofTriple v) I (Ideal.absNorm_mem I))
  obtain ⟨u,rfl⟩ := ofTriple_onto w
  have hm : prod y u = I.absNorm • v := by
    apply ofTriple_inj
    rw [ofTriple_mul,map_nsmul,nsmul_eq_mul]
    exact hw.symm
  have ht := hz u
  rw [hm,map_nsmul,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hn)

lemma angle_rigid {L : ℕ} (hL : 0 < L) {y : Triple} (hy : y ≠ 0)
    (hb : ‖y‖ ≤ 2*(L:ℝ)) {k l : Tone} (hk : Unitary k) (hl : Unitary l)
    (he : ∀ i, k (prod y (axisVec i)) = l (prod y (axisVec i)))
    (hs : ∀ i, |angular k i - angular l i| ≤ 1 / (64*((widen*L:ℕ):ℝ))) : k = l := by
  let f := phaseForm (angular k) - phaseForm (angular l)
  have hf (v : Triple) : f v = phaseForm (angular k - angular l) v := by
    change (∑ i, (vals v i:ℝ)*angular k i) - (∑ i, (vals v i:ℝ)*angular l i) =
      ∑ i, (vals v i:ℝ)*(angular k i - angular l i)
    simp only [mul_sub,sum_sub_distrib]
  have hz (i : Axis) : f (prod y (axisVec i)) = 0 := by
    apply expI_small
    · rw [hf]
      exact small_form (Nat.mul_pos widen_pos hL) hs (basis_prod_height hb i)
    · change expI (phaseForm (angular k) (prod y (axisVec i)) -
        phaseForm (angular l) (prod y (axisVec i))) = 1
      rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,tone_angle hk,
        tone_angle hl,he]
      exact mul_inv_cancel₀ (norm_ne_zero_iff.mp ((hl _).trans_ne one_ne_zero))
  refine AddChar.ext _ _ fun v => ?_
  have hu := sub_eq_zero.mp (show phaseForm (angular k) v - phaseForm (angular l) v = 0 from
    form_unique hy hz v)
  rw [← tone_angle hk,hu,tone_angle hl]


end NineCM.Band
end

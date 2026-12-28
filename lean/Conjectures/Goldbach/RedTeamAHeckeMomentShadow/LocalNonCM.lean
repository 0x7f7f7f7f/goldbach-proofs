import Mathlib
import Conjectures.Goldbach.Ogp01AnglesFixed.Book028MeanFourth
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalSecondMoments
-- SPDX-License-Identifier: Apache-2.0

section
/-! The level one discriminant as an eigenform in the angular prime theorem. -/

namespace HeckeResearch.DeltaAngles
open Complex Filter Ogp01AnglesFixedProof HeckeShadow MordellHecke
open scoped Classical Topology ComplexConjugate
noncomputable section

theorem character (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 :=
  MulChar.one_apply (by rw [Subsingleton.elim x 1]; exact isUnit_one)

theorem expansion {z : ℂ} (hz : 0 < z.im) : HasSum (OGP.term a z) (D z) := by
  refine (atD z hz).congr_fun fun n => ?_
  rw [OGP.term,Function.Periodic.qParam,ofReal_one,div_one,← exp_nat_mul]
  congr 2
  ring

theorem series {z : ℂ} (hz : 0 < z.im) : OGP.series a z = D z := (expansion hz).tsum_eq

theorem form : OGP.Form 1 12 1 a := by
  refine ⟨one_pos,by decide,RamanujanPetersson.tau_zero,
    ModularForm.discriminant_qExpansion_coeff_one,
    fun _ hz => (expansion hz).summable,?_,?_,?_⟩
  · obtain ⟨C,hC⟩ := CuspFormClass.exists_bound CuspForm.discriminant
    refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz => ?_⟩
    rw [series hz,D,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    have h := (le_div_iff₀ (by positivity : 0 < z.im ^ (((12:ℤ):ℝ)/2))).mp
      (hC ⟨z,hz⟩)
    exact le_trans (by simpa only [Int.cast_ofNat,Nat.cast_ofNat,CuspForm.coe_discriminant] using h) (le_max_right _ _)
  · intro u v w d h _ z hz
    rw [series (MaassReduction.Oldspace.moebius_pos h hz), series hz, character, one_mul,
      deltaLaw u v w d h z hz]
  · intro m n hm hn
    simp only [character,one_mul]
    exact RamanujanPetersson.tau_mul_tau m n hm hn

theorem no_cm : ¬HolShift.HasCM a := by
  rintro ⟨q,hq,ψ,hn,_,M,hm⟩
  let : NeZero q := ⟨by omega⟩
  have he (p : ℕ) (hp : p.Prime) (h : M < p) :
      Rankin.realTw ψ 1 p = wt p * val p ^ 2 := by
    rw [Rankin.realTw,one_mul]
    by_cases hz : a p = 0
    · have hx : (HeckeNormalization.frozenTau p:ℂ) = 0 :=
        (GoldbachMomentShadow.frozenTauFourier p).trans hz
      have hx' : HeckeNormalization.frozenTau p = 0 := by exact_mod_cast hx
      simp [val,hx']
    · rw [mul_left_cancel₀ hz ((hm p h.le hp).trans (mul_one _).symm),one_re,one_mul]
  have hh := tendsto_nhds_unique (Rankin.finite_transfer M he (Rankin.nonprincipal ψ hn 1))
    Square.second_moment
  norm_num at hh

def theta (p : ℕ) : ℝ := Real.arccos (val p)

theorem cos_eq {p : ℕ} (hp : p.Prime) : Real.cos (theta p) = val p :=
  Real.cos_arccos (abs_le.mp (Square.val_all hp)).1 (abs_le.mp (Square.val_all hp)).2

theorem angles : GLPrime.Angles (N := 1) 12 1 a (fun _ => 1) theta := by
  intro p hp _
  refine ⟨by rw [character, one_pow],Real.arccos_nonneg _,Real.arccos_le_pi _,?_⟩
  have hv : a p = (HeckeNormalization.frozenTau p:ℂ) :=
    (GoldbachMomentShadow.frozenTauFourier p).symm
  have e : 2 * val p = (HeckeNormalization.frozenTau p:ℝ) / (p:ℝ)^(11/2:ℝ) := by
    unfold val
    ring
  rw [mul_one,cos_eq hp,OGP.normalized,hv,← ofReal_ofNat,← ofReal_mul,e,ofReal_div,
    ofReal_intCast]
  norm_num

end
end HeckeResearch.DeltaAngles
end


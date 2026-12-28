import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Twisted04
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesRangeSums
-- SPDX-License-Identifier: Apache-2.0

/- Source module HeckeResearch.OABase. -/
namespace SignedDelta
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

theorem broad : GLPrime.Law.Trunc.Broad 1 theta :=
  GLPrime.Swell.broad 1 12 1 a form no_cm _ _ angles

end
end HeckeResearch.DeltaAngles
end SignedDelta

/- Source module HeckeResearch.OBPrime. -/
namespace SignedDelta
/-! The small-modulus real moments of the level one discriminant. -/

namespace HeckeResearch.DeltaAngles
open Complex Finset Filter Ogp01AnglesFixedProof HeckeShadow MordellHecke
open scoped Classical Topology ComplexConjugate
noncomputable section

open GLPrime GLPrime.Line GLPrime.Law.Trunc

def moment (j p : ℕ) := (if p.Prime then Real.log p else 0) *
  Satake.P (2 * HeckeShadow.val p) j

theorem coeff_eq {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (moment j p:ℂ) = GLPrime.Circle.coeff theta j p := by
  rw [moment,ite_eq_left hp,ofReal_mul,← cos_eq hp,Satake.P_cos,GLPrime.Circle.coeff]

theorem sum_eq (j n q b : ℕ) :
    ((∑ p ∈ range (n+1) with p % q = b, moment j p:ℝ):ℂ) =
      ∑ p ∈ good 1 n with p % q = b, GLPrime.Circle.coeff theta j p := by
  have e : good 1 n = (range (n+1)).filter Nat.Prime := by
    ext i
    rw [mem_good (Nat.cast_nonneg _),Nat.cast_le,mem_filter,mem_range,Nat.lt_succ_iff]
    exact ⟨fun ⟨h,_,a⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨h,h.not_dvd_one,a⟩⟩
  have e' : ((range (n+1)).filter Nat.Prime).filter (fun p => p % q = b) =
      ((range (n+1)).filter (fun p => p % q = b)).filter Nat.Prime := by
    rw [filter_filter,filter_filter]; simp only [and_comm]
  rw [ofReal_sum,e,e']
  refine Eq.trans ?_ (sum_congr rfl fun p hp => coeff_eq (mem_filter.mp hp).2 j)
  symm
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime
  · rw [ite_eq_left h]
  simp [moment,h]

def size (n : ℕ) := (Real.log (Real.log n))^5

theorem range_settings :
    ∀ᶠ n : ℕ in atTop, 8 ≤ (OGP.Gain.Pairs.center n)^2 ∧
      1 ≤ size n ∧ size n ≤ limitQ n := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually q_high, (Real.tendsto_log_atTop.comp h).eventually_ge_atTop 1,
    (OGP.Gain.Pairs.center_top.comp h).eventually_ge_atTop 8] with n hq hl hh
  change 1 ≤ Real.log n at hl
  change 8 ≤ Real.log (Real.log n) at hh
  have hu : 1 ≤ Real.log (Real.log n) := by linarith
  have he : Real.log (Real.log n) ≤ Real.log n :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨?_,one_le_pow₀ hu,?_⟩
  · change 8 ≤ Real.log (Real.log n)^2
    nlinarith
  · exact (pow_le_pow_left₀ (by linarith) he 5).trans
      ((pow_le_pow_right₀ hl (by decide : 5 ≤ 32)).trans hq)

theorem moment_small {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ size n → ∀ b < d,
      |∑ p ∈ range (n+1) with p % d = b, moment j p| ≤ (n:ℝ) / size n ^ 2 := by
  filter_upwards [range_settings,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually broad]
    with n h hn d hd hs b hb
  obtain ⟨h8,h1,hQ⟩ := h
  have hm : (j:ℝ) ≤ OGP.Gain.Pairs.center n^2 :=
    le_trans (by exact_mod_cast hj') h8
  have h' := hn j hj hm d hd (hs.trans hQ) b hb n (by rw [Nat.floor_natCast])
  rw [← sum_eq,Complex.norm_real,Real.norm_eq_abs] at h'
  have h0 : 0 < size n := zero_lt_one.trans_le h1
  exact h'.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    ((pow_le_pow_left₀ h0.le hQ 2).trans (pow_le_pow_right₀ (h1.trans hQ) (by decide))))

end
end HeckeResearch.DeltaAngles
end SignedDelta

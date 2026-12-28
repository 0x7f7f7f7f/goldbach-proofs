import Conjectures.Goldbach.Ogp01AnglesTypical.Book059Paired
import Conjectures.Goldbach.Ogp01AnglesTypical.Book061Projection
import Conjectures.Goldbach.Ogp01AnglesTypical.Book063Priced
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Coupled.Marked
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
def second (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ v) (n : ℕ) :=
  Crossing.across ρ o n * marked θ χ n
lemma second_eq (hs : Sync ρ o i δ θ β ψ) (χ : DirichletCharacter ℂ v) :
    second ρ o θ χ =
      Adjoint.mark (combine (combine (χ,β.2),ψ.2)) (Adjoint.A data.k data.c) := by
  funext n
  rw [second,hs.split.marked_eq]
  by_cases hn : n.Coprime base
  · have he := hs.applies.eqn n hn
    simp only [combine_nat] at he
    simp only [Adjoint.mark,combine_nat]
    linear_combination -χ n * Adjoint.A data.k data.c n * he
  have ht : ¬ IsUnit (n : ZMod ((v*H)*q)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact fun hu => hn ((Paired.prime_to _).mp (hu.of_dvd_right (hs.split.alloc.extend v)))
  simp only [Adjoint.mark,MulChar.map_nonunit _ ht,zero_mul,mul_zero]
theorem second_right (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (χ : DirichletCharacter ℂ v) :
    Right (second ρ o θ χ) := by
  have h := marked_right θ χ
  refine ⟨by rw [second,h.zero,mul_zero],?_⟩
  refine h.sum.norm.of_norm_bounded fun n => ?_
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
  split
  · exact le_rfl
  rw [second,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (Crossing.across_bound _ _ _)) (by positivity)
def full (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (θ : DirichletCharacter ℂ M)
    (a b t : ℝ) (χ : DirichletCharacter ℂ v) :=
  two (marked θ χ) (second ρ o θ χ) (3*t+a) (3*t+b)
    (flipGap (Crossing.mode ρ o) W (Real.log v-t))
def mainTerm (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (θ : DirichletCharacter ℂ M)
    (e m n : ℕ) (a b t : ℝ) (v : ℕ) := clean v * (normal e v *
      ∑ χ ∈ primitive v, along ρ o v *
        (pick (polarity o) m n χ * full ρ o W θ a b t χ))
def charges (β : Duo H) (ψ : Duo q) :=
  pairCost (twistCost β.1 ψ.1) (twistCost β.2 ψ.2)
lemma cost_shifted (χ : DirichletCharacter ℂ v) (β : Duo H) (ψ : Duo q)
    (neg : Bool) (m n : ℕ) (p : PP q) :
    pick neg m n χ * pairCost (twistCost (combine (χ,β.1)) ψ.1)
      (twistCost (combine (χ,β.2)) ψ.2) p =
      charges β ψ p * pick neg (m*p.1.val) (n*p.2.val) χ := by
  simp only [charges,pairCost,twistCost,combine_nat,pick,color,Nat.cast_mul,map_mul]
  ring
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Fill
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
def stitched (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (β : Duo H)
    (ψ : Duo q) (e m n : ℕ) (a b t : ℝ) (p : PP q) (v : ℕ) :=
  charges β ψ p * localSum ρ o W β ψ e (m*p.1.val) (n*p.2.val)
    (a-Real.log p.1.val) (b-Real.log p.2.val) t v
lemma restore_char [NeZero v] (hs : Sync ρ o i δ θ β ψ) (hw : Good 10 W)
    (m n : ℕ) (a b t : ℝ) (χ : DirichletCharacter ℂ v) :
    HasSum (fun p : PP q => charges β ψ p *
      (pick (polarity o) (m*p.1.val) (n*p.2.val) χ *
        direct (Crossing.mode ρ o) W β ψ (a-Real.log p.1.val) (b-Real.log p.2.val) t χ))
      (pick (polarity o) m n χ * full ρ o W θ a b t χ) := by
  have hr₁ : Restore (marked θ χ) (initial β.1 ψ.1 χ) (twistCost (combine (χ,β.1)) ψ.1) := by
    rw [hs.split.marked_eq,initial,← input_twist]
    exact Residual.direct _ _ data.form
  have hr₂ : Restore (second ρ o θ χ) (initial β.2 ψ.2 χ) (twistCost (combine (χ,β.2)) ψ.2) := by
    rw [second_eq hs,initial,← input_twist]
    exact Residual.direct _ _ data.form
  have h := restore (Λ:=Λ) (marked_right θ χ) (second_right ρ o θ χ)
    (variable_right _ (low_right ψ.1)) (variable_right _ (low_right ψ.2))
    (cost_right ψ.1 _) (cost_right ψ.2 _) hr₁ hr₂ hw (Crossing.mode ρ o) (3*t+a) (3*t+b) (Real.log v-t)
  refine (h.mul_left (pick (polarity o) m n χ)).congr_fun ?_
  intro p
  simp only [corrected,direct,initial,add_sub_assoc,← mul_assoc,cost_shifted]
theorem restore_row (hs : Sync ρ o i δ θ β ψ) (hw : Good 10 W)
    (e m n : ℕ) (a b t : ℝ) (v : ℕ) :
    HasSum (fun p => stitched ρ o W β ψ e m n a b t p v)
      (mainTerm ρ o W θ e m n a b t v) := by
  by_cases hv : v = 0
  · simp [hv,stitched,localSum,weighted,Ramified.normal,mainTerm]
  have : NeZero v := ⟨hv⟩
  have h := hasSum_sum (s:=primitive v) fun χ _ =>
    (restore_char hs hw m n a b t χ).mul_left (along ρ o v)
  refine ((h.mul_left (normal e v)).mul_left (clean v)).congr_fun ?_
  intro p
  rw [stitched,localSum,weighted]
  simp only [Finset.mul_sum]
  refine sum_congr rfl (fun _ _ => ?_)
  ring
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Stitch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
lemma price_bound (β : Duo H) (ψ : Duo q) (p : PP q) :
    ‖charges β ψ p‖ ≤ Real.exp (-spanLog p / 2) := by
  rw [charges,pairCost,norm_mul,norm_conj]
  refine (mul_le_mul (cost_right ψ.1 β.1 p.1) (cost_right ψ.2 β.2 p.2) (norm_nonneg _)
    (fade_nn _ _)).trans_eq ?_
  rw [Weyl.fade,Weyl.fade,← Real.exp_add,spanLog]
  ring_nf
theorem stitched_summary (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (ψ : Duo q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
    ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ, ∀ (p : PP q) (v : ℕ),
      ‖stitched ρ o W β ψ e m n a b t p v‖ ≤
        C * Real.exp (8*t+a+b) * (costAt (3/2) p * Weyl.fade 2 v) := by
  obtain ⟨C,hC,h⟩ := direct_bound (Λ:=Λ) hw ρ o ψ
  refine ⟨C,hC,fun H hH β e m n he a b t p v => ?_⟩
  rw [stitched,norm_mul]
  refine (mul_le_mul (price_bound ..) (h H β e _ _ he _ _ t v) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [cost_log,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm _ C,
    mul_assoc C,← Real.exp_add,mul_assoc C (Real.exp _) (Real.exp _),← Real.exp_add]
  unfold spanLog
  ring_nf
lemma stitched_sum (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (ψ : Duo q)
    (β : Duo H) (he : 0 < e) (m n : ℕ) (a b t : ℝ) :
    Summable (Function.uncurry (stitched ρ o W β ψ e m n a b t)) := by
  obtain ⟨C,_,h⟩ := stitched_summary (Λ:=Λ) hw ρ o ψ
  have hp := (Sampling.costAt_sum q (by norm_num : (0:ℝ)<3/2)).mul_of_nonneg
    (fade_sum (by norm_num : (1:ℝ)<2)) (Sampling.costAt_nn _) (fade_nn _)
  exact Summable.of_norm_bounded (hp.mul_left (C * Real.exp (8*t+a+b)))
    (fun p => h H β e m n he a b t p.1 p.2)
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Tally
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
def piece (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (β : Duo H)
    (ψ : Duo q) (e m n : ℕ) (a b t : ℝ) (p : PP q) :=
  charges β ψ p * subtotal ρ o W β ψ e (m*p.1.val) (n*p.2.val)
    (a-Real.log p.1.val) (b-Real.log p.2.val) t
def tally (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (θ : DirichletCharacter ℂ M) (e m n : ℕ)
    (a b t : ℝ) := ∑' v, mainTerm ρ o W θ e m n a b t v
theorem tally_sum (hs : Sync ρ o i δ θ β ψ) (hw : Good 10 W) (he : 0 < e)
    (m n : ℕ) (a b t : ℝ) :
    Summable (mainTerm ρ o W θ e m n a b t) ∧
    HasSum (piece ρ o W β ψ e m n a b t) (tally ρ o W θ e m n a b t) := by
  have hf := stitched_sum (Λ:=Λ) hw ρ o ψ β he m n a b t
  have hh := ((Equiv.prodComm ℕ (PP q)).hasSum_iff.mpr hf.hasSum).prod_fiberwise
    (restore_row hs hw e m n a b t)
  refine ⟨hh.summable,?_⟩
  rw [tally,hh.tsum_eq]
  apply hf.hasSum.prod_fiberwise
  intro p
  rw [piece,subtotal,← tsum_mul_left]
  exact (hf.prod_factor p).hasSum
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
theorem price_tally (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W) (o : Side) (ψ : Duo q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
      ∀ (i : PartLevel) (δ : Divisor) (θ : DirichletCharacter ℂ (Paired.modulus i δ)),
      Sync ρ o i δ θ β ψ → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖tally ρ o W θ e m n a b t‖ ≤
        C * Real.exp (boundExp H e m n a b t) := by
  have hp : Parameters (1/1000000) (101/2997) (5001/10000) := by constructor <;> norm_num
  obtain ⟨A,hA,ha⟩ := uniform hρ hf hw o ψ hp
  obtain ⟨B,hB,hb⟩ := direct_total (Λ:=Λ) hw.lower ρ o ψ
  have hs := (Sampling.costAt_sum q (by norm_num : (0:ℝ)<1/1000)).hasSum
  have hn : 0 ≤ ∑' p : PP q, costAt (1/1000) p := tsum_nonneg (Sampling.costAt_nn _)
  refine ⟨(A+B)*(∑' p : PP q, costAt (1/1000) p),by positivity,?_⟩
  intro H hH β i δ θ h e m n he hm hn a b t
  rw [← (tally_sum h hw.lower he m n a b t).2.tsum_eq,mul_right_comm (A+B)]
  apply tsum_of_norm_bounded (hs.mul_left _)
  intro p
  have hx := join_estimates (x:=dualExp H e (m*p.1.val) (n*p.2.val)
      (a-Real.log p.1.val) (b-Real.log p.2.val) t) hA hB
    (ha H β h.applies e _ _ he (mul_pos hm (Nat.pos_of_ne_zero (smooth_ne p.1)))
      (mul_pos hn (Nat.pos_of_ne_zero (smooth_ne p.2))) (a-Real.log p.1.val)
        (b-Real.log p.2.val) t)
    (hb H β e _ _ he _ _ t)
  rw [piece,norm_mul]
  refine (mul_le_mul (price_bound ..) hx (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (A+B)]
  exact mul_le_mul_of_nonneg_left (combine_exponents hm hn p H e a b t) (add_nonneg hA hB)
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
abbrev Small := Σ d : Divisor, Duo d.val
lemma for_small (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W) (o : Side) (s : Small) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
      ∀ (i : PartLevel) (δ : Divisor) (θ : DirichletCharacter ℂ (Paired.modulus i δ)),
      Sync ρ o i δ θ β s.2 → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖tally ρ o W θ e m n a b t‖ ≤
        C * Real.exp (boundExp H e m n a b t) := by
  have : NeZero s.1.val := ⟨(Nat.pos_of_mem_divisors s.1.property).ne'⟩
  exact price_tally hρ hf hw o s.2
theorem estimate (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W) (o : Side) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : PartLevel) (δ : Divisor)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)),
    ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖tally ρ o W θ e m n a b t‖ ≤
        C * Real.exp (boundExp (i.val*level) e m n a b t) := by
  choose C hC hc using for_small hρ hf hw o
  refine ⟨∑ s : Small, C s,sum_nonneg (fun s _ => hC s),?_⟩
  intro i δ θ e m n he hm hn a b t
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := Priced.synchronized hf ρ o θ
  have : NeZero H := ⟨hH.ne'⟩
  let s : Small := ⟨⟨q,Nat.mem_divisors.mpr ⟨hs.split.alloc.small,NeZero.ne _⟩⟩,ψ⟩
  have hd := hs.split.divides.trans (Nat.mul_dvd_mul (dvd_refl i.val)
    (Nat.dvd_of_mem_divisors δ.property))
  have hp : 0 < i.val*level := mul_pos (Nat.pos_of_ne_zero (smooth_ne i)) (NeZero.pos _)
  exact (hc s H β i δ θ hs e m n he hm hn a b t).trans
    (mul_le_mul (single_le_sum (f:=C) (fun s _ => hC s) (mem_univ s))
      (Real.exp_le_exp.mpr (Ramified.bound_mono hH (Nat.le_of_dvd hp hd) e m n a b t))
      (Real.exp_pos _).le (sum_nonneg (fun s _ => hC s)))
theorem summable (hf : f ∣ base) (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (he : 0 < e) (m n : ℕ) (a b t : ℝ) :
    Summable (mainTerm ρ o W θ e m n a b t) := by
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := Priced.synchronized hf ρ o θ
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  exact (tally_sum hs hw he m n a b t).1
end GLPrime.Eisen.Higher.Coupled
end
end

-- Parallel.Right
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Parallel
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor level sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
open Projection (mask mask_norm vector wave wave_sum signed_sum scalar choices stretch Choice
  value component lifted leftIndex rotate_pair belongs project_unit gauss_pair sign_lift parseval)
open Crossing (Side polarity)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v} {ρ : DirichletCharacter ℂ f} {o : Side} {F : Face}
def right (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M) :=
  General.combine (θ,if o.isSome then 1 else ρ)
lemma right_eq (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (hn : n.Coprime base) :
    right ρ o θ n = θ n * Crossing.across ρ o n := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hn.of_dvd_right hf)
  cases o <;> simp [right,General.combine_nat,Crossing.across,MulChar.one_apply hu]
lemma right_marked (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ v) :
    marked (right ρ o θ) χ = Coupled.second ρ o θ χ := by
  funext n
  by_cases hn : n.Coprime base
  · simp only [Coupled.second,marked,ite_eq_left hn,right_eq hf ρ o θ hn]
    ring
  simp [Coupled.second,marked,hn]
lemma mask_eq (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (n : ℕ) :
    mask (right ρ o θ) n = mask θ n * Crossing.across ρ o n := by
  by_cases hn : n.Coprime base
  · rw [mask,mask,ite_eq_left hn,ite_eq_left hn,right_eq hf ρ o θ hn]
  simp [mask,hn]
def wider (i : PartLevel) (δ : Divisor) : PartLevel :=
  ⟨Paired.modulus i δ,Nat.mul_mem_factoredNumbers i.property
    (Nat.mem_factoredNumbers_of_dvd
      (Nat.mem_factoredNumbers_of_primeFactors_subset (NeZero.ne _) (Finset.Subset.refl _))
      (Nat.dvd_of_mem_divisors δ.property))⟩
def addPart (hf : f ∣ base) : Divisor :=
  ⟨f,Nat.mem_divisors.mpr ⟨hf.trans (dvd_pow_self _ two_ne_zero), NeZero.ne _⟩⟩
lemma lifted_right [NeZero v] [NeZero e] (hf : f ∣ base)
    (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (hd : d ≠ 0) (hK : K=d*(v*e)) (hp : γ.IsPrimitive) (x t : ℝ) :
    project (lift e γ) d 1 (vector (right ρ o θ) K x t) =
      Rankin.gauss γ⁻¹ * ∑ w ∈ choices d e, component (right ρ o θ) γ d e x t w :=
  lifted (i:=wider i δ) (δ:=addPart hf) (right ρ o θ) hd hK hp x t
lemma value_eq (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (d e : ℕ) (w : Choice) :
    value (right ρ o θ) d e w =
      value θ d e w * Crossing.across ρ o (stretch d e w) := by
  simp only [Projection.value,Projection.scalar,mask_eq hf,stretch]
  ring
end GLPrime.Eisen.Higher.Parallel
end
end

-- Parallel.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Parallel
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor level sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
open Projection (mask mask_norm vector wave wave_sum signed_sum scalar choices stretch Choice
  value component lifted leftIndex rotate_pair belongs project_unit gauss_pair sign_lift parseval)
open Crossing (Side polarity)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v} {ρ : DirichletCharacter ℂ f} {o : Side} {F : Face}
def term (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M) (d q : ℕ)
    (x : ℝ) (F : Face) (p : Indices) :=
  (color θ p * Crossing.across ρ o p.2) * (score F x d p * ram (polarity o) q p.1 p.2)
def orbit (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M) (d q : ℕ)
    (x : ℝ) (F : Face) := ∑' p, term ρ o θ d q x F p
lemma orbit_sum [NeZero M] (h : Weyl.Regular F) (hd : 0 < d) (hq : q ≠ 0)
    (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M) (x : ℝ) :
    HasSum (term ρ o θ d q x F) (orbit ρ o θ d q x F) := by
  have hs := (h.has_cell hd hq (polarity o) x).summable.norm
  refine (hs.of_norm_bounded (f:=term ρ o θ d q x F) fun p => ?_).hasSum
  rw [term,norm_mul,norm_mul,color,norm_mul,norm_conj]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact (mul_le_of_le_one_right (by positivity) (Crossing.across_bound ..)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (θ.norm_le_one _)).trans (θ.norm_le_one _))
lemma right_wave (hρ : Mark ρ) (hf : f ∣ base) (o : Side)
    (θ : DirichletCharacter ℂ M) (d : ℕ) (x t : ℝ) (n : ℕ) :
    wave (right ρ o θ) d x t n = Crossing.across ρ o n * wave θ d x t n := by
  by_cases hc : (d^2*n).Coprime base
  · rw [Projection.wave,Projection.wave,right_eq hf _ _ _ hc]
    have hd := (Nat.coprime_mul_iff_left.mp hc).1
    have hu : IsUnit (d:ZMod f) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hd.of_dvd_left (dvd_pow_self _ two_ne_zero)).of_dvd_right hf)
    cases o <;> simp [Crossing.across,hρ.square hu] <;> ring
  simp [Projection.wave,Voronoi.row,Voronoi.active,hc]
lemma wave_pair [NeZero M] (hρ : Mark ρ) (hf : f ∣ base) (o : Side)
    (θ : DirichletCharacter ℂ M) (hc : d.Coprime M) (x t y u : ℝ) (p : Indices) :
    conj (wave θ d x t p.1) * wave (right ρ o θ) d y u p.2 =
      (color θ p * Crossing.across ρ o p.2) * rows (fun _ => 1) (fun _ => 1) x t y u d p := by
  rw [right_wave hρ hf,mul_left_comm,Projection.wave_pair θ hc]
  ring
theorem probe_orbit [NeZero M] [NeZero q] [NeZero f] (hρ : Mark ρ) (hf : f ∣ base)
    (hd : 0 < d) (hc : d.Coprime M) (o : Side) (θ : DirichletCharacter ℂ M)
    (x : ℝ) (v z : Pair) :
    probe (orbit ρ o θ d q x) (fun _ => 1) v z =
      block (polarity o) d q (vector θ (d*q) (x+z.1) v.1)
        (vector (right ρ o θ) (d*q) (x+z.2) v.2) := by
  have h (a : ℕ) (ha : a ∈ units q) :=
    hermitian_sum (wave_sum θ hd (K:=d*q) rfl ha (x+z.1) v.1)
      (signed_sum (right ρ o θ) (polarity o) hd rfl ha (x+z.2) v.2)
  unfold probe orbit
  apply HasSum.tsum_eq
  refine (hasSum_sum h).congr_fun fun p => ?_
  rw [term,Weyl.score_beams,ram,← rep_sum (biPhase (polarity o) q p.1 p.2),mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,← wave_pair hρ hf o θ hc,biPhase,map_mul,mul_mul_mul_comm]
end GLPrime.Eisen.Higher.Parallel
end
end

-- Parallel.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Parallel
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor level sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
open Projection (mask mask_norm vector wave wave_sum signed_sum scalar choices stretch Choice
  value component lifted leftIndex rotate_pair belongs project_unit gauss_pair sign_lift parseval)
open Crossing (Side polarity)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v} {ρ : DirichletCharacter ℂ f} {o : Side} {F : Face}
open Projection (pairValue)
open Coupled (second second_right)
open Quartic (primitive)
lemma orbit_action [NeZero M] (hd : 0 < d) (hq : q ≠ 0) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (x : ℝ) : Action (orbit ρ o θ d q x) := by
  let c := term ρ o θ d q x (fun _ _ => 1)
  let L := fun n : ℕ => x-Real.log (d^2:ℕ)-Real.log n
  have he (F : Face) (p : Indices) :
      term ρ o θ d q x F p = c p * F (L p.1) (L p.2) := by
    simp only [term,c,score,L]
    ring
  have hh : orbit ρ o θ d q x = Sampling.atomic c (fun p => L p.1) (fun p => L p.2) := by
    funext F
    exact tsum_congr (he F)
  rw [hh]
  apply Sampling.atomic_action
  have hs := (orbit_sum (Λ:=Λ) Spectral.plane_regular hd hq ρ o θ x).summable.norm
  exact hs.congr fun p => by rw [he,Spectral.plane,norm_mul,Weyl.E_norm]
def product (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M) (γ : DirichletCharacter ℂ v)
    (d e : ℕ) (x : ℝ) (w w' : Choice) (F : Face) :=
  (pairValue θ d e w w' * Crossing.across ρ o (stretch d e w')) * Quadrature.pick (polarity o) (leftIndex w w') (leftIndex w' w) γ *
    two (marked θ γ) (second ρ o θ γ) (x-Real.log (stretch d e w))
      (x-Real.log (stretch d e w')) F
lemma product_action (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) (w w' : Choice) :
    Action (product ρ o θ γ d e x w w') :=
  ((marked_right θ γ).action (second_right ρ o θ γ) _ _).mul _
end GLPrime.Eisen.Higher.Parallel
end
end

-- Parallel.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Parallel
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor level sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
open Projection (mask mask_norm vector wave wave_sum signed_sum scalar choices stretch Choice
  value component lifted leftIndex rotate_pair belongs project_unit gauss_pair sign_lift parseval)
open Crossing (Side polarity)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v} {ρ : DirichletCharacter ℂ f} {o : Side} {F : Face}
open Projection (pairValue)
open Coupled (second second_right)
open Quartic (primitive)
lemma read_product (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) (w w' : Choice) (r z : Pair) :
    probe (product ρ o θ γ d e x w w') (fun _ => 1) r z =
      sign (polarity o) γ * (conj (component θ γ d e (x+z.1) r.1 w) *
        component (right ρ o θ) γ d e (x+z.2) r.2 w') := by
  have hr := marked_right θ γ
  have hs := second_right ρ o θ γ
  unfold product
  change _ * probe (two (marked θ γ) (second ρ o θ γ) (x-Real.log (stretch d e w))
    (x-Real.log (stretch d e w'))) (fun _ => 1) r z = _
  rw [Sampling.reads one_strip hr.zero hs.zero hr.sum hs.sum]
  simp only [Quadrature.pick,pairValue,← rotate_pair,Projection.component,right_marked hf,value_eq hf,map_mul,
    show ∀ a b c : ℝ, a-b+c=a+c-b by intros;ring]
  ring
def spectral (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M)
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) (F : Face) :=
  (v:ℂ) * ∑ w ∈ choices d e, ∑ w' ∈ choices d e, product ρ o θ γ d e x w w' F
theorem read_spectral [NeZero v] [NeZero e] (hf : f ∣ base) (hd : d ≠ 0) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (hp : γ.IsPrimitive) (x : ℝ) (r z : Pair) :
    probe (spectral ρ o θ γ d e x) (fun _ => 1) r z =
      sign (polarity o) (lift e γ) *
      (conj (project (lift e γ) d 1 (vector θ (d*(v*e)) (x+z.1) r.1)) *
        project (lift e γ) d 1 (vector (right ρ o θ) (d*(v*e)) (x+z.2) r.2)) := by
  rw [lifted θ hd rfl hp,lifted_right hf ρ o θ hd rfl hp,gauss_pair hp,sign_lift,map_sum,mul_left_comm,
    Finset.sum_mul]
  simp only [probe,spectral,Finset.mul_sum]
  refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
  exact congrArg ((v:ℂ)*·) (read_product hf ρ o θ γ d e x w w' r z)
end GLPrime.Eisen.Higher.Parallel
end
end

-- Parallel.Collect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Parallel
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor level sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
open Projection (mask mask_norm vector wave wave_sum signed_sum scalar choices stretch Choice
  value component lifted leftIndex rotate_pair belongs project_unit gauss_pair sign_lift parseval)
open Crossing (Side polarity)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v} {ρ : DirichletCharacter ℂ f} {o : Side} {F : Face}
open Projection (pairValue)
open Coupled (second second_right)
open Quartic (primitive)
def sector (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M)
    (d v e : ℕ) (x : ℝ) (F : Face) := ∑ γ ∈ primitive v, spectral ρ o θ γ d e x F
def separation (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M)
    (d q : ℕ) (x : ℝ) (F : Face) :=
  (q.totient:ℂ)⁻¹ * ∑ v ∈ q.divisors, sector ρ o θ d v (q/v) x F
def reading (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M) (d : ℕ) (x : ℝ)
    (r z : Pair) (χ : DirichletCharacter ℂ q) :=
  sign (polarity o) χ *
    (conj (project χ d 1 (vector θ (d*q) (x+z.1) r.1)) *
      project χ d 1 (vector (right ρ o θ) (d*q) (x+z.2) r.2))
lemma conductor_eq (hf : f ∣ base) [NeZero v] [NeZero q] (hd : d ≠ 0) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (hv : v ∣ q) (x : ℝ) (r z : Pair) :
    (∑ χ : DirichletCharacter ℂ q with χ.conductor = v, reading ρ o θ d x r z χ) =
      probe (sector ρ o θ d v (q/v) x) (fun _ => 1) r z := by
  obtain ⟨e,rfl⟩ := hv
  have : NeZero e := ⟨(Nat.pos_of_mul_pos_left (NeZero.pos (v*e))).ne'⟩
  rw [Quartic.sum_conductor (dvd_mul_right v e),Nat.mul_div_cancel_left _ (NeZero.pos v)]
  exact sum_congr rfl fun χ hχ => (read_spectral hf hd ρ o θ (mem_filter.mp hχ).2 x r z).symm
theorem compare [NeZero q] [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) (hd : 0 < d) (hc : d.Coprime (Paired.modulus i δ))
    (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (x : ℝ) (r z : Pair) :
    probe (orbit ρ o θ d q x) (fun _ => 1) r z =
      probe (separation ρ o θ d q x) (fun _ => 1) r z := by
  rw [probe_orbit hρ hf hd hc,parseval (polarity o) hd.ne']
  change (q.totient:ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ q, reading ρ o θ d x r z χ) = _
  rw [← sum_fiberwise_of_maps_to (g:=conductor) (t:=q.divisors)
    (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩)]
  unfold probe separation
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have : NeZero v := ⟨(Nat.pos_of_mem_divisors hv).ne'⟩
  exact conductor_eq hf hd.ne' ρ o θ (Nat.dvd_of_mem_divisors hv) x r z
end GLPrime.Eisen.Higher.Parallel
end
end

-- Parallel.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Parallel
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor level sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
open Projection (mask mask_norm vector wave wave_sum signed_sum scalar choices stretch Choice
  value component lifted leftIndex rotate_pair belongs project_unit gauss_pair sign_lift parseval)
open Crossing (Side polarity)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v} {ρ : DirichletCharacter ℂ f} {o : Side} {F : Face}
open Projection (pairValue)
open Coupled (second second_right)
open Quartic (primitive)
open GapAnalysis
variable {W : Test}
lemma spectral_action (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) :
    Action (spectral ρ o θ γ d e x) :=
  (Action.sum (s:=choices d e) fun w _ => Action.sum (s:=choices d e)
    fun w' _ => product_action ρ o θ γ d e x w w').mul _
lemma separation_action (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (d q : ℕ) (x : ℝ) :
    Action (separation ρ o θ d q x) :=
  (Action.sum (s:=q.divisors) fun v _ => Action.sum (s:=primitive v)
    fun γ _ => spectral_action ρ o θ γ d (q/v) x).mul _
theorem projection [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 10 W)
    (hd : 0 < d) (hq : q ≠ 0) (hc : d.Coprime base)
    (o : Side) (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (x r : ℝ) :
    orbit ρ o θ d q x (Oriented.flipGap (Crossing.mode ρ o) W r) =
      separation ρ o θ d q x (Oriented.flipGap (Crossing.mode ρ o) W r) := by
  have : NeZero q := ⟨hq⟩
  exact Coupled.identify (Λ:=Λ) (orbit_action hd hq ρ o θ x)
    (separation_action ρ o θ d q x)
    (compare hρ hf hd (Paired.modulus_cop i δ hc) o θ x) hw _ r
end GLPrime.Eisen.Higher.Parallel
end
end

-- OffDiagonal.Indices
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
structure Row where
  b : ℕ
  c : ℕ
  d : ℕ
  a : ℕ
  e : ℕ
deriving DecidableEq
def Row.Clean (r : Row) := r.b.Coprime base ∧ r.c.Coprime base ∧ r.d.Coprime base ∧
  r.a.Coprime base ∧ r.e.Coprime base
variable {P : Row}
lemma clean_pos {m : ℕ} (h : m.Coprime base) : 0 < m := by
  by_contra! h'
  have he : m=0 := by omega
  have hb := Nat.le_of_dvd base_pos base_wide
  simp [he] at h
  omega
lemma clean_iff (P : Row) (v : ℕ) :
    Paired.valid (P.c,P.b*(P.d*(P.a*(v*P.e)))) ↔ P.Clean ∧ v.Coprime base := by
  simp only [Paired.valid,Nat.coprime_mul_iff_left,Row.Clean]
  tauto
def shift (i : PartLevel) (P : Row) :=
  Real.log level - Real.log i.val -
    (Real.log P.b + 2*Real.log P.c + Real.log P.d + Real.log P.a + Real.log P.e)
def loc (z : ℝ) (i : PartLevel) (P : Row) (w : Choice) :=
  -z-3*(Real.log P.b+Real.log P.c)-Real.log (stretch P.d P.e w)-3*shift i P
lemma arg (h : P.Clean) (hv : v.Coprime base) (i : PartLevel) (t : ℝ) :
    Weyl.levelArg (t+Real.log level-Real.log i.val) P.b P.c P.d (P.a*(v*P.e)) =
      Real.log v - (t + shift i P) := by
  rcases h with ⟨_,_,_,ha,he⟩
  have ha' := clean_pos ha
  have hv' := clean_pos hv
  have he' := clean_pos he
  rw [Weyl.levelArg,shift,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring
lemma scale (P : Row) (i : PartLevel) (w : Choice) (z t : ℝ) :
    Weyl.lengthAt (3*t-z) P.b P.c - Real.log (stretch P.d P.e w) =
      3*(t+shift i P) + loc z i P w := by
  unfold Weyl.lengthAt loc
  ring
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Column
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
def basic (P : Row) : ℂ :=
  (P.b:ℂ)⁻¹ * (P.c:ℂ)⁻¹ * (P.d:ℂ)⁻¹
def fee (P : Row) : ℂ :=
  basic P * (P.a:ℂ)⁻¹ * (P.e:ℂ)⁻¹ * (P.e.totient:ℂ)⁻¹
def coefficient (θ : DirichletCharacter ℂ M) (P : Row) (w w' : Choice) :=
  fee P * pairValue θ P.d P.e w w'
def piece (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) (w w' : Choice) (v : ℕ) :=
  coefficient θ P w w' * mainTerm neg W θ P.e (leftIndex w w') (leftIndex w' w)
    (loc z i P w) (loc z i P w') (t+shift i P) v
def column (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) (v : ℕ) :=
  if P.Clean then
    ∑ w ∈ choices P.d P.e, ∑ w' ∈ choices P.d P.e, piece neg W z i θ t P w w' v
  else 0
lemma zero (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel) (θ : DirichletCharacter ℂ M)
    (t : ℝ) (P : Row) (v : ℕ) (h : ¬(P.Clean ∧ v.Coprime base)) :
    column neg W z i θ t P v = 0 := by
  by_cases hc : P.Clean
  · have hv : ¬v.Coprime base := fun he => h ⟨hc,he⟩
    simp [column,hc,piece,mainTerm,Ramified.clean,hv]
  simp [column,hc]
lemma balance (h : P.Clean) (hv : v.Coprime base) :
    fee P * Ramified.normal P.e v =
    basic P * (↑(P.a*(v*P.e)):ℂ)⁻¹ * (↑(v*P.e).totient:ℂ)⁻¹ * v := by
  have he := clean_pos h.2.2.2.2
  have hv' := clean_pos hv
  have ht : (P.e.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr he).ne'
  have h₀ : (v:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv'.ne'
  rw [fee,Ramified.normal,Nat.cast_mul,Nat.cast_mul,mul_inv,mul_inv,show P.e*v=v*P.e by ring]
  field_simp
def kernel (neg : Bool) (W : Test) (t : ℝ) (i : PartLevel) (P : Row) (v : ℕ) :=
  Weyl.complementary neg W
    (Weyl.levelArg (t+Real.log level-Real.log i.val) P.b P.c P.d (P.a*(v*P.e)))
def position (z t : ℝ) (P : Row) := Weyl.lengthAt (3*t-z) P.b P.c
lemma match_product (h : P.Clean) (hv : v.Coprime base)
    (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel) (θ : DirichletCharacter ℂ M) (t : ℝ)
    (w w' : Choice) (γ : DirichletCharacter ℂ v) :
    Projection.product neg θ γ P.d P.e (position z t P) w w' (kernel neg W t i P v) =
      pairValue θ P.d P.e w w' *
        (Quadrature.pick neg (leftIndex w w') (leftIndex w' w) γ *
          Ramified.full neg W θ (loc z i P w) (loc z i P w') (t+shift i P) γ) := by
  rw [Projection.product,position,scale,scale,kernel,arg h hv,mul_assoc,Ramified.full]
lemma sector_value (h : P.Clean) (hv : v.Coprime base)
    (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel) (θ : DirichletCharacter ℂ M) (t : ℝ) :
    basic P * (↑(P.a*(v*P.e)):ℂ)⁻¹ * (↑(v*P.e).totient:ℂ)⁻¹ *
      sector neg θ P.d v P.e (position z t P) (kernel neg W t i P v) =
    column neg W z i θ t P v := by
  simp only [sector,Projection.spectral,match_product h hv,column,ite_eq_left h]
  rw [← mul_sum,← mul_assoc,← balance h hv,sum_comm,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun w' _ => ?_
  rw [← mul_sum,piece,coefficient,mainTerm,Ramified.clean,ite_eq_left hv,one_mul]
  ring
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Slice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Weyl (Regular levelArg lengthAt entry)
open Paired (tagged valid)
def normalization (b c d j : ℕ) :=
  (b:ℂ)⁻¹ * (c:ℂ)⁻¹ * (d:ℂ)⁻¹ * (j:ℂ)⁻¹
def slice (neg : Bool) (W : Test) (θ : DirichletCharacter ℂ M)
    (x t : ℝ) (b c d j : ℕ) :=
  if valid (c,b*(d*j)) then
    normalization b c d j * ∑ a ∈ j.divisors,
      orbit neg θ d (j/a) (lengthAt x b c) (W (levelArg t b c d j))
  else 0
lemma row_pos (h : valid (c,b*(d*j))) :
    0 < d ∧ j ≠ 0 ∧ d.Coprime base ∧ j.Coprime base := by
  have hd := h.2.of_dvd_left ((dvd_mul_right d j).trans (dvd_mul_left (d*j) b))
  have hj := h.2.of_dvd_left ((dvd_mul_left j d).trans (dvd_mul_left (d*j) b))
  exact ⟨clean_pos hd,(clean_pos hj).ne',hd,hj⟩
theorem slice_sum [NeZero M] (hw : Weyl.Valid neg W) (θ : DirichletCharacter ℂ M)
    (x t : ℝ) (b c d j : ℕ) :
    HasSum (fun p : Indices => tagged neg W x t θ (b,c,d,j,p)) (slice neg W θ x t b c d j) := by
  by_cases hc : valid (c,b*(d*j))
  case neg =>
    simp only [tagged,Paired.weightedEntry,Weyl.key,hc,ite_false,mul_zero,slice,hasSum_zero]
  obtain ⟨hd,hj,_,_⟩ := row_pos hc
  have : NeZero j := ⟨hj⟩
  have h := hasSum_sum (s:=j.divisors) fun a ha =>
    Projection.orbit_sum (hw.admissible (levelArg t b c d j)) hd (quotient_ne ha)
      neg θ (lengthAt x b c)
  rw [slice,ite_eq_left hc]
  refine (h.mul_left (normalization b c d j)).congr_fun ?_
  rintro ⟨m,n⟩
  simp only [tagged,Paired.weightedEntry,Weyl.key,hc,ite_true,Paired.tail,
    Projection.term,← mul_sum,ram_sum,Weyl.divides,Weyl.entry,hj,ne_eq,not_false_eq_true,true_and]
  split
  · have h₀ : (j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    simp only [normalization,Weyl.amp,Weyl.score,Weyl.cellAt,Weyl.height]
    field_simp
  simp
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Decompose
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Weyl (Regular levelArg lengthAt entry complementary)
open Paired (tagged valid)
lemma factor_eq (ha : a ∈ j.divisors) (hv : v ∈ (j/a).divisors) :
    j = a*(v*(j/a/v)) := by
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv),Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
lemma unpack (h : valid (P.c,P.b*(P.d*j))) (hj : j=P.a*(v*P.e))
    (hq : q=v*P.e) (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :
    normalization P.b P.c P.d j * ((q.totient:ℂ)⁻¹ *
      sector neg θ P.d v P.e (lengthAt (3*t-z) P.b P.c)
        (complementary neg W
          (levelArg (t+Real.log level-Real.log i.val) P.b P.c P.d j))) =
      column neg W z i θ t P v := by
  subst j q
  obtain ⟨hc,hv⟩ := (clean_iff _ _).mp h
  rw [← mul_assoc]
  exact sector_value hc hv neg W z i θ t
theorem decompose (hw : Good 10 W) (neg : Bool) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (b c d j : ℕ) :
    slice neg (complementary neg W) θ (3*t-z) (t+Real.log level-Real.log i.val) b c d j =
      ∑ a ∈ j.divisors, ∑ v ∈ (j/a).divisors,
        column neg W z i θ t ⟨b,c,d,a,j/a/v⟩ v := by
  by_cases h : valid (c,b*(d*j))
  case neg =>
    rw [slice,ite_eq_right h]
    symm
    refine sum_eq_zero fun a ha => sum_eq_zero fun v hv => zero _ _ _ _ _ _ _ _ ?_
    rw [← clean_iff]
    exact fun hx => h (by rw [factor_eq ha hv];exact hx)
  obtain ⟨hd,hj,hc,_⟩ := row_pos h
  rw [slice,ite_eq_left h,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [Projection.projection hw hd (quotient_ne ha) hc,Projection.separation,mul_sum,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  exact unpack (P:=⟨b,c,d,a,j/a/v⟩) h (factor_eq ha hv)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)).symm neg W z i θ t
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Fibre
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Weyl (Regular levelArg lengthAt entry complementary)
open Paired (tagged valid)
abbrev Four := ℕ × ℕ × ℕ × ℕ
def fixed : Point → Four
  | (b,c,d,j,_) => (b,c,d,j)
def fibre (b c d j : ℕ) : Indices ≃ (fixed ⁻¹' {(b,c,d,j)}) where
  toFun p := ⟨(b,c,d,j,p),rfl⟩
  invFun p := p.val.2.2.2.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b',c',d',j',p⟩,hp⟩
    change (b',c',d',j')=(b,c,d,j) at hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
    rfl
def sliced (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) : Four → ℂ
  | (b,c,d,j) => slice neg (complementary neg W) θ
      (3*t-z) (t+Real.log level-Real.log i.val) b c d j
theorem original [NeZero M] (hw : Good 10 W) (neg : Bool) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :
    HasSum (sliced neg W z i θ t) (Paired.marked neg W z i θ t) := by
  have h := Paired.complementary_valid (hw.fast.valid neg)
  let g := tagged neg (complementary neg W) (3*t-z) (t+Real.log level-Real.log i.val) θ
  have hs : Summable g := Paired.tagged_sum h _ _ _
  refine (hs.hasSum.tsum_fiberwise fixed).congr_fun ?_
  rintro ⟨b,c,d,j⟩
  rw [sliced,← (slice_sum h θ _ _ b c d j).tsum_eq]
  exact (fibre b c d j).tsum_eq (fun x => g x.val)
def join (p : Row × ℕ) : Four :=
  (p.1.b,p.1.c,p.1.d,p.1.a*(p.2*p.1.e))
abbrev Two := Σ _ : ℕ, ℕ
def divPairs (j : ℕ) : Finset Two :=
  j.divisors.sigma fun a => (j/a).divisors
def toPair (b c d j : ℕ) (w : Two) : Row × ℕ :=
  (⟨b,c,d,w.1,j/w.1/w.2⟩,w.2)
lemma pair_inj (b c d j : ℕ) : Function.Injective (toPair b c d j) := by
  rintro ⟨a,v⟩ ⟨a',v'⟩ h
  simp only [toPair,Prod.mk.injEq,Row.mk.injEq] at h
  obtain ⟨⟨_,_,_,rfl,_⟩,rfl⟩ := h
  rfl
lemma join_pair (b c d j : ℕ) {w : Two} (hw : w ∈ divPairs j) :
    join (toPair b c d j w) = (b,c,d,j) := by
  rw [join,toPair]
  exact congrArg (fun x => (b,c,d,x)) (factor_eq (mem_sigma.mp hw).1 (mem_sigma.mp hw).2).symm
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Join
section
namespace GLPrime.BaseOffDiagonalJoin
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseOffDiagonalJoin
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Weyl (Regular levelArg lengthAt entry complementary)
open Paired (tagged valid)
def family (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :=
  Function.uncurry (column neg W z i θ t)
lemma supported (h : join (P,v) = (b,c,d,j)) (hc : P.Clean ∧ v.Coprime base) :
    (P,v) ∈ (divPairs j).image (toPair b c d j) := by
  obtain ⟨b₀,c₀,d₀,a,e⟩ := P
  simp only [join,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  have ha := clean_pos hc.1.2.2.2.1
  have he := clean_pos hc.1.2.2.2.2
  have hv := clean_pos hc.2
  refine mem_image.mpr ⟨⟨a,v⟩,mem_sigma.mpr ⟨?_,?_⟩,?_⟩
  · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by positivity⟩
  · simp only [Nat.mul_div_cancel_left _ ha]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by positivity⟩
  simp only [toPair,Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel_left _ hv]
theorem on_fibre (hw : Good 10 W) (neg : Bool) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (b c d j : ℕ) :
    (∑' p : join ⁻¹' {(b,c,d,j)}, family neg W z i θ t p.val) =
      sliced neg W z i θ t (b,c,d,j) := by
  rw [GLPrime.BaseOffDiagonalJoin.tsum_subtypeBase,tsum_eq_sum (s:=(divPairs j).image (toPair b c d j))]
  · rw [sum_image (pair_inj ..).injOn,sliced,decompose hw]
    simp only [divPairs, sum_sigma]
    refine sum_congr rfl fun a ha => sum_congr rfl fun v hv => ?_
    have h := join_pair b c d j (w:=⟨a,v⟩) (mem_sigma.mpr ⟨ha,hv⟩)
    rw [Set.indicator_of_mem (show toPair b c d j ⟨a,v⟩ ∈ join ⁻¹' {(b,c,d,j)} from h)]
    rfl
  rintro ⟨P,v⟩ hp
  rw [Set.indicator]
  split
  next h => exact zero _ _ _ _ _ _ _ _ (fun hc => hp (supported h hc))
  rfl
theorem sum_all (hw : Good 10 W)
    (hs : Summable (family neg W z i θ t)) :
    HasSum (family neg W z i θ t) (Paired.marked neg W z i θ t) := by
  have hh : HasSum (sliced neg W z i θ t) (∑' p, family neg W z i θ t p) :=
    (hs.hasSum.tsum_fiberwise join).congr_fun fun ⟨b,c,d,j⟩ =>
      (on_fibre hw neg z i θ t b c d j).symm
  rw [← hh.unique (original hw neg z i θ t)]
  exact hs.hasSum
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Logs
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
def L (a : ℕ) := Real.log a
def total (P : Row) := L P.b + L P.c + L P.d + L P.a + L P.e
lemma Lnn (a : ℕ) : 0 ≤ L a := by
  rcases Nat.eq_zero_or_pos a with h|h
  · simp [L,h]
  exact Real.log_nonneg (Nat.one_le_cast.mpr h)
lemma Lmul (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  rw [L,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  rfl
lemma Ldiv (ha : a ∈ b.divisors) : L (b/a) = L b-L a := by
  rw [eq_sub_iff_add_eq,add_comm,
    ← Lmul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_ne_zero (quotient_ne ha)),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
lemma Ldvd (ha : a ∈ b.divisors) : L a ≤ L b :=
  sub_nonneg.mp ((Ldiv ha) ▸ Lnn (b/a))
lemma small_digits (h : P.Clean) (hw : w ∈ choices P.d P.e) :
    L w.1 ≤ L P.e ∧ L w.2.1 ≤ L P.e ∧ L w.2.2 ≤ L P.d+L P.e := by
  obtain ⟨ha,hb,hc⟩ := Projection.belongs hw
  have hh := Ldvd ha
  have h₁ := Ldvd hb
  have h₂ := Ldvd hc
  rw [Ldiv ha] at h₁
  rw [Lmul (clean_pos h.2.2.1) (Nat.pos_of_mem_divisors ha)] at h₂
  exact ⟨hh,by linarith [Lnn w.1],by linarith⟩
lemma stretch_bound (h : P.Clean) (hw : w ∈ choices P.d P.e) :
    L (stretch P.d P.e w) ≤ 3*(L P.d+L P.e) := by
  obtain ⟨ha,hb,hc⟩ := Projection.belongs hw
  obtain ⟨ht,hm,hl⟩ := small_digits h hw
  have hd := clean_pos h.2.2.1
  have ht' := Nat.pos_of_mem_divisors ha
  have hl' := Nat.pos_of_mem_divisors hc
  have he := Nat.pos_of_ne_zero (quotient_ne hb)
  rw [stretch,dilation,pow_two,Lmul (by positivity) hl',Lmul (by positivity) he,
    Lmul (by positivity) (by positivity),Lmul hd ht',Ldiv hb,Ldiv ha]
  linarith [Lnn w.2.1]
lemma index_bound (h : P.Clean) (hw : w ∈ choices P.d P.e)
    (hw' : w' ∈ choices P.d P.e) :
    L (leftIndex w w') ≤ L P.d + 3*L P.e := by
  obtain ⟨ht,hm,hl⟩ := small_digits h hw
  have h' := (small_digits h hw').2.1
  obtain ⟨ha,_,hc⟩ := Projection.belongs hw
  rw [leftIndex,Lmul (Projection.front_pos hw) (Projection.back_pos hw'),Projection.front,
    Projection.back,Lmul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hc)]
  linarith
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Save
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
def allowance (z : ℝ) := 20*L level + 3*|z|
def loss (i : PartLevel) (P : Row) := (L i.val+total P)/40
lemma L_eq (a : ℕ) : L a = Real.log a := rfl
theorem direct_exponent (i : PartLevel) (P : Row) (w w' : Choice) (z t : ℝ) :
    8*(t+shift i P)+loc z i P w+loc z i P w' ≤ 8*t+allowance z - loss i P := by
  simp only [loc,shift,allowance,loss,total,← L_eq]
  linarith [Lnn level,Lnn i.val,Lnn P.b,Lnn P.c,Lnn P.d,Lnn P.a,Lnn P.e,
    Lnn (stretch P.d P.e w),Lnn (stretch P.d P.e w'),neg_le_abs z,abs_nonneg z]
lemma reflected_length (h : P.Clean) (hw : w ∈ choices P.d P.e)
    (hw' : w' ∈ choices P.d P.e) (i : PartLevel) (z : ℝ) :
    6*L (i.val*level)-loc z i P w-loc z i P w' ≤ 12*L level+2*|z| := by
  rw [Lmul (Nat.pos_of_ne_zero (Residual.smooth_ne i)) (NeZero.pos _)]
  simp only [loc,shift,← L_eq]
  linarith [stretch_bound h hw,stretch_bound h hw',Lnn P.c,Lnn P.a,le_abs_self z]
theorem reflected_exponent (h : P.Clean) (hw : w ∈ choices P.d P.e)
    (hw' : w' ∈ choices P.d P.e) (i : PartLevel) (z t : ℝ) :
    Ramified.dualExp (i.val*level) P.e (leftIndex w w') (leftIndex w' w)
      (loc z i P w) (loc z i P w') (t+shift i P) ≤
        101/2997*t+allowance z - loss i P := by
  simp only [Ramified.dualExp,shift,allowance,loss,total,← L_eq]
  linarith [index_bound h hw hw',index_bound h hw' hw,reflected_length h hw hw' i z,
    Lnn level,Lnn i.val,Lnn P.b,Lnn P.c,Lnn P.d,Lnn P.a,Lnn P.e,abs_nonneg z]
theorem exponent (h : P.Clean) (hw : w ∈ choices P.d P.e)
    (hw' : w' ∈ choices P.d P.e) (i : PartLevel) (z t : ℝ) :
    Ramified.boundExp (i.val*level) P.e (leftIndex w w') (leftIndex w' w)
      (loc z i P w) (loc z i P w') (t+shift i P) ≤
        Paired.rate*t+allowance z - loss i P := by
  unfold Ramified.boundExp Paired.rate
  linarith only [direct_exponent i P w w' z t,reflected_exponent h hw hw' i z t]
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Divisors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
def cost (B : ℝ) (P : Row) := B * Real.exp (1/10000 * total P)
def Modest (B : ℝ) := Controlled (1/10000) B
lemma B_nn (hB : Modest B) : 0 ≤ B := zero_le_one.trans hB.1
lemma cost_nn (hB : Modest B) (P : Row) : 0 ≤ cost B P :=
  mul_nonneg (B_nn hB) (Real.exp_pos _).le
lemma total_nn (P : Row) : 0 ≤ total P := by
  unfold total
  linarith [Lnn P.b,Lnn P.c,Lnn P.d,Lnn P.a,Lnn P.e]
lemma cost_tau (hB : Modest B) (hm : L m ≤ total P) : tauD m ≤ cost B P :=
  (hB.2 m).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by norm_num))) (B_nn hB))
lemma envelope (P : Row) : L P.d + L P.e ≤ total P := by
  unfold total
  linarith [Lnn P.b,Lnn P.c,Lnn P.a]
lemma em (P : Row) : L P.e ≤ total P := by
  linarith [envelope P,Lnn P.d]
lemma smallE (ha : a ∈ P.e.divisors) : L (P.e/a) ≤ total P := by
  rw [Ldiv ha]
  linarith [em P,Lnn a]
lemma smallD (h : P.Clean) (ha : a ∈ P.e.divisors) : L (P.d*a) ≤ total P := by
  rw [Lmul (clean_pos h.2.2.1) (Nat.pos_of_mem_divisors ha)]
  linarith [envelope P,Ldvd ha]
lemma num_choices (hB : Modest B) (h : P.Clean) :
    ((choices P.d P.e).card:ℝ) ≤ cost B P ^ 3 := by
  have h₀ := cost_nn hB P
  simp only [choices,card_sigma,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (cost B P^2) ?_).trans ?_
  · intro a ha
    refine (sum_le_card_nsmul _ _ (cost B P) (fun _ _ => cost_tau hB (smallD h ha))).trans ?_
    rw [nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right (cost_tau hB (smallE ha)) h₀
  rw [nsmul_eq_mul,pow_succ' (cost B P) 2]
  exact mul_le_mul_of_nonneg_right (cost_tau hB (em P)) (sq_nonneg _)
lemma A_bound (hB : Modest B) (h : P.Clean) (hw : w ∈ choices P.d P.e) :
    ‖A (P.d*w.1/w.2.2) (P.e/w.1/w.2.1)‖ ≤ cost B P^5 := by
  obtain ⟨ha,hb,hc⟩ := Projection.belongs hw
  have h₁ := cost_tau hB (show L (P.d*w.1/w.2.2) ≤ total P by
    rw [Ldiv hc];linarith [smallD h ha,Lnn w.2.2])
  have h₂ := cost_tau hB (show L (P.e/w.1/w.2.1) ≤ total P by
    rw [Ldiv hb];linarith [smallE ha,Lnn w.2.1])
  rw [show 5=3+2 by rfl,pow_add]
  exact (Weyl.A_bound ..).trans (mul_le_mul (pow_le_pow_left₀ (tauD_nn _) h₁ 3)
    (pow_le_pow_left₀ (tauD_nn _) h₂ 2) (sq_nonneg _) (pow_nonneg (cost_nn hB P) _))
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Coefficient
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
open Quartic.Select (mu mu_small)
lemma natNorm (hm : 0 < m) : ‖(m:ℂ)‖ = Real.exp (L m) := by
  rw [norm_natCast,L,Real.exp_log (by positivity)]
lemma rawNorm (m : ℕ) : ‖Smoothed.raw m‖ = Real.exp (-L m/2) := by
  rw [Smoothed.raw,norm_exp,div_ofNat_re,neg_re,ofReal_re]
  rfl
lemma root (h : P.Clean) (hw : w ∈ choices P.d P.e) :
    ‖(↑(P.d*w.1):ℂ)‖ * ‖(↑(P.e/w.1/w.2.1):ℂ)‖ * ‖Smoothed.raw (stretch P.d P.e w)‖ ≤
      Real.exp (L P.e/2) := by
  obtain ⟨ha,hb,hc⟩ := Projection.belongs hw
  have h₁ := mul_pos (clean_pos h.2.2.1) (Nat.pos_of_mem_divisors ha)
  have h₂ := Nat.pos_of_ne_zero (quotient_ne hb)
  have h₃ := Nat.pos_of_mem_divisors hc
  rw [natNorm h₁,natNorm h₂,rawNorm,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    stretch,dilation,pow_two,Lmul (by positivity) h₃,Lmul (by positivity) h₂,
    Lmul h₁ h₁,Ldiv hb,Ldiv ha]
  linarith [Lnn w.1,Lnn w.2.1,Lnn w.2.2]
lemma value_bound [NeZero M] (θ : DirichletCharacter ℂ M) (hB : Modest B)
    (h : P.Clean) (hw : w ∈ choices P.d P.e) :
    ‖value θ P.d P.e w‖ ≤ Real.exp (L P.e/2) * cost B P^5 := by
  rw [Projection.value,Projection.scalar]
  simp only [norm_mul]
  refine (mul_le_of_le_one_left (by positivity) (mu_small _)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (Projection.mask_norm ..)).trans ?_
  rw [mul_right_comm _ _ ‖Smoothed.raw _‖]
  refine mul_le_mul ?_ (A_bound hB h hw) (norm_nonneg _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (mu_small _)).trans
      (mul_le_of_le_one_right (by positivity) (mu_small _))) (norm_nonneg _)).trans ?_
  exact root h hw
lemma pair_bound [NeZero M] (θ : DirichletCharacter ℂ M) (hB : Modest B)
    (h : P.Clean) (hw : w ∈ choices P.d P.e) (hw' : w' ∈ choices P.d P.e) :
    ‖pairValue θ P.d P.e w w'‖ ≤ (P.e:ℝ) * cost B P^10 := by
  rw [Projection.pairValue,norm_mul,norm_conj]
  have h₀ := cost_nn hB P
  refine (mul_le_mul (value_bound θ hB h hw) (value_bound θ hB h hw')
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,add_halves,L,Real.exp_log
    (Nat.cast_pos.mpr (clean_pos h.2.2.2.2)),← pow_add]
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Price
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
lemma fee_exact (h : P.Clean) :
    ‖fee P‖ = Real.exp (-total P) * (P.e.totient:ℝ)⁻¹ := by
  rcases h with ⟨hb,hc,hd,ha,he⟩
  simp only [fee,basic,norm_mul,norm_inv,natNorm (clean_pos hb),natNorm (clean_pos hc),
    natNorm (clean_pos hd),natNorm (clean_pos ha),natNorm (clean_pos he),norm_natCast]
  simp only [total,Real.exp_neg,Real.exp_add,mul_inv]
lemma fee_bound (hB : Modest B) (h : P.Clean) :
    ‖fee P‖ * P.e ≤ Real.exp (-total P)*cost B P := by
  rw [fee_exact h,mul_assoc,inv_mul_eq_div]
  have he := clean_pos h.2.2.2.2
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr he))]
  exact (Quartic.totient_weight P.e he).trans
    (mul_le_mul_of_nonneg_right (cost_tau hB (em P)) (Nat.cast_nonneg _))
lemma coefficient_bound [NeZero M] (θ : DirichletCharacter ℂ M) (hB : Modest B)
    (h : P.Clean) (hw : w ∈ choices P.d P.e) (hw' : w' ∈ choices P.d P.e) :
    ‖coefficient θ P w w'‖ ≤ Real.exp (-total P) * cost B P^11 := by
  have h₀ := cost_nn hB P
  rw [coefficient,norm_mul]
  refine (mul_le_mul_of_nonneg_left (pair_bound θ hB h hw hw') (norm_nonneg _)).trans ?_
  rw [← mul_assoc,pow_succ' (cost B P) 10,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fee_bound hB h) (by positivity)
lemma row_bound [NeZero M] (θ : DirichletCharacter ℂ M) (hB : Modest B) (h : P.Clean) :
    (∑ w ∈ choices P.d P.e, ∑ w' ∈ choices P.d P.e,
      ‖coefficient θ P w w'‖) ≤ Real.exp (-total P) * cost B P^17 := by
  have h₀ := cost_nn hB P
  have hs (w : Choice) (hw : w ∈ choices P.d P.e) :=
    sum_le_card_nsmul (choices P.d P.e) (fun w' => ‖coefficient θ P w w'‖) _
      (fun _ hw' => coefficient_bound θ hB h hw hw')
  refine (sum_le_card_nsmul _ _ _ hs).trans ?_
  rw [nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (num_choices hB h) 2)
    (by positivity : 0 ≤ Real.exp (-total P) * cost B P^11)).trans_eq ?_
  ring
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Absorb
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
def margin (P : Row) := Real.exp (-(101/100)*total P)
def saving (i : PartLevel) := Residual.fade (1/40) i.val
lemma margin_nn (P : Row) : 0 ≤ margin P := (Real.exp_pos _).le
lemma saving_nn (i : PartLevel) : 0 ≤ saving i := (Real.exp_pos _).le
lemma price_exp (hB : Modest B) (i : PartLevel) (P : Row) :
    Real.exp (-total P) * cost B P^17 * Real.exp (-loss i P) ≤
      B^17 * saving i * margin P := by
  have h₀ := B_nn hB
  rw [cost,mul_pow,mul_left_comm,← Real.exp_nat_mul,mul_assoc (B^17),← Real.exp_add,
    ← Real.exp_add,mul_assoc (B^17),saving,Residual.fade,margin,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,loss,← L_eq]
  push_cast
  linarith [total_nn P]
theorem absorb [NeZero M] (θ : DirichletCharacter ℂ M) (hB : Modest B)
    (h : P.Clean) (i : PartLevel) (hD : 0 ≤ D) (G : Choice → Choice → ℂ)
    (hG : ∀ w ∈ choices P.d P.e, ∀ w' ∈ choices P.d P.e,
      ‖G w w'‖ ≤ ‖coefficient θ P w w'‖ * (D * Real.exp (-loss i P))) :
    ‖∑ w ∈ choices P.d P.e, ∑ w' ∈ choices P.d P.e, G w w'‖ ≤
      B^17 * saving i * margin P * D := by
  have h' := row_bound θ hB h
  apply le_trans _ ((mul_le_mul_of_nonneg_right (price_exp hB i P) hD))
  rw [mul_right_comm _ (Real.exp _),mul_assoc _ D]
  apply le_trans _ (mul_le_mul_of_nonneg_right h' (mul_nonneg hD (Real.exp_pos _).le))
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
  rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum (hG w hw))
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Margin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
def index (P : Row) := (P.b,P.c,P.d,P.a,P.e)
lemma index_injective : Function.Injective index := by
  rintro ⟨b,c,d,a,e⟩ ⟨b',c',d',a',e'⟩ h
  exact (by simpa [index] using h)
lemma margin_sum : Summable margin := by
  have h := Weyl.fade_sum (by norm_num : (1:ℝ)<101/100)
  have hn := Weyl.fade_nn (101/100)
  have h₂ := h.mul_of_nonneg h hn hn
  have h₃ := h.mul_of_nonneg h₂ hn (fun p => mul_nonneg (hn _) (hn _))
  have h₄ := h.mul_of_nonneg h₃ hn (fun p => mul_nonneg (hn _) (mul_nonneg (hn _) (hn _)))
  have h₅ := h.mul_of_nonneg h₄ hn (fun p => mul_nonneg (hn _)
    (mul_nonneg (hn _) (mul_nonneg (hn _) (hn _))))
  refine (h₅.comp_injective index_injective).congr fun P => ?_
  simp only [index,Function.comp_apply,margin,total,L,Weyl.fade,← Real.exp_add]
  ring_nf
theorem original_bound (hw : Good 10 W) (neg : Bool)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ, ∀ v : ℕ,
      ‖mainTerm neg W θ e m n a b t v‖ ≤ C * Real.exp (8*t+a+b) * Weyl.fade 2 v := by
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := Ramified.split θ
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨A,hA,h⟩ := Ramified.stitched_summary (Λ:=Λ) hw neg ψ
  have hp := (Sampling.costAt_sum q (by norm_num : (0:ℝ)<3/2)).hasSum
  have hn : 0 ≤ ∑' p : Sampling.PP q, Sampling.costAt (3/2) p :=
    tsum_nonneg (Sampling.costAt_nn _)
  refine ⟨A * (∑' p : Sampling.PP q, Sampling.costAt (3/2) p),by positivity,?_⟩
  intro e m n he a b t v
  rw [← (Ramified.restore_row hs hw neg e m n a b t v).tsum_eq,
    mul_right_comm A _ (Real.exp _),mul_assoc]
  exact tsum_of_norm_bounded ((hp.mul_right (Weyl.fade 2 v)).mul_left _)
    (fun p => h H β e m n he a b t p v)
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Absolute
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
theorem family_sum (hw : Good 10 W) (neg : Bool) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) :
    Summable (family neg W z i θ t) := by
  obtain ⟨B,hB⟩ := Weyl.controlled (by norm_num : (0:ℝ)<1/10000)
  obtain ⟨C,hC,h⟩ := original_bound hw neg θ
  have hs := margin_sum.mul_of_nonneg (Weyl.fade_sum (by norm_num : (1:ℝ)<2)) margin_nn
    (Weyl.fade_nn _)
  apply Summable.of_norm_bounded (hs.mul_left
    (B^17*saving i * (C*Real.exp (8*t+allowance z))))
  rintro ⟨P,v⟩
  have hf := Weyl.fade_nn 2 v
  have h₀ := B_nn hB
  have h₁ := saving_nn i
  have h₂ := margin_nn P
  rw [family,Function.uncurry_apply_pair,column]
  split
  case isFalse => rw [norm_zero];exact mul_nonneg (by positivity) (mul_nonneg h₂ hf)
  next hc =>
    refine le_trans (absorb θ hB hc i (D:=C*Real.exp (8*t+allowance z)*Weyl.fade 2 v)
      (by positivity) (fun w w' => piece neg W z i θ t P w w' v) ?_) ?_
    case refine_2 => exact le_of_eq (by dsimp;ring)
    intro w hw w' hw'
    rw [piece,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (h P.e _ _ (clean_pos hc.2.2.2.2) _ _ _ v).trans ?_
    rw [mul_right_comm _ (Weyl.fade _ _),mul_assoc C _ (Real.exp _),← Real.exp_add,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (direct_exponent i P w w' z t)) hC) hf
def aggregate (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) :=
  ∑' v, column neg W z i θ t P v
theorem aggregate_sum (hw : Good 10 W) (neg : Bool) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) :
    HasSum (aggregate neg W z i θ t) (Paired.marked neg W z i θ t) := by
  have hs := family_sum hw neg z i θ t
  exact (sum_all hw hs).prod_fiberwise (fun P => (hs.prod_factor P).hasSum)
end GLPrime.Eisen.Higher.OffDiagonal
end
end

end Ogp01AnglesTypicalProof

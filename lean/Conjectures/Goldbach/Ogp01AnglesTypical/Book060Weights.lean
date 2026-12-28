import Conjectures.Goldbach.Ogp01AnglesTypical.Book055Vector
import Conjectures.Goldbach.Ogp01AnglesTypical.Book059Paired
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Weights.Saving
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
theorem cancellation (U : ℕ) [NeZero U] (u : ℝ) (hε : 0 < ε) (hη : 2*ε < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : ℕ → ℂ), Pattern U w → ∀ e m n : ℕ,
      0 < e → 0 < m → 0 < n → ∀ neg,
      Cancel (kernel w e (m*n) (gap neg m n)) u η
        (B * Real.exp (ε*(Real.log e+Real.log m+Real.log n))) := by
  obtain ⟨C,hc⟩ := controlled hε
  let A := C * cost C U u * Real.exp (ε*Real.log 2+η*max u 0)
  have hC := zero_le_one.trans hc.1
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC (cost_nn hC U _)) (Real.exp_pos _).le
  let F := fade (1+η-2*ε)
  have hF : Summable F := fade_sum (by linarith)
  have h₀ : 0 ≤ ∑' l, F l := tsum_nonneg (fade_nn _)
  refine ⟨A*(∑' l, F l),mul_nonneg hA h₀,fun w hw e m n he hm hn neg x => ?_⟩
  let b := Real.exp (ε*(Real.log e+Real.log m+Real.log n))
  change ‖massDiff _ _ _‖ ≤ A * _ * b * _
  rw [diff_rule]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun l hl => individual hc hε.le hw he hm hn neg
    (show 0 ≤ η by linarith) hl)).trans
  rw [← mul_sum]
  change A*b*Real.exp (η*x)*_ ≤ _
  exact (mul_le_mul_of_nonneg_left (hF.sum_le_tsum (Ioc 0 (top x u))
    (fun i _ => fade_nn _ _)) (by unfold b; positivity)).trans_eq (by ring)
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
open DirichletCharacter
open Quartic (primitive)
open Paired (sign color sign_norm color_sum)
variable {v : ℕ} {neg : Bool}
def pick (neg : Bool) (m n : ℕ) (χ : DirichletCharacter ℂ v) :=
  sign neg χ * color χ (m,n)
lemma pick_zero (hu : ¬(m*n).Coprime v) (neg : Bool) (χ : DirichletCharacter ℂ v) :
    pick neg m n χ = 0 := by
  have hh : χ m * χ n = 0 := by
    rw [← map_mul,← Nat.cast_mul]
    exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime (m*n) _).mp hu)
  rcases mul_eq_zero.mp hh with hh|hh <;> simp [pick,color,hh]
lemma pick_lift (hu : (m*n).Coprime v) (hf : f ∣ v) (neg : Bool)
    (χ : DirichletCharacter ℂ f) : pick neg m n (changeLevel hf χ) = pick neg m n χ := by
  have hh : changeLevel hf χ (-1) = χ (-1) := by
    simpa using changeLevel_eq_cast_of_dvd' χ hf (a:=(-1:ℤ)) ⟨-1,0,by ring⟩
  obtain ⟨hm,hn⟩ := Nat.coprime_mul_iff_left.mp hu
  have h (b : ℕ) (hb : b.Coprime v) : changeLevel hf χ b = χ b := by
    simpa using changeLevel_eq_cast_of_dvd' χ hf hb.isCoprime
  simp only [pick,color,sign,hh,h m hm,h n hn]
theorem conductor [NeZero v] [NeZero f] (hf : f ∣ v) (neg : Bool) (m n : ℕ) :
    (∑ χ : DirichletCharacter ℂ v with χ.conductor ∣ f, pick neg m n χ) =
      cop (m*n) v * (if f ∣ gap neg m n then (f.totient:ℂ) else 0) := by
  by_cases h : (m*n).Coprime v
  · rw [Quartic.Select.through hf]
    simp_rw [pick_lift h hf]
    have hm := (Nat.coprime_mul_iff_left.mp h).1.of_dvd_right hf
    have he := color_sum neg hm n
    have hu : (f.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
    change (∑ χ : DirichletCharacter ℂ f, sign neg χ * color χ (m,n)) = _
    have he := congrArg ((f.totient:ℂ)*·) he
    rw [mul_inv_cancel_left₀ hu] at he
    rw [he,cop,ite_eq_left h,one_mul]
    split <;> simp
  simp [pick_zero h,cop,h]
theorem primitive_eq [NeZero v] (neg : Bool) (m n : ℕ) :
    (∑ χ ∈ primitive v, pick neg m n χ) =
      ∑ l ∈ v.divisors, mu l *
        (cop (m*n) v * (if v/l ∣ gap neg m n then (↑(v/l).totient:ℂ) else 0)) := by
  rw [Quartic.Select.primitive_sum]
  refine sum_congr rfl fun l hl => ?_
  have : NeZero (v/l) := ⟨Voronoi.quotient_ne hl⟩
  rw [conductor (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hl))]
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
open DirichletCharacter
open Quartic (primitive)
open Paired (sign color sign_norm color_sum)
variable {v : ℕ} {neg : Bool}
theorem at_divisor (he : 0 < e) (hl : l ∈ v.divisors) (w : ℕ → ℂ)
    (m n : ℕ) (neg : Bool) :
    scalar e (m*n) l * ray w e (m*n) (gap neg m n) l (v/l) =
      (((e.totient:ℂ)/(↑(e*v).totient:ℂ)) * w v) *
        (mu l * (cop (m*n) v * (if v/l ∣ gap neg m n then (↑(v/l).totient:ℂ) else 0))) := by
  have hh := mul_pos he (Nat.pos_of_mem_divisors hl)
  have hd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl)
  have hu : (↑(e*l).totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hh).ne'
  have hm : (e*l)*(v/l) = e*v := by rw [mul_assoc,hd]
  have hc : cop (m*n) v = cop (m*n) l * cop (m*n) (v/l) := by
    rw [← cop_mul,hd]
  rw [scalar,ray,gated]
  split
  · rw [filtered,correction_eq hh (Nat.pos_of_ne_zero (Voronoi.quotient_ne hl)),hm,hd,hc]
    rw [div_eq_mul_inv (mu l * _ * _),div_eq_mul_inv (_ * _ : ℂ)]
    field_simp
  simp
def orbitWeight (w : ℕ → ℂ) (e m n : ℕ) (neg : Bool) := kernel w e (m*n) (gap neg m n)
theorem identity [NeZero v] (he : 0 < e) (w : ℕ → ℂ) (m n : ℕ) (neg : Bool) :
    orbitWeight w e m n neg v =
      ((e.totient:ℂ)/(↑(e*v).totient:ℂ)) * w v *
      (∑ χ ∈ primitive v, pick neg m n χ) := by
  rw [primitive_eq,mul_sum]
  exact sum_congr rfl fun _ hl => at_divisor he hl w m n neg
lemma pick_norm [NeZero v] (m n : ℕ) (neg : Bool) (χ : DirichletCharacter ℂ v) :
    ‖pick neg m n χ‖ ≤ 1 := by
  simp only [pick,color,norm_mul,norm_conj]
  exact mul_le_one₀ (sign_norm _ _) (by positivity)
    (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))
lemma count_primitive [NeZero v] : ((primitive v).card:ℝ) ≤ v.totient := by
  have hn : Fintype.card (DirichletCharacter ℂ v) = v.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ v
  rw [← hn]
  exact Nat.cast_le.mpr (card_le_univ _)
theorem limited (he : 0 < e) (hw : Limited w) (m n : ℕ) (neg : Bool) :
    Limited (orbitWeight w e m n neg) := by
  intro v
  by_cases hv : v=0
  · simp [orbitWeight,kernel,hv]
  have : NeZero v := ⟨hv⟩
  have hb : ‖∑ χ ∈ primitive v, pick neg m n χ‖ ≤ (v.totient:ℝ) := by
    apply (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun χ _ =>
      pick_norm m n neg χ)).trans ?_)
    rw [nsmul_eq_mul,mul_one]
    exact count_primitive
  rw [identity he,norm_mul,norm_mul,norm_div,norm_natCast,norm_natCast]
  apply (mul_le_mul (mul_le_of_le_one_right (by positivity) (hw _)) hb
    (norm_nonneg _) (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mul_pos he (NeZero.pos v)))),one_mul]
  exact_mod_cast Nat.totient_super_multiplicative e v
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
open DirichletCharacter
open Quartic (primitive)
open Paired (sign color sign_norm color_sum)
variable {v : ℕ} {neg : Bool}
variable {W : Test}
theorem comparison_uniform (h : Good 11 W) (n j : Bool)
    (U : ℕ) [NeZero U] (u : ℝ) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hε : 0 < ε) (hη : 2*ε < η) (hη' : η < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → ℂ), Pattern U w →
      ∀ e m k : ℕ, 0 < e → 0 < m → 0 < k → ∀ sign : Bool,
      ∀ q s t : ℝ,
      let F := fun r => result n W j r s t
      let K := orbitWeight w e m k sign
      ‖total K F (q+u) - E u * total K F q‖ ≤
        C * Real.exp (ε*(Real.log e+Real.log m+Real.log k)+η*q+σ*(s+t)) := by
  obtain ⟨A,hA,ha⟩ := limited_result h n j hs hs' (show 0<η by linarith) hη'
  obtain ⟨B,hB,hb⟩ := cancellation U u hε hη
  refine ⟨B*A,by positivity,fun w hw e m k he hm hk sign q s t => ?_⟩
  refine (ha s t _ (limited he hw.le m k sign) u _ (mul_nonneg hB (Real.exp_pos _).le)
    (hb w hw e m k he hm hk sign) q).trans_eq ?_
  rw [mul_right_comm B,mul_assoc (B*A),← Real.exp_add,add_assoc _ (η*q)]
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Ramified.Unfold
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (modulus level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
def low (ψ : DirichletCharacter ℂ q) :=
  Residual.reduced ψ ψ.primitiveCharacter data.k data.c
lemma low_right (ψ : DirichletCharacter ℂ q) : Right (low ψ) :=
  ⟨Residual.reduced_zero ..,Residual.reduced_sum _ _ data.form (by norm_num)⟩
theorem input_twist (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :
    Residual.input α ψ data.k data.c = tw α (low ψ) := by
  unfold Residual.input low Residual.reduced Residual.remove
  rw [General.tw_conv,General.tw_conv]
  refine congrArg₂ LSeries.convolution ?_ ?_
  · refine congrArg₂ LSeries.convolution ?_ ?_
    · funext n
      exact combine_nat ψ α n
    funext n
    simp only [Adjoint.mark,tw,combine_nat]
    ring
  funext n
  rw [tw,tw,tw,combine_nat,mul_assoc]
lemma cost_right (ψ : DirichletCharacter ℂ q) (α : DirichletCharacter ℂ Q) [NeZero q] :
    Sampling.legal (Residual.twistCost α ψ) := Residual.twistCost_norm _ _
lemma attached_right (θ : DirichletCharacter ℂ Q) :
    Right (Adjoint.mark θ (Adjoint.A data.k data.c)) :=
  ⟨Adjoint.mark_zero ..,Adjoint.A_sum _ _ _ data.form (by norm_num)⟩
lemma variable_right (α : DirichletCharacter ℂ Q) {g : Seq} (hg : Right g) : Right (tw α g) := by
  refine ⟨by simp [tw,hg.zero],?_⟩
  refine hg.sum.norm.of_norm_bounded fun n => ?_
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
  split
  · exact le_rfl
  rw [tw,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (α.norm_le_one _))
    (by positivity)
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (modulus level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
structure Allocation (H q : ℕ) : Prop where
  full : level ∣ H*q
  small : q ∣ level
  away : H.Coprime q
lemma low_coprime (ha : Allocation H q) (hc : v.Coprime base) : v.Coprime q :=
  ((Paired.prime_to v).mpr hc).of_dvd_right ha.small
lemma level_split {P : ℕ} (hP : 0 < P) :
    ∃ H q, 0 < H ∧ 0 < q ∧ Allocation H q ∧ H ∣ P ∧ P ∣ H*q := by
  let H := Nat.factorizationLCMRight level P
  let q := Nat.factorizationLCMLeft level P
  have he : H*q = Nat.lcm level P := by
    rw [Nat.mul_comm]
    exact Nat.factorizationLCMLeft_mul_factorizationLCMRight (NeZero.ne _) hP.ne'
  refine ⟨H,q,Nat.factorizationLCMRight_pos _ _,Nat.factorizationLCMLeft_pos _ _,
    ⟨he.symm ▸ Nat.dvd_lcm_left _ _,Nat.factorizationLCMLeft_dvd_left _ _,
      (Nat.coprime_factorizationLCMLeft_factorizationLCMRight _ _).symm⟩,
    Nat.factorizationLCMRight_dvd_right _ _,he.symm ▸ Nat.dvd_lcm_right _ _⟩
lemma high_primitive [NeZero H] [NeZero q] (ha : Allocation H q)
    (hc : H ∣ (combine (β,ψ)).conductor) : β.IsPrimitive := by
  let θ := β.changeLevel (dvd_mul_right H q)
  let ν := ψ.changeLevel (dvd_mul_left q H)
  have hd := (show H ∣ (θ*ν).conductor from hc).trans (conductor_mul_dvd_lcm_conductor θ ν)
  rw [conductor_changeLevel,conductor_changeLevel] at hd
  exact Nat.dvd_antisymm β.conductor_dvd_level
    ((ha.away.of_dvd_right ψ.conductor_dvd_level).dvd_of_dvd_mul_right
      (hd.trans (Nat.lcm_dvd_mul _ _)))
structure Split (i : PartLevel) (δ : Divisor) (χ : DirichletCharacter ℂ (Paired.modulus i δ))
    (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q) : Prop where
  alloc : Allocation H q
  divides : H ∣ Paired.modulus i δ
  prim : β.IsPrimitive
  agrees : ∀ n : ℕ, χ n = combine (β,ψ) n ∨ ¬n.Coprime base
theorem split (χ : DirichletCharacter ℂ (Paired.modulus i δ)) :
    ∃ H q : ℕ, 0 < H ∧ 0 < q ∧ ∃ (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q),
      Split i δ χ β ψ := by
  have hp := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos _)
  obtain ⟨H,q,hH,hq,ha,hF,h⟩ := level_split hp
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨⟨β,ψ⟩,hβ⟩ := (combine_bijective ha.away).surjective (changeLevel h χ.primitiveCharacter)
  have hd := hF.trans χ.conductor_dvd_level
  refine ⟨H,q,hH,hq,β,ψ,ha,hd,high_primitive (ψ:=ψ) ha ?_,fun n => ?_⟩
  · rw [hβ,conductor_changeLevel]
    exact hF.trans (dvd_of_eq (show χ.conductor=χ.primitiveCharacter.conductor from
      (show χ.primitiveCharacter.IsPrimitive from primitiveCharacter_isPrimitive χ).symm))
  by_cases hn : n.Coprime base
  case neg => exact Or.inr hn
  left
  have hu := Paired.modulus_cop i δ hn
  have ht := (hu.of_dvd_right hd).mul_right (low_coprime ha hn)
  have hc : χ n = χ.primitiveCharacter n := by
    simpa [changeLevel_primitiveCharacter] using
      changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hu.isCoprime
  rw [hc,hβ]
  symm
  simpa using changeLevel_eq_cast_of_dvd' χ.primitiveCharacter h ht.isCoprime
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Universal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
open OGP
open Residual (Duality)
variable [NeZero q] [NeZero R] {g : Seq}
def Represents (ψ : DirichletCharacter ℂ q) (k : ℕ) (c : Seq)
    (u : (ZMod (q^3*R))ˣ) (g : Seq) :=
  Tiny g ∧ g 0 = 0 ∧
    ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (q^3*R)),
      level ∣ Q*q → Enabled Q (q^3) R → ZMod.unitOfCoprime Q h = u → α.IsPrimitive →
      Duality ψ k (q^3) R c g α
lemma universal_aux {L : ℕ} {ξ : DirichletCharacter ℂ L} {c : Seq}
    (hl : L^2 ∣ level) (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    (ψ : DirichletCharacter ℂ q) (u : (ZMod (q^3*R))ˣ) :
    ∃ g, Represents ψ k c u g := by
  have hq : q ∣ q^3*R := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  by_cases hex : ∃ Q, level ∣ Q*q ∧ Nat.Coprime Q (q^3*R)
  case neg =>
    exact ⟨fun _ => 0,Tiny.of_bdd (A:=0) (fun _ _ => by simp),rfl,
      fun Q _ α h hf => False.elim (hex ⟨Q,hf,h⟩)⟩
  obtain ⟨Q,hf,hQ⟩ := hex
  obtain ⟨N,K,hN,hK,rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (hl.trans hf))
  have hw := hQ.of_dvd_left hN
  have hj := hw.of_dvd_right hq
  have : NeZero N := ⟨(Nat.pos_of_mul_pos_right hc.level).ne'⟩
  have : NeZero K := ⟨(Nat.pos_of_mul_pos_left hc.level).ne'⟩
  obtain ⟨⟨ξ',ν⟩,rfl⟩ := (combine_bijective (hj.of_dvd_right hK)).surjective ξ
  have ht : K*q^2 ∣ q^3 := by rw [show q^3=q*q^2 by ring]; exact Nat.mul_dvd_mul hK (dvd_refl _)
  obtain ⟨g,hg,hz,ha⟩ := Residual.reciprocity ψ ht (dvd_refl (q^3)) hK hw hc hn u
  refine ⟨g,hg,hz,fun X _ α h hx => ha X α h ?_⟩
  exact (hj.pow_left 2).dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (dvd_mul_right N K) 2).trans (hl.trans hx))
theorem universal (ψ : DirichletCharacter ℂ q) (u : (ZMod (q^3*R))ˣ) :
    ∃ g, Represents ψ data.k data.c u g :=
  universal_aux (base_level.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) data.form data.nonCM ψ u
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Route
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
def width (b : Bool) : ℕ := if b then 2 else 1
instance (b : Bool) : NeZero (width b) := ⟨by cases b <;> decide⟩
abbrev Route (q : ℕ) := Σ b : Bool, (ZMod (q^3*width b))ˣ
abbrev period (q : ℕ) (b : Bool) := base*(q^3*width b)
def Along (H : ℕ) (i : Route q) (v : ℕ) :=
  v.Coprime base ∧ Enabled (v*H) (q^3) (width i.1) ∧ (↑(v*H) : ZMod _) = i.2.val
def weight (H : ℕ) (i : Route q) (v : ℕ) : ℂ := if Along H i v then 1 else 0
lemma along_away {i : Route q} (h : Along H i v) : (v*H).Coprime (q^3*width i.1) :=
  (ZMod.isUnit_iff_coprime _ _).mp (h.2.2.symm ▸ i.2.isUnit)
lemma ev_enabled {b : Bool} (h : 1 < v*H) : Enabled (v*H) (q^3) (width b) ↔ width b = 1 := by
  simp [Enabled,h,ne_of_gt h]
lemma pattern (i : Route q) : Quadrature.Pattern (period q i.1) (weight H i) := by
  let π₁ := ZMod.castHom (dvd_mul_right base (q^3*width i.1)) (ZMod base)
  let π₂ := ZMod.castHom (dvd_mul_left (q^3*width i.1) base) (ZMod (q^3*width i.1))
  let ρ := fun t : ZMod (period q i.1) =>
    if IsUnit (π₁ t) ∧ width i.1 = 1 ∧ π₂ t * H = i.2.val then (1:ℂ) else 0
  refine ⟨fun v => ?_,ρ,fun t => ?_,fun v hv => ?_⟩
  · unfold weight
    split <;> simp
  · unfold ρ
    split <;> simp
  have h : 1 < v*H := hv.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  simp only [weight,Along,ev_enabled h,ρ,map_natCast,ZMod.isUnit_iff_coprime,Nat.cast_mul]
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Partition
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
lemma Allocation.extend (ha : Allocation H q) (v : ℕ) : level ∣ (v*H)*q :=
  ha.full.trans (by rw [mul_assoc]; exact dvd_mul_left _ _)
lemma unique_route (i j : Route q) (hi : Along H i v) (hj : Along H j v) : i = j := by
  obtain ⟨b,u₁⟩ := i
  obtain ⟨c,u₂⟩ := j
  have hb : b = c := by
    have hi := hi.2.1
    have hj := hj.2.1
    rcases hi with ⟨h,h'⟩|⟨h,_,h'⟩ <;> rcases hj with ⟨k,k'⟩|⟨k,_,k'⟩
    all_goals first | omega | cases b <;> cases c <;> simp [width] at h k ⊢
  subst c
  have : u₁ = u₂ := Units.ext (hi.2.2.symm.trans hj.2.2)
  rw [this]
lemma route_exists (ha : Allocation H q) (hv : 0 < v) (hc : v.Coprime base) :
    ∃ i : Route q, Along H i v := by
  have ht : 0 < v*H := mul_pos hv (NeZero.pos _)
  by_cases he : v*H=1
  · have hq : 1 < q^3 := by
      have hh := ha.extend v
      rw [he,one_mul] at hh
      have hl := base_wide.trans (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hh)
      exact lt_of_lt_of_le (by decide : 1 < 16) (Nat.le_of_dvd (pow_pos (NeZero.pos q) 3)
        (hl.trans (dvd_pow_self _ (by decide : 3 ≠ 0))))
    have h : (v*H).Coprime (q^3*width true) := he.symm ▸ Nat.coprime_one_left _
    exact ⟨⟨true,ZMod.unitOfCoprime _ h⟩,hc,Or.inr ⟨rfl,hq,he⟩,rfl⟩
  have h : (v*H).Coprime (q^3*width false) := by
    simpa [width] using ((low_coprime ha hc).mul_left ha.away).pow_right 3
  exact ⟨⟨false,ZMod.unitOfCoprime _ h⟩,hc,Or.inl ⟨rfl,by omega⟩,rfl⟩
theorem complete (ha : Allocation H q) (hv : 0 < v) :
    (∑ i : Route q, weight H i v) = if v.Coprime base then 1 else 0 := by
  by_cases hc : v.Coprime base
  · obtain ⟨i,hi⟩ := route_exists ha hv hc
    rw [sum_eq_single i,weight,ite_eq_left hi,ite_eq_left hc]
    · intro j _ hj
      exact ite_eq_right (fun he => hj (unique_route j i he hi))
    simp
  simp [weight,Along,hc]
def rev (ψ : DirichletCharacter ℂ q) (i : Route q) : Seq :=
  (universal ψ i.2).choose
lemma rev_spec (ψ : DirichletCharacter ℂ q) (i : Route q) :
    Represents ψ data.k data.c i.2 (rev ψ i) := (universal ψ i.2).choose_spec
lemma rev_right (ψ : DirichletCharacter ℂ q) (i : Route q) : Right (rev ψ i) :=
  ⟨(rev_spec ψ i).2.1,(rev_spec ψ i).1.sum (by norm_num)⟩
theorem duality [NeZero v] (ha : Allocation H q) (i : Route q) (hi : Along H i v)
    (ψ : DirichletCharacter ℂ q) (α : DirichletCharacter ℂ (v*H)) (hp : α.IsPrimitive) :
    Residual.Duality ψ data.k (q^3) (width i.1) data.c (rev ψ i) α :=
  (rev_spec ψ i).2.2 _ α (along_away hi) (ha.extend v) hi.2.1 (Units.ext hi.2.2) hp
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
omit [NeZero H] in
lemma negative_one (χ : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ H) :
    combine (χ,β) (-1) = χ (-1) * β (-1) := by
  rw [General.combine_unit _ _ (isUnit_one.neg)]
  simp
def phase (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (neg j sign : Bool) : ℂ :=
  if neg = sign then 1/2 else
    (if j then -1 else 1) * combine (β,ψ.primitiveCharacter) (-1) / 2
lemma phase_bound (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (neg j sign : Bool) : ‖phase β ψ neg j sign‖ ≤ 1 := by
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have h := (combine (β,ψ.primitiveCharacter)).norm_le_one (-1)
  unfold phase
  split_ifs <;> norm_num [norm_div]
lemma arch (χ : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) :
    (!Residual.archChoice (combine (χ,β)) ψ) =
      !decide (χ (-1) * combine (β,ψ.primitiveCharacter) (-1) = 1) := by
  simp [Residual.archChoice,Adjoint.parity,DirichletCharacter.Even,negative_one,mul_assoc]
theorem resolved (χ : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (neg : Bool) (m n : ℕ) (F : Bool → ℂ) :
    pick neg m n χ * F (!Residual.archChoice (combine (χ,β)) ψ) =
      ∑ j : Bool, ∑ s : Bool, phase β ψ neg j s * (pick s m n χ * F j) := by
  rw [arch]
  rcases χ.even_or_odd with h|h <;>
    rcases (combine (β,ψ.primitiveCharacter)).even_or_odd with he|he <;>
    cases neg <;> simp only [DirichletCharacter.Even,DirichletCharacter.Odd] at h he <;>
    simp [phase,pick,sign,h,he] <;> norm_num <;> ring
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Applied
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Sampling (adjusted massAt expense tariff size)
structure Applicable (β : DirichletCharacter ℂ H) (q : ℕ) : Prop where
  allocation : Allocation H q
  away : ∀ v : ℕ, v.Coprime base → v.Coprime H
  primitive : β.IsPrimitive
lemma Split.applies (hs : Split i δ θ β ψ) : Applicable β q :=
  ⟨hs.alloc,fun v hv => (Paired.modulus_cop i δ hv).of_dvd_right hs.divides,hs.prim⟩
lemma Applicable.paired [NeZero v] (ha : Applicable β q) (hi : Along H o v)
    (hg : γ ∈ Quartic.primitive v) : (combine (γ,β)).IsPrimitive :=
  Residual.primitive_prod (ha.away v hi.1) (mem_filter.mp hg).2 ha.primitive
variable {g : Seq}
lemma smaller [NeZero v] (γ : DirichletCharacter ℂ v) (g : Seq) (σ : ℝ) (n : ℕ) :
    expense σ (tw γ g) n ≤ expense σ g n := by
  unfold Sampling.expense adjusted
  rw [tw,mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (γ.norm_le_one _))
    (Real.exp_pos _).le
lemma cheaper [NeZero v] (γ : DirichletCharacter ℂ v) (hg : FiniteAt σ g) :
    size σ (tw γ g) ≤ size σ g :=
  (Summable.of_nonneg_of_le (Sampling.expense_nn _ _) (smaller γ g σ) hg).tsum_le_tsum
    (smaller γ g σ) hg
lemma known [NeZero v] (γ : DirichletCharacter ℂ v) (hg : FiniteAt σ g) :
    FiniteAt σ (tw γ g) :=
  Summable.of_nonneg_of_le (Sampling.expense_nn _ _) (smaller γ g σ) hg
lemma reverse_pick (γ : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ H) (g : Seq)
    (neg : Bool) (m n : ℕ) (p : Indices) :
    pick neg m n γ * massAt (tw (combine (γ,β))⁻¹ g) (tw (combine (γ,β))⁻¹ g) p =
    pick neg (m*p.2) (n*p.1) γ * massAt (tw β⁻¹ g) (tw β⁻¹ g) p := by
  have h (n : ℕ) : γ⁻¹ n = conj (γ n) := (MulChar.star_apply' γ n).symm
  simp only [pick,color,massAt,adjusted,tw,Residual.combine_inv,combine_nat,Nat.cast_mul,
    map_mul,h,starRingEnd_apply,star_star]
  ring
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Surface
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
def surface (neg : Bool) (W : Test) (j₀ sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq) (a b t : ℝ) (p : Indices) (v : ℕ) :=
  orbitWeight w e (m*p.2) (n*p.1) sg v * Sampling.summand g g a b (result neg W j₀ (Real.log v-t)) p
def integral (neg : Bool) (W : Test) (j₀ sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq) (a b t : ℝ) (p : Indices) :=
  massAt g g p * total (orbitWeight w e (m*p.2) (n*p.1) sg)
    (fun r => result neg W j₀ r (a-Real.log p.1) (b-Real.log p.2)) t
lemma shape (hw : Good 10 W) (neg j₀ : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (v : ℕ), Sampling.Grade 1 (C*Real.exp (2*t)*Weyl.fade 2 v)
      (result neg W j₀ (Real.log v-t)) := by
  obtain ⟨C,hC,h⟩ := Midpoint.intermediate (Λ:=Λ) hw neg j₀ (by norm_num : (0:ℝ) ≤ 1) le_rfl
  refine ⟨C,hC,fun t v s r => (h _ _ _).trans ?_⟩
  rw [Weyl.fade,mul_assoc C,mul_assoc C,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_max_left (Real.log (v:ℝ)-t) (0:ℝ)])) hC
theorem surface_sum (hw : Good 10 W) (he : 0 < e) (hl : Limited w)
    (hg : FiniteAt 1 g) (neg j₀ sg : Bool) (m n : ℕ) (a b t : ℝ) :
    Summable (Function.uncurry (surface neg W j₀ sg w e m n g a b t)) := by
  obtain ⟨C,hC,h⟩ := shape (Λ:=Λ) hw neg j₀
  have hp : ∀ p, 0 ≤ tariff 1 g g p := fun _ =>
    mul_nonneg (Sampling.expense_nn ..) (Sampling.expense_nn ..)
  have hv := (tariff_sum hg hg).summable.mul_of_nonneg (fade_sum (by norm_num : (1:ℝ)<2))
    hp (fun v => fade_nn _ _)
  refine Summable.of_norm_bounded (hv.mul_left (C*Real.exp (2*t)*Real.exp (1*(a+b)))) ?_
  rintro ⟨p,v⟩
  rw [Function.uncurry_apply_pair,surface,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (limited he hl _ _ sg v)).trans
    ((Sampling.point_cost (h t v) g g a b p).trans_eq ?_)
  dsimp
  ring
lemma surface_integral (hw : Good 10 W) (he : 0 < e) (hl : Limited w)
    (hg : FiniteAt 1 g) (neg j₀ sg : Bool) (m n : ℕ) (a b t : ℝ) (p : Indices) :
    HasSum (surface neg W j₀ sg w e m n g a b t p)
      (integral neg W j₀ sg w e m n g a b t p) := by
  have hs : Summable (surface neg W j₀ sg w e m n g a b t p) := (surface_sum (Λ:=Λ) hw he hl hg neg j₀ sg m n a b t).prod_factor p
  convert hs.hasSum using 1
  unfold integral total
  rw [← tsum_mul_left]
  refine tsum_congr fun v => ?_
  by_cases hv : v = 0
  · simp [readings,surface,orbitWeight,Quadrature.kernel,hv]
  simp only [readings,ite_eq_left hv,Function.uncurry_apply_pair,surface,Sampling.summand]
  ring
def row (neg : Bool) (W : Test) (j₀ sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq) (a b t : ℝ) (v : ℕ) :=
  ∑' p, surface neg W j₀ sg w e m n g a b t p v
def plane (neg : Bool) (W : Test) (j₀ sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq) (a b t : ℝ) :=
  ∑' p, integral neg W j₀ sg w e m n g a b t p
theorem switch (hw : Good 10 W) (he : 0 < e) (hl : Limited w)
    (hg : FiniteAt 1 g) (neg j₀ sg : Bool) (m n : ℕ) (a b t : ℝ) :
    Summable (integral neg W j₀ sg w e m n g a b t) ∧
    HasSum (row neg W j₀ sg w e m n g a b t) (plane neg W j₀ sg w e m n g a b t) := by
  have hs := surface_sum (Λ:=Λ) hw he hl hg neg j₀ sg m n a b t
  have hh := hs.hasSum.prod_fiberwise
    (surface_integral (Λ:=Λ) hw he hl hg neg j₀ sg m n a b t)
  refine ⟨hh.summable,?_⟩
  unfold plane
  rw [hh.tsum_eq]
  exact (Equiv.prodComm ℕ Indices).hasSum_iff.mpr hs.hasSum |>.prod_fiberwise
    fun v => (hs.prod_symm.prod_factor v).hasSum
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Exponent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
def height (ε η σ : ℝ) (e m n : ℕ) (a b t : ℝ) :=
  ε*(Real.log e+Real.log m+Real.log n)+η*t+σ*(a+b)
lemma exponent (hm : 0 < m) (hn : 0 < n) (g : Seq) (hz : g 0=0)
    (ε η σ : ℝ) (e : ℕ) (a b t : ℝ) (p : Indices) :
    ‖massAt g g p‖ * Real.exp (height ε η σ e (m*p.2) (n*p.1)
      (a-Real.log p.1) (b-Real.log p.2) t) =
    Real.exp (height ε η σ e m n a b t) * tariff (σ-ε) g g p := by
  by_cases h₁ : p.1=0
  · simp [massAt,Sampling.adjusted,tariff,Sampling.expense,h₁,hz]
  by_cases h₂ : p.2=0
  · simp [massAt,Sampling.adjusted,tariff,Sampling.expense,h₂,hz]
  have he : height ε η σ e (m*p.2) (n*p.1) (a-Real.log p.1) (b-Real.log p.2) t =
      height ε η σ e m n a b t + (σ-ε)*(0-Real.log p.1+(0-Real.log p.2)) := by
    simp only [height,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr h₂),
      Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr h₁)]
    ring
  rw [he,Real.exp_add,mul_left_comm,Sampling.scaling]
  simp
def Comparison (neg j₀ : Bool) (W : Test) (U : ℕ) (u ε η σ C : ℝ) :=
  ∀ (w : ℕ → ℂ), Pattern U w → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ sg : Bool,
  ∀ t a b : ℝ, let F := fun r => result neg W j₀ r a b
               let K := orbitWeight w e m n sg
               ‖total K F (t+u) - E u * total K F t‖ ≤
                 C * Real.exp (height ε η σ e m n a b t)
theorem integrate_bound (hc : Comparison neg j₀ W U u ε η σ C)
    (he : 0 < e) (hm : 0 < m) (hn : 0 < n) (hl : Pattern U w) (hz : g 0=0)
    (sg : Bool) (a b t : ℝ) (p : Indices) :
    ‖integral neg W j₀ sg w e m n g a b (t+u) p - E u * integral neg W j₀ sg w e m n g a b t p‖ ≤
      (C * Real.exp (height ε η σ e m n a b t)) * tariff (σ-ε) g g p := by
  rw [integral,integral,mul_left_comm (E u),← mul_sub,norm_mul]
  rw [mul_assoc C,← exponent hm hn g hz,mul_left_comm C]
  by_cases h₁ : p.1=0
  · simp [massAt,Sampling.adjusted,h₁,hz]
  by_cases h₂ : p.2=0
  · simp [massAt,Sampling.adjusted,h₂,hz]
  exact mul_le_mul_of_nonneg_left
    (hc w hl _ _ _ he (mul_pos hm (Nat.pos_of_ne_zero h₂)) (mul_pos hn (Nat.pos_of_ne_zero h₁))
      sg _ _ _) (norm_nonneg _)
theorem compare_plane (hw : Good 10 W) (hc : Comparison (Λ:=Λ) neg j₀ W U u ε η σ C)
    (he : 0 < e) (hm : 0 < m) (hn : 0 < n) (hl : Pattern U w)
    (hz : g 0=0) (hr : FiniteAt 1 g) (hg : FiniteAt (σ-ε) g)
    (sg : Bool) (a b t : ℝ) :
    ‖plane neg W j₀ sg w e m n g a b (t+u) - E u * plane neg W j₀ sg w e m n g a b t‖ ≤
      C * (Sampling.size (σ-ε) g)^2 * Real.exp (height ε η σ e m n a b t) := by
  have hs (x : ℝ) := (switch (Λ:=Λ) hw he hl.le hr neg j₀ sg m n a b x).1
  rw [plane,plane,← tsum_mul_left,← (hs (t+u)).tsum_sub ((hs t).mul_left (E u))]
  rw [sq,mul_right_comm C]
  exact tsum_of_norm_bounded ((tariff_sum hg hg).mul_left _)
    (integrate_bound hc he hm hn hl hz sg a b t)
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Read
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
def normal (e v : ℕ) : ℂ := (e.totient:ℂ)/(↑(e*v).totient:ℂ)
set_option maxHeartbeats 600000 in
theorem read_row [NeZero v] (hw : Good 10 W) (he : 0 < e)
    (hg : Right g) (β : DirichletCharacter ℂ H) (neg j₀ sg : Bool)
    (w : ℕ → ℂ) (m n : ℕ) (a b t : ℝ) :
    row neg W j₀ sg w e m n (tw β⁻¹ g) a b t v =
      normal e v * w v * ∑ χ ∈ primitive v, pick sg m n χ *
        two (tw (combine (χ,β))⁻¹ g) (tw (combine (χ,β))⁻¹ g) a b
          (result neg W j₀ (Real.log v-t)) := by
  obtain ⟨C,_,h⟩ := shape (Λ:=Λ) hw neg j₀
  have hs := hasSum_sum (s:=primitive v) fun χ _ =>
    (two_sum (h t v) (variable_right (combine (χ,β))⁻¹ hg).finite
      (variable_right (combine (χ,β))⁻¹ hg).finite a b).mul_left (pick sg m n χ)
  unfold row
  rw [← hs.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [surface,Quadrature.identity he,normal,mul_assoc,Finset.sum_mul]
  apply congrArg (fun z => ((e.totient:ℂ)/(↑(e*v).totient:ℂ))*w v*z)
  refine sum_congr rfl fun χ _ => ?_
  rw [Sampling.summand,Sampling.summand,← mul_assoc,← mul_assoc,reverse_pick]
lemma row_zero (neg j₀ sg : Bool) (W : Test) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq) (a b t : ℝ) :
    row neg W j₀ sg w e m n g a b t 0 = 0 := by
  simp [row,surface,orbitWeight,Quadrature.kernel]
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Mirror
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
def offset (ψ : DirichletCharacter ℂ q) (o : Route q) : ℝ :=
  3*Real.log (q^3*width o.1:ℕ) - Real.log ψ.conductor
def moved (ψ : DirichletCharacter ℂ q) (o : Route q) (H : ℕ) (a : ℝ) : ℝ :=
  3*Real.log H+offset ψ o-a
def scale (o : Route q) : ℂ := (Residual.charge (q^3) (width o.1) : ℂ)^2
def initial (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ v) :=
  tw (combine (χ,β)) (low ψ)
def finalSeq (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (o : Route q) (χ : DirichletCharacter ℂ v) :=
  tw (combine (χ,β))⁻¹ (rev ψ o)
def direct (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (a b t : ℝ) (χ : DirichletCharacter ℂ v) :=
  two (initial β ψ χ) (initial β ψ χ) (3*t+a) (3*t+b) (complementary neg W (Real.log v-t))
def returned (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (o : Route q) (a b t : ℝ) (χ : DirichletCharacter ℂ v) (j : Bool) :=
  two (finalSeq β ψ o χ) (finalSeq β ψ o χ) (moved ψ o H a) (moved ψ o H b)
    (result neg W j (Real.log v-t))
lemma simplify_lengths (ψ : DirichletCharacter ℂ q) (o : Route q)
    (H v : ℕ) [NeZero H] [NeZero v] (a t : ℝ) :
    3*Real.log (v*H:ℕ)+3*Real.log (q^3*width o.1:ℕ)-Real.log ψ.conductor-(3*t+a)-
      3*(Real.log v-t) = moved ψ o H a := by
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne _))
    (Nat.cast_ne_zero.mpr (NeZero.ne _)),moved,offset]
  ring
theorem mirror [NeZero v] (ha : Applicable β q) (hi : Along H o v)
    (hg : γ ∈ primitive v) (hw : Good 10 W) (neg : Bool)
    (ψ : DirichletCharacter ℂ q) (a b t : ℝ) :
    direct neg W β ψ a b t γ = scale o *
      returned neg W β ψ o a b t γ (!Residual.archChoice (combine (γ,β)) ψ) := by
  obtain ⟨ω,hω,h⟩ := duality ha.allocation o hi ψ _ (ha.paired hi hg)
  have ht : Sampling.Turn (!Residual.archChoice (combine (γ,β)) ψ) ω
      (3*Real.log (v*H:ℕ)+3*Real.log (q^3*width o.1:ℕ)-Real.log ψ.conductor)
      (initial β ψ γ) (finalSeq β ψ o γ) := by
    intro x t
    simp only [initial,finalSeq,← input_twist,mult,Voronoi.arch,Bool.not_not]
    exact h x t
  have he := Sampling.reflect (Λ:=Λ) (variable_right _ (low_right ψ))
    (variable_right _ (rev_right ψ o)) ht hw neg (3*t+a) (3*t+b) (Real.log v-t)
  rw [hω,simplify_lengths,simplify_lengths] at he
  exact he
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Weighted
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
def basis (neg : Bool) (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (o : Route q) (j₀ sg : Bool) := scale o * phase β ψ neg j₀ sg
def weighted (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (e m n : ℕ) (a b t : ℝ) (v : ℕ) :=
  normal e v * ∑ χ ∈ primitive v, pick neg m n χ * direct neg W β ψ a b t χ
lemma insert_mirror [NeZero v] (ha : Applicable β q)
    (hg : γ ∈ primitive v) (hw : Good 10 W) (neg : Bool)
    (ψ : DirichletCharacter ℂ q) (o : Route q) (e m n : ℕ) (a b t : ℝ) :
    weight H o v * (normal e v * (pick neg m n γ * direct neg W β ψ a b t γ)) =
      ∑ j : Bool, ∑ s : Bool, basis neg β ψ o j s *
        (normal e v * weight H o v * (pick s m n γ * returned neg W β ψ o a b t γ j)) := by
  by_cases hi : Along H o v
  case neg => simp [weight,hi]
  rw [mirror ha hi hg hw,mul_left_comm (pick _ _ _ _),resolved]
  simp only [basis,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  ring
set_option maxHeartbeats 600000 in
theorem weighted_row (ha : Applicable β q) (hw : Good 10 W) (he : 0 < e)
    (neg : Bool) (ψ : DirichletCharacter ℂ q) (o : Route q) (m n : ℕ) (a b t : ℝ) (v : ℕ) :
    weight H o v * weighted neg W β ψ e m n a b t v =
      ∑ j : Bool, ∑ s : Bool, basis neg β ψ o j s *
        row neg W j s (weight H o) e m n (tw β⁻¹ (rev ψ o))
          (moved ψ o H a) (moved ψ o H b) t v := by
  by_cases hv : v=0
  · simp [hv,weighted,normal,row_zero]
  have : NeZero v := ⟨hv⟩
  rw [weighted,Finset.mul_sum,Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun χ hχ => insert_mirror ha hχ hw neg ψ o e m n a b t),sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [read_row hw he (rev_right ψ o),Finset.mul_sum,Finset.mul_sum]
  rfl
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Assembly
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
def clean (v : ℕ) : ℂ := if v.Coprime base then 1 else 0
def localSum (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (e m n : ℕ) (a b t : ℝ) (v : ℕ) :=
  clean v * weighted neg W β ψ e m n a b t v
def subtotal (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (e m n : ℕ) (a b t : ℝ) :=
  ∑' v, localSum neg W β ψ e m n a b t v
def part (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (e m n : ℕ) (a b t : ℝ) (o : Route q) (j s : Bool) :=
  basis neg β ψ o j s * plane neg W j s (weight H o) e m n
    (tw β⁻¹ (rev ψ o)) (moved ψ o H a) (moved ψ o H b) t
set_option maxHeartbeats 600000 in
theorem assemble (ha : Applicable β q) (hw : Good 10 W) (he : 0 < e)
    (neg : Bool) (ψ : DirichletCharacter ℂ q) (m n : ℕ) (a b t : ℝ) :
    HasSum (localSum neg W β ψ e m n a b t)
      (∑ o : Route q, ∑ j : Bool, ∑ s : Bool, part neg W β ψ e m n a b t o j s) := by
  refine (hasSum_sum (s:=univ) fun o _ => hasSum_sum (s:=univ) fun j _ =>
    hasSum_sum (s:=univ) fun s _ =>
      ((switch (Λ:=Λ) hw he (pattern (H:=H) o).le
        (variable_right β⁻¹ (rev_right ψ o)).finite neg j s m n (moved ψ o H a)
          (moved ψ o H b) t).2.mul_left (basis neg β ψ o j s))).congr_fun ?_
  intro v
  simp only [← weighted_row ha hw he]
  rw [← Finset.sum_mul,localSum]
  by_cases hv : v=0
  · simp [weighted,normal,hv]
  rw [complete ha.allocation (Nat.pos_of_ne_zero hv),clean]
lemma sum_change {ι : Type} (S : Finset ι) {F G : ι → ℂ} {Z : ι → ℝ} {D : ℝ}
    (h : ∀ i ∈ S, ‖F i-E u*G i‖ ≤ Z i * D) :
    ‖(∑ i ∈ S, F i) - E u * (∑ i ∈ S, G i)‖ ≤ (∑ i ∈ S, Z i)*D := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum h)
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
structure Parameters (ε η σ : ℝ) : Prop where
  small : 0 < ε
  lower : 2*ε < η
  upper : η < 2
  right : 1/2 < σ-ε
  left : σ ≤ 1
lemma Parameters.nonneg (h : Parameters ε η σ) : 0 ≤ σ := by
  linarith [h.right,h.small]
def target (ε η σ : ℝ) (H e m n : ℕ) (a b t : ℝ) :=
  Real.exp (ε*(Real.log e+Real.log m+Real.log n)+η*t+σ*(6*Real.log H-a-b))
lemma route_comparison (hw : Good 11 W) (neg : Bool) (ψ : DirichletCharacter ℂ q)
    (u : ℝ) (hp : Parameters ε η σ) (o : Route q) (j s : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
    ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖part neg W β ψ e m n a b (t+u) o j s - E u * part neg W β ψ e m n a b t o j s‖ ≤
        C * target ε η σ H e m n a b t := by
  obtain ⟨C,hC,hc⟩ := Quadrature.comparison_uniform (Λ:=Λ) hw neg j (period q o.1) u
    hp.nonneg hp.left hp.small hp.lower hp.upper
  have hh : Comparison (Λ:=Λ) neg j W (period q o.1) u ε η σ C := hc
  have hg := Sampling.from_tiny (rev_spec ψ o).2.1 (rev_spec ψ o).1 hp.right
  refine ⟨‖scale o‖ * (C * (Sampling.size (σ-ε) (rev ψ o))^2) *
    Real.exp (σ*(2*offset ψ o)),by positivity,?_⟩
  intro H hH β e m n he hm hn a b t
  have h := compare_plane hw.lower hh he hm hn (pattern (H:=H) o)
    (variable_right β⁻¹ (rev_right ψ o)).zero (variable_right β⁻¹ (rev_right ψ o)).finite
    (known β⁻¹ hg) s (moved ψ o H a) (moved ψ o H b) t
  rw [part,part,mul_left_comm (E u),← mul_sub,norm_mul]
  have hb : ‖basis neg β ψ o j s‖ ≤ ‖scale o‖ := by
    rw [basis,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (phase_bound ..)
  have h' := pow_le_pow_left₀ (Sampling.size_nn _ _) (cheaper β⁻¹ hg) 2
  refine (mul_le_mul hb (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' hC) (Real.exp_pos _).le))
    (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  rw [← mul_assoc,target,mul_assoc _ (Real.exp _),← Real.exp_add]
  unfold height moved
  ring_nf
theorem uniform (hw : Good 11 W) (neg : Bool) (ψ : DirichletCharacter ℂ q)
    (u : ℝ) (hp : Parameters ε η σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
    Applicable β q → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖subtotal neg W β ψ e m n a b (t+u) - E u * subtotal neg W β ψ e m n a b t‖ ≤
        C * target ε η σ H e m n a b t := by
  choose C hC hc using route_comparison (Λ:=Λ) hw neg ψ u hp
  refine ⟨∑ o : Route q, ∑ j : Bool, ∑ s : Bool, C o j s,
    sum_nonneg fun o _ => sum_nonneg fun j _ => sum_nonneg fun s _ => hC o j s,?_⟩
  intro H hH β ha e m n he hm hn a b t
  have hh (t : ℝ) := (assemble (Λ:=Λ) ha hw.lower he neg ψ m n a b t).tsum_eq
  rw [subtotal,subtotal,hh,hh]
  exact sum_change _ fun o _ => sum_change _ fun j _ => sum_change _
    fun s _ => hc o j s H β e m n he hm hn a b t
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Trivial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
lemma clean_bound (v : ℕ) : ‖clean v‖ ≤ 1 := by
  unfold clean
  split <;> simp
lemma primitive_average [NeZero v] (he : 0 < e) (hC : 0 ≤ C)
    {g : DirichletCharacter ℂ v → ℂ} (h : ∀ χ ∈ primitive v, ‖g χ‖ ≤ C) :
    ‖normal e v * ∑ χ ∈ primitive v, g χ‖ ≤ C := by
  have hs := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ C h)
  rw [nsmul_eq_mul] at hs
  rw [normal,norm_mul,norm_div,norm_natCast,norm_natCast]
  apply (mul_le_mul_of_nonneg_left (hs.trans
    (mul_le_mul_of_nonneg_right Quadrature.count_primitive hC)) (by positivity :
      (0:ℝ) ≤ (e.totient:ℝ)/(↑(e*v).totient:ℝ))).trans
  rw [← mul_assoc]
  refine mul_le_of_le_one_left hC ?_
  rw [div_mul_eq_mul_div,div_le_iff₀
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mul_pos he (NeZero.pos v)))),one_mul]
  exact_mod_cast Nat.totient_super_multiplicative e v
theorem direct_bound (hw : Good 10 W) (neg : Bool) (ψ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
    ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ, ∀ v : ℕ,
      ‖localSum neg W β ψ e m n a b t v‖ ≤ C * Real.exp (8*t+a+b) * Weyl.fade 2 v := by
  obtain ⟨C,hC,h⟩ := Sampling.direct_price hw.fast neg
  refine ⟨C*(Sampling.size 1 (low ψ))^2,by positivity,?_⟩
  intro H hH β e m n he a b t v
  have hd := fade_nn 2 v
  by_cases hv : v=0
  · rw [localSum,weighted,normal,hv]
    simp [Weyl.fade]
    positivity
  have : NeZero v := ⟨hv⟩
  rw [localSum,norm_mul,weighted]
  refine (mul_le_of_le_one_left (norm_nonneg _) (clean_bound _)).trans
    (primitive_average he (by positivity) fun χ _ => ?_)
  rw [norm_mul]
  have hi := (variable_right (combine (χ,β)) (low_right ψ)).finite
  have hs := pow_le_pow_left₀ (Sampling.size_nn _ _) (cheaper (combine (χ,β)) (low_right ψ).finite) 2
  have hb := Sampling.two_cost (h (Real.log v-t)) hi hi (3*t+a) (3*t+b)
  rw [← sq] at hb
  refine (mul_le_of_le_one_left (norm_nonneg _) (pick_norm m n neg χ)).trans
    ((hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq ?_)
  rw [Weyl.fade,mul_assoc C,← Real.exp_add,mul_right_comm _ _ ((Sampling.size _ _)^2),
    mul_assoc _ (Real.exp _),← Real.exp_add]
  ring_nf
theorem trivial (hw : Good 10 W) (neg : Bool) (ψ : DirichletCharacter ℂ q) (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
    ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ,
      ‖subtotal neg W β ψ e m n a b (t+u) - E u * subtotal neg W β ψ e m n a b t‖ ≤
        C * Real.exp (8*t+a+b) := by
  obtain ⟨C,hC,h⟩ := direct_bound (Λ:=Λ) hw neg ψ
  have hh := fade_sum (by norm_num : (1:ℝ)<2)
  have hs : 0 ≤ ∑' v, Weyl.fade 2 v := tsum_nonneg (fun v => fade_nn 2 v)
  refine ⟨C * (∑' v, Weyl.fade 2 v) * (Real.exp (8*u)+Real.exp u),by positivity,?_⟩
  intro H hH β e m n he a b t
  have hb (t : ℝ) := tsum_of_norm_bounded (hh.hasSum.mul_left _)
    (h H β e m n he a b t)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,E_norm]
  refine (add_le_add (hb (t+u)) (mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le)).trans_eq ?_
  rw [show 8*(t+u)+a+b=8*u+(8*t+a+b) by ring,Real.exp_add]
  ring
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Marked
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
open Sampling (PP pairCost costAt corrected)
open Residual (twistCost smooth_ne)
variable {p : PP q}
def marked (θ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ v) (n : ℕ) :=
  if n.Coprime base then (θ n * χ n) * Sym.coeff 2 n else 0
lemma Split.marked_eq (hs : Split i δ θ β ψ) (χ : DirichletCharacter ℂ v) :
    marked θ χ = Adjoint.mark (combine (combine (χ,β),ψ)) (Adjoint.A data.k data.c) := by
  funext n
  by_cases hn : n.Coprime base
  · rw [marked,ite_eq_left hn,(hs.agrees n).resolve_right (not_not.mpr hn),
      Sym.coeff_clean 2 hn,Quartic.coeff_eq,Adjoint.mark,combine_nat,combine_nat,combine_nat]
    ring
  have ht : ¬ IsUnit (n : ZMod ((v*H)*q)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact fun hu => hn ((Paired.prime_to _).mp (hu.of_dvd_right (hs.alloc.extend v)))
  rw [marked,ite_eq_right hn,Adjoint.mark,MulChar.map_nonunit _ ht,mul_zero]
theorem marked_right (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (χ : DirichletCharacter ℂ v) :
    Right (marked θ χ) := by
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := split θ
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  rw [hs.marked_eq]
  exact attached_right _
def full (neg : Bool) (W : Test) (θ : DirichletCharacter ℂ M)
    (a b t : ℝ) (χ : DirichletCharacter ℂ v) :=
  two (marked θ χ) (marked θ χ) (3*t+a) (3*t+b) (complementary neg W (Real.log v-t))
def mainTerm (neg : Bool) (W : Test) (θ : DirichletCharacter ℂ M) (e m n : ℕ)
    (a b t : ℝ) (v : ℕ) := clean v * (normal e v *
      ∑ χ ∈ primitive v, pick neg m n χ * full neg W θ a b t χ)
lemma cost_shifted (χ : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (neg : Bool) (m n : ℕ) (p : PP q) :
    pick neg m n χ * pairCost (twistCost (combine (χ,β)) ψ) p =
      pairCost (twistCost β ψ) p * pick neg (m*p.1.val) (n*p.2.val) χ := by
  simp only [pairCost,twistCost,combine_nat,pick,color,Nat.cast_mul,map_mul]
  ring
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Fill
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
open Sampling (PP pairCost costAt corrected)
open Residual (twistCost smooth_ne)
variable {p : PP q}
def stitched (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (e m n : ℕ) (a b t : ℝ) (p : PP q) (v : ℕ) :=
  pairCost (twistCost β ψ) p * localSum neg W β ψ e (m*p.1.val) (n*p.2.val)
    (a-Real.log p.1.val) (b-Real.log p.2.val) t v
lemma restore_char [NeZero v] (hs : Split i δ θ β ψ) (hw : Good 10 W)
    (neg : Bool) (m n : ℕ) (a b t : ℝ) (χ : DirichletCharacter ℂ v) :
    HasSum (fun p : PP q => pairCost (twistCost β ψ) p *
      (pick neg (m*p.1.val) (n*p.2.val) χ *
        direct neg W β ψ (a-Real.log p.1.val) (b-Real.log p.2.val) t χ))
      (pick neg m n χ * full neg W θ a b t χ) := by
  have hr : Sampling.Restore (marked θ χ) (initial β ψ χ) (twistCost (combine (χ,β)) ψ) := by
    rw [hs.marked_eq,initial,← input_twist]
    exact Residual.direct _ _ data.form
  have h := Sampling.restore (Λ:=Λ) (marked_right θ χ) (variable_right _ (low_right ψ))
    (cost_right ψ _) hr hw neg (3*t+a) (3*t+b) (Real.log v-t)
  refine (h.mul_left (pick neg m n χ)).congr_fun ?_
  intro p
  simp only [Sampling.corrected,direct,initial,add_sub_assoc,← mul_assoc,cost_shifted]
theorem restore_row (hs : Split i δ θ β ψ) (hw : Good 10 W)
    (neg : Bool) (e m n : ℕ) (a b t : ℝ) (v : ℕ) :
    HasSum (fun p => stitched neg W β ψ e m n a b t p v)
      (mainTerm neg W θ e m n a b t v) := by
  by_cases hv : v = 0
  · simp [hv,stitched,localSum,weighted,normal,mainTerm]
  have : NeZero v := ⟨hv⟩
  have h := hasSum_sum (s:=primitive v) fun χ _ => restore_char hs hw neg m n a b t χ
  refine ((h.mul_left (normal e v)).mul_left (clean v)).congr_fun ?_
  intro p
  rw [stitched,localSum,weighted,← Finset.mul_sum]
  ring
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Stitch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
open Sampling (PP pairCost costAt corrected)
open Residual (twistCost smooth_ne)
variable {p : PP q}
def spanLog (p : PP q) : ℝ := Real.log p.1.val + Real.log p.2.val
lemma price_bound (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q) (p : PP q) :
    ‖pairCost (twistCost β ψ) p‖ ≤ Real.exp (-spanLog p / 2) := by
  rw [pairCost,norm_mul,norm_conj]
  refine (mul_le_mul (cost_right ψ β p.1) (cost_right ψ β p.2) (norm_nonneg _)
    (fade_nn _ _)).trans_eq ?_
  rw [Weyl.fade,Weyl.fade,← Real.exp_add,spanLog]
  ring_nf
lemma cost_log (σ : ℝ) (p : PP q) :
    costAt σ p = Real.exp (-σ * spanLog p) := by
  rw [costAt,Weyl.fade,Weyl.fade,← Real.exp_add,spanLog,mul_add]
theorem stitched_summary (hw : Good 10 W) (neg : Bool) (ψ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
    ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ, ∀ (p : PP q) (v : ℕ),
      ‖stitched neg W β ψ e m n a b t p v‖ ≤
        C * Real.exp (8*t+a+b) * (costAt (3/2) p * Weyl.fade 2 v) := by
  obtain ⟨C,hC,h⟩ := direct_bound (Λ:=Λ) hw neg ψ
  refine ⟨C,hC,fun H hH β e m n he a b t p v => ?_⟩
  rw [stitched,norm_mul]
  refine (mul_le_mul (price_bound ..) (h H β e _ _ he _ _ t v) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [cost_log,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm _ C,
    mul_assoc C,← Real.exp_add,mul_assoc C (Real.exp _) (Real.exp _),← Real.exp_add]
  unfold spanLog
  ring_nf
lemma stitched_sum (hw : Good 10 W) (neg : Bool) (ψ : DirichletCharacter ℂ q)
    (β : DirichletCharacter ℂ H) (he : 0 < e) (m n : ℕ) (a b t : ℝ) :
    Summable (Function.uncurry (stitched neg W β ψ e m n a b t)) := by
  obtain ⟨C,_,h⟩ := stitched_summary (Λ:=Λ) hw neg ψ
  have hp := (Sampling.costAt_sum q (by norm_num : (0:ℝ)<3/2)).mul_of_nonneg
    (fade_sum (by norm_num : (1:ℝ)<2)) (Sampling.costAt_nn _) (fade_nn _)
  exact Summable.of_norm_bounded (hp.mul_left (C * Real.exp (8*t+a+b)))
    (fun p => h H β e m n he a b t p.1 p.2)
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Tally
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
open Sampling (PP pairCost costAt corrected)
open Residual (twistCost smooth_ne)
variable {p : PP q}
def piece (neg : Bool) (W : Test) (β : DirichletCharacter ℂ H)
    (ψ : DirichletCharacter ℂ q) (e m n : ℕ) (a b t : ℝ) (p : PP q) :=
  pairCost (twistCost β ψ) p * subtotal neg W β ψ e (m*p.1.val) (n*p.2.val)
    (a-Real.log p.1.val) (b-Real.log p.2.val) t
def tally (neg : Bool) (W : Test) (θ : DirichletCharacter ℂ M) (e m n : ℕ)
    (a b t : ℝ) := ∑' v, mainTerm neg W θ e m n a b t v
theorem tally_sum (hs : Split i δ θ β ψ) (hw : Good 10 W) (he : 0 < e)
    (neg : Bool) (m n : ℕ) (a b t : ℝ) :
    Summable (mainTerm neg W θ e m n a b t) ∧
    HasSum (piece neg W β ψ e m n a b t) (tally neg W θ e m n a b t) := by
  have hf := stitched_sum (Λ:=Λ) hw neg ψ β he m n a b t
  have hh := ((Equiv.prodComm ℕ (PP q)).hasSum_iff.mpr hf.hasSum).prod_fiberwise
    (restore_row hs hw neg e m n a b t)
  refine ⟨hh.summable,?_⟩
  rw [tally,hh.tsum_eq]
  apply hf.hasSum.prod_fiberwise
  intro p
  rw [piece,subtotal,← tsum_mul_left]
  exact (hf.prod_factor p).hasSum
def dualExp (H e m n : ℕ) (a b t : ℝ) :=
  1/1000000*(Real.log e+Real.log m+Real.log n)+101/2997*t+5001/10000*(6*Real.log H-a-b)
def boundExp (H e m n : ℕ) (a b t : ℝ) :=
  (999*dualExp H e m n a b t+(8*t+a+b))/1000
lemma join_estimates {x y A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : D ≤ A*Real.exp x) (hy : D ≤ B*Real.exp y) :
    D ≤ (A+B) * Real.exp ((999*x+y)/1000) := by
  rcases le_total x y with h|h
  · exact hx.trans (mul_le_mul (le_add_of_nonneg_right hB) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (add_nonneg hA hB))
  exact hy.trans (mul_le_mul (le_add_of_nonneg_left hA) (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (add_nonneg hA hB))
lemma combine_exponents (hm : 0 < m) (hn : 0 < n) (p : PP q) (H e : ℕ) (a b t : ℝ) :
    Real.exp (-spanLog p/2) *
      Real.exp (boundExp H e (m*p.1.val) (n*p.2.val) (a-Real.log p.1.val)
        (b-Real.log p.2.val) t) ≤
      Real.exp (boundExp H e m n a b t) * costAt (1/1000) p := by
  rw [cost_log,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [spanLog,boundExp,dualExp,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr (smooth_ne p.1)),
    Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr (smooth_ne p.2))]
  have hp (i : Residual.Smooth q) := Real.log_nonneg
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (smooth_ne i)))
  linarith [hp p.1,hp p.2]
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
open Sampling (PP pairCost costAt corrected)
open Residual (twistCost smooth_ne)
variable {p : PP q}
theorem shift (hw : Good 11 W) (neg : Bool) (ψ : DirichletCharacter ℂ q) (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
      ∀ (i : PartLevel) (δ : Divisor) (θ : DirichletCharacter ℂ (Paired.modulus i δ)),
      Split i δ θ β ψ → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖tally neg W θ e m n a b (t+u) - E u * tally neg W θ e m n a b t‖ ≤
        C * Real.exp (boundExp H e m n a b t) := by
  have hp : Parameters (1/1000000) (101/2997) (5001/10000) := by constructor <;> norm_num
  obtain ⟨A,hA,ha⟩ := uniform (Λ:=Λ) hw neg ψ u hp
  obtain ⟨B,hB,hb⟩ := trivial (Λ:=Λ) hw.lower neg ψ u
  have hs := (Sampling.costAt_sum q (by norm_num : (0:ℝ)<1/1000)).hasSum
  have hn : 0 ≤ ∑' p : PP q, costAt (1/1000) p := tsum_nonneg (Sampling.costAt_nn _)
  refine ⟨(A+B)*(∑' p : PP q, costAt (1/1000) p),by positivity,?_⟩
  intro H hH β i δ θ h e m n he hm hn a b t
  have hh (t : ℝ) := (tally_sum h hw.lower he neg m n a b t).2
  rw [← (hh (t+u)).tsum_eq,← (hh t).tsum_eq,← tsum_mul_left,
    ← (hh (t+u)).summable.tsum_sub ((hh t).summable.mul_left _),mul_right_comm (A+B)]
  apply tsum_of_norm_bounded (hs.mul_left _)
  intro p
  have hx := join_estimates (x:=dualExp H e (m*p.1.val) (n*p.2.val)
      (a-Real.log p.1.val) (b-Real.log p.2.val) t) hA hB
    (ha H β h.applies e _ _ he (mul_pos hm (Nat.pos_of_ne_zero (smooth_ne p.1)))
      (mul_pos hn (Nat.pos_of_ne_zero (smooth_ne p.2))) (a-Real.log p.1.val)
        (b-Real.log p.2.val) t)
    (hb H β e _ _ he _ _ t)
  rw [piece,piece,mul_left_comm (E u),← mul_sub,norm_mul]
  refine (mul_le_mul (price_bound ..) hx (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (A+B)]
  exact mul_le_mul_of_nonneg_left (combine_exponents hm hn p H e a b t) (add_nonneg hA hB)
end GLPrime.Eisen.Higher.Ramified
end
end

-- Ramified.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Ramified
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
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
variable [NeZero q] [NeZero H]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm)
open Sampling (two)
variable {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {W : Test} {neg : Bool} {γ : DirichletCharacter ℂ v} {o : Route q}
open Quadrature (orbitWeight Limited Pattern limited total)
open Sampling (massAt tariff tariff_sum summand two_sum)
variable {w : ℕ → ℂ} {g : Seq} {j₀ sg : Bool}
open Sampling (PP pairCost costAt corrected)
open Residual (twistCost smooth_ne)
variable {p : PP q}
lemma bound_mono {J : ℕ} (h : 0 < H) (hj : H ≤ J) (e m n : ℕ) (a b t : ℝ) :
    boundExp H e m n a b t ≤ boundExp J e m n a b t := by
  have ht := Real.log_le_log (by positivity : (0:ℝ)<H) (Nat.cast_le.mpr hj)
  unfold boundExp dualExp
  linarith
abbrev Small := Σ d : Divisor, DirichletCharacter ℂ d.val
lemma for_small (hw : Good 11 W) (neg : Bool) (u : ℝ) (s : Small) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : DirichletCharacter ℂ H,
      ∀ (i : PartLevel) (δ : Divisor) (θ : DirichletCharacter ℂ (Paired.modulus i δ)),
      Split i δ θ β s.2 → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖tally neg W θ e m n a b (t+u) - E u * tally neg W θ e m n a b t‖ ≤
        C * Real.exp (boundExp H e m n a b t) := by
  have : NeZero s.1.val := ⟨(Nat.pos_of_mem_divisors s.1.property).ne'⟩
  exact shift hw neg s.2 u
theorem estimate (hw : Good 11 W) (neg : Bool) (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : PartLevel) (δ : Divisor)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)),
    ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖tally neg W θ e m n a b (t+u) - E u * tally neg W θ e m n a b t‖ ≤
        C * Real.exp (boundExp (i.val*level) e m n a b t) := by
  choose C hC hc using for_small (Λ:=Λ) hw neg u
  refine ⟨∑ s : Small, C s,sum_nonneg (fun s _ => hC s),?_⟩
  intro i δ θ e m n he hm hn a b t
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := split θ
  have : NeZero H := ⟨hH.ne'⟩
  let s : Small := ⟨⟨q,Nat.mem_divisors.mpr ⟨hs.alloc.small,NeZero.ne _⟩⟩,ψ⟩
  have hd := hs.divides.trans (Nat.mul_dvd_mul (dvd_refl i.val)
    (Nat.dvd_of_mem_divisors δ.property))
  have hp : 0 < i.val*level := mul_pos (Nat.pos_of_ne_zero (smooth_ne i)) (NeZero.pos _)
  exact (hc s H β i δ θ hs e m n he hm hn a b t).trans
    (mul_le_mul (single_le_sum (f:=C) (fun s _ => hC s) (mem_univ s))
      (Real.exp_le_exp.mpr (bound_mono hH (Nat.le_of_dvd hp hd) e m n a b t))
      (Real.exp_pos _).le (sum_nonneg (fun s _ => hC s)))
theorem summable (hw : Good 10 W) (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (he : 0 < e) (m n : ℕ) (a b t : ℝ) :
    Summable (mainTerm neg W θ e m n a b t) := by
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := split θ
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  exact (tally_sum hs hw he neg m n a b t).1
end GLPrime.Eisen.Higher.Ramified
end
end

-- Projection.Mask
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
def mask (θ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  if n.Coprime base then θ n else 0
lemma mask_mul (θ : DirichletCharacter ℂ M) (m n : ℕ) :
    mask θ (m*n) = mask θ m * mask θ n := by
  simp only [mask,Nat.coprime_mul_iff_left,Nat.cast_mul,map_mul]
  split_ifs <;> simp_all
lemma mask_norm [NeZero M] (θ : DirichletCharacter ℂ M) (n : ℕ) :
    ‖mask θ n‖ ≤ 1 := by
  unfold mask
  split
  · exact θ.norm_le_one _
  simp
lemma mask_pure (θ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ v) (n : ℕ) :
    mask θ n * Voronoi.pure χ n = marked θ χ n := by
  unfold mask Voronoi.pure marked
  split <;> simp [mul_assoc]
def vector (θ : DirichletCharacter ℂ M) (K : ℕ) (x t : ℝ) (r : ℕ) :=
  ∑' n, mask θ n * (atom K n r * sample (fun _ => 1) x t n)
lemma vector_sum [NeZero M] (θ : DirichletCharacter ℂ M) {r : ℕ} (hr : r < K) (x t : ℝ) :
    HasSum (fun n => mask θ n * (atom K n r * sample (fun _ => 1) x t n))
      (vector θ K x t r) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded (test_sum one_strip hr x t).norm
    fun n => by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (mask_norm ..)
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
def scalar (θ : DirichletCharacter ℂ M) (d e l m : ℕ) :=
  (d:ℂ) * (↑(e/m):ℂ) * mu l * mu m * A (d/l) (e/m) *
    Smoothed.raw (dilation d e l m) * mask θ (dilation d e l m)
def packetAt (θ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ v)
    (d e l m : ℕ) (x t : ℝ) :=
  scalar θ d e l m * (χ l * χ⁻¹ m) *
    sumAt (fun _ => 1) (marked θ χ) (x-Real.log (dilation d e l m)) t
set_option maxHeartbeats 500000 in
theorem packet_sum (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (χ : DirichletCharacter ℂ v) (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) (x t : ℝ) :
    HasSum (fun N => piece χ d e l m N * (mask θ N * sample (fun _ => 1) x t N))
      (packetAt θ χ d e l m x t) := by
  let z := dilation d e l m
  have hz : 0 < z := dilation_pos hl hm
  have hin : Function.Injective (fun n => z*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hz he
  have hr := marked_right θ χ
  have h := (sumAt_summable one_strip hr.zero hr.sum (x-Real.log z) t).hasSum
  apply (hin.hasSum_iff (f:=fun N => piece χ d e l m N * (mask θ N * sample (fun _ => 1) x t N))
    (fun n hn => ?_)).mp
  · apply (h.mul_left (scalar θ d e l m * (χ l * χ⁻¹ m))).congr_fun
    intro n
    by_cases hn : n = 0
    · simp [hn,piece,Voronoi.pure,hr.zero]
    rw [Function.comp_apply,piece,ite_eq_left (dvd_mul_right z n),Nat.mul_div_cancel_left _ hz,
      Quartic.sample_mul hz (Nat.pos_of_ne_zero hn),mask_mul,← mask_pure]
    unfold scalar factor
    dsimp [z]
    ring
  have hz' : ¬ z ∣ n := fun ⟨a,ha⟩ => hn ⟨a,ha.symm⟩
  simp [piece,show ¬dilation d e l m ∣ n from hz']
end GLPrime.Eisen.Higher.Projection
end
end

end Ogp01AnglesTypicalProof

import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook015Poisson
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book016Orbit, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Orbit.Classes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
open Assigned
def reps (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.exists_mk0_eq_and_isCoprime g⁻¹ hF).choose
lemma reps_class (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (reps hF g) = g⁻¹ :=
  (ClassGroup.exists_mk0_eq_and_isCoprime g⁻¹ hF).choose_spec.1
lemma reps_coprime (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) :
    IsCoprime (reps hF g).val F :=
  (ClassGroup.exists_mk0_eq_and_isCoprime g⁻¹ hF).choose_spec.2
def classOf (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : I ≠ 0 then ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ else 1
lemma assigned_class (hF : F ≠ 0) (hI : I ≠ 0) (g : ClassGroup (𝓞 K)) :
    (∃ x : (reps hF g).val, Assigned.ideal x = I) ↔ g = classOf I := by
  let a := reps hF g
  let b : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  have ha := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  have h : ClassGroup.mk0 (a*b) = 1 ↔ g = classOf I := by
    rw [map_mul,reps_class hF g,inv_mul_eq_one,classOf,dite_eq_left hI]
  rw [← h,ClassGroup.mk0_eq_one_iff (a*b).property]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨x.val,((Assigned.eq_iff ha x).mp hx).symm⟩⟩
  rintro ⟨⟨x,hx⟩⟩
  change a.val * I = Ideal.span {x} at hx
  have hm : x ∈ a.val := Ideal.dvd_span_singleton.mp (by rw [← hx]; exact dvd_mul_right _ _)
  exact ⟨⟨x,hm⟩,(Assigned.eq_iff ha _).mpr hx.symm⟩
namespace Ray
variable (r : Ray F e l)
def finitePart (A : Ideal (𝓞 K)) (x : A) := r.localPart (Ideal.Quotient.mk F x)
lemma finite_le (hF : F ≠ 0) (A : Ideal (𝓞 K)) (x : A) :
    ‖r.finitePart A x‖ ≤ 1 := by
  rw [finitePart]
  by_cases h : IsUnit (Ideal.Quotient.mk F x)
  · have ht := congrArg norm (local_pow hF r.localPart h)
    rw [norm_pow,norm_one] at ht
    exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) zero_le_one (phi_pos hF).ne').mp
      (ht.trans (one_pow _).symm))
  rw [MulChar.map_nonunit _ h,norm_zero];exact zero_le_one
lemma harmonic_eq (x : A) :
    harmonic e l (r.finitePart A) x = r.value A * r.value (Assigned.ideal x) := by
  rw [Assigned.harmonic,finitePart,← r.principal,Assigned.spec,map_mul]
lemma fiber_zero (_hA : A ≠ 0) : byFiber Assigned.ideal (harmonic e l (r.finitePart A)) 0 = 0 := by
  apply Assigned.all_zero
  intro x
  rw [harmonic_eq,x.property,r.at_zero,mul_zero]
lemma packet [Fintype (𝓞 K)ˣ] (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) (I : Ideal (𝓞 K)) :
    byFiber Assigned.ideal (harmonic e l (r.finitePart (reps hF g).val)) I =
      if g = classOf I then Nat.card (𝓞 K)ˣ * r.value (reps hF g).val * r.value I else 0 := by
  have ha := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF g).property
  by_cases hi : I = 0
  · rw [hi,r.fiber_zero ha,r.at_zero,mul_zero,ite_self]
  split
  next h =>
    obtain ⟨x,hx⟩ := (assigned_class hF hi g).mpr h
    rw [Assigned.fiber_sum ha hx hi,Nat.card_eq_fintype_card]
    simp only [harmonic_eq,times_unit ha,hx,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  next h =>
    exact Assigned.fiber_empty (mt (assigned_class hF hi g).mp h) _
end Ray
end GLPrime.Registry
end
end

-- Orbit.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
lemma sum_series_linear [Fintype ι] (v : ι → ℂ) {c : ι → ℕ → ℂ} (hc : ∀ i, Fourier (c i))
    (hz : 0 < z.im) :
    series (fun n => ∑ i, v i*c i n) z = ∑ i, v i * series (c i) z := by
  simp only [series,← tsum_mul_left]
  rw [sum_series (g:=fun i n => v i * term (c i) z n)
    (fun i => (hc i _ hz).mul_left (v i))]
  refine tsum_congr fun n => ?_
  simp only [term,sum_mul,mul_assoc]
namespace Ray
variable (r : Ray F e l)
include O in
lemma bounds (hF : F ≠ 0) : PlaneBound K l (weightSum r.value) := by
  refine ⟨1,one_pos,fun n => ?_⟩
  rw [one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (n:ℝ)^((l:ℝ)/2)) fun I hi => ?_).trans (by simp))
  by_cases h : r.value I = 0
  · rw [h,norm_zero];positivity
  apply le_of_eq
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [norm_sq O r hF h,fiber_mem.mp hi,half_power]
def partCoeff (hF : F ≠ 0) (v : ClassGroup (𝓞 K)) :=
  Assigned.coeff (Assigned.harmonic e l (r.finitePart (reps hF v).val))
def partScale (hF : F ≠ 0) (v : ClassGroup (𝓞 K)) :=
  ((Nat.card (𝓞 K)ˣ:ℂ) * r.value (reps hF v).val)⁻¹
include O in
lemma partition (hF : F ≠ 0) :
    weightSum r.value = fun n => ∑ v, r.partScale hF v * r.partCoeff hF v n := by
  have := O.units_finite
  let _ := Fintype.ofFinite (𝓞 K)ˣ
  funext n
  simp only [weightSum,partCoeff,Assigned.coeff,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [r.packet,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have hn : (Nat.card (𝓞 K)ˣ:ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=(𝓞 K)ˣ)).ne'
  have hr : r.value (reps hF (classOf I)).val ≠ 0 := (r.support _).mpr
    ⟨mem_nonZeroDivisors_iff_ne_zero.mp (reps hF _).property,reps_coprime _ _⟩
  rw [partScale,inv_mul_cancel_left₀ (mul_ne_zero hn hr)]
lemma split_series [NeZero M] (he : O.Oriented e) (hF : F ≠ 0) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hz : 0 < z.im) :
    series (weightSum r.value) (z/M) =
      ∑ v, r.partScale hF v * Assigned.mix e M l (r.finitePart (reps hF v).val) z := by
  have hv (v : ClassGroup (𝓞 K)) := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF v).property
  have hm : 0 < (z/(M:ℂ)).im := by
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
    have := NeZero.pos M
    positivity
  have hc (v : ClassGroup (𝓞 K)) : Fourier (r.partCoeff hF v) :=
    PlaneBound.fourier O (Assigned.growth O (hv _) e hl (r.finite_le hF _)) hψ hs ho
  rw [r.partition O hF,sum_series_linear _ hc hm]
  refine sum_congr rfl fun v _ => ?_
  rw [Assigned.mix_eq O he (hv _) (r.finite_le hF _) _ hz]
  rfl
end Ray
end GLPrime.Registry
end
end

-- Orbit.Cells
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
variable [NeZero M] {f : 𝓞 K} {U : Ideal (𝓞 K)} {x y w : A}
namespace Cells
omit [NeZero M] in
lemma agree (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (h : reduce U x = reduce U y)
    (e : 𝓞 K →+* ℂ) (M l : ℕ) (z : ℂ) :
    cell e M l f x z = cell e M l f y z := by
  obtain ⟨t,rfl⟩ := (same hc hf x y).mp h
  rw [cell,cell,← (Equiv.addLeft t).tsum_eq (fun u => atom e M l z (y+f • u))]
  refine tsum_congr fun u => ?_
  rw [show (Equiv.addLeft t) u = t+u from rfl,smul_add,add_assoc]
lemma decompose [Fintype (𝓞 K ⧸ U)] (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hu : ∀ x y : A, reduce U x = reduce U y → g x = g y)
    (l : ℕ) (hz : 0 < z.im) :
    Assigned.mix e M l g z = ∑ i : 𝓞 K ⧸ U, g (lift hc i) * cell e M l f (lift hc i) z := by
  rw [Assigned.mix,Cells.sum hc hf hn (Assigned.mix_summable O he hA hg l hz)]
  refine sum_congr rfl fun i _ => ?_
  rw [cell,← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [hu _ (lift hc i) (reduce_shift hf _ y)]
def indicator (U : Ideal (𝓞 K)) (w x : A) : ℂ := if reduce U x = reduce U w then 1 else 0
omit [NeZero M] [NumberField K] in
lemma indicator_le (U : Ideal (𝓞 K)) (w x : A) : ‖indicator U w x‖ ≤ 1 := by
  unfold indicator;split <;> simp
lemma single [Fintype (𝓞 K ⧸ U)] (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0) (w : A)
    (l : ℕ) (hz : 0 < z.im) :
    Assigned.mix e M l (indicator U w) z = cell e M l f w z := by
  rw [decompose O he hA hc hf hn (indicator_le U w)
    (fun x y h => by simp only [indicator,h]) _ hz]
  simp only [indicator,reduce_lift,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact agree hc hf (reduce_lift hc _) _ _ _ _
lemma expansion (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0)
    (w : A) (hl : 0 < l) :
    ∃ c : ℕ → ℂ, PlaneBound K l c ∧
      ∀ z : ℂ, 0 < z.im → cell e M l f w z = series c (z/M) := by
  have : U ≠ 0 := by simp [hf,hn]
  have : Finite (𝓞 K ⧸ U) := Ideal.finiteQuotientOfFreeOfNeBot _ this
  let _ := Fintype.ofFinite (𝓞 K ⧸ U)
  refine ⟨_,Assigned.growth O hA e hl (indicator_le U w),fun z hz => ?_⟩
  rw [← single O he hA hc hf hn w _ hz,Assigned.mix_eq O he hA (indicator_le U w) _ hz]
end Cells
end GLPrime.Registry
end
end

-- Orbit.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
variable [NeZero M] {f : 𝓞 K} {U : Ideal (𝓞 K)} {x y w : A}
variable {a b c d : ℤ} (r : Ray (O.modIdeal M) e l)
omit [NeZero M] in
lemma inverse_mod (hγ : a*d-b*c=1) (hc : (M:ℤ) ∣ c) : (a:ZMod M)*d=1 := by
  have hh := congrArg (Int.cast (R:=ZMod M)) hγ
  push_cast at hh
  rwa [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc,mul_zero,sub_zero] at hh
omit [NeZero N] in
lemma OrderData.inverse_mod (h : N ∣ M) (hγ : a*d-b*c=1) (hc : (M:ℤ) ∣ c) :
    (a:𝓞 K ⧸ O.modIdeal M)*d=1 := by
  simpa using congrArg (O.reduce h) (GLPrime.Registry.inverse_mod hγ hc)
namespace Ray
omit [NeZero N] in
lemma central_int (h : N ∣ M) (d : ℤ) :
    central O r h d = r.localPart (d:𝓞 K ⧸ O.modIdeal M) := by
  change r.localPart (O.reduce h (d:ZMod M)) = _
  rw [map_intCast]
variable [Fintype (𝓞 K ⧸ O.modIdeal M)]
lemma sums (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (ht : IsCoprime A (O.modIdeal M)) (hz : 0 < z.im) :
    Assigned.mix e M l (r.finitePart A) z =
      ∑ i, r.localPart i * cell e M l (O.scalar M) (Cells.lift ht i) z := by
  rw [Cells.decompose O he hA ht (O.mod_principal M) (O.scalar_ne h)
    (r.finite_le (O.mod_ne (NeZero.pos M) h) _) (fun _ _ h => congrArg r.localPart h) _ hz]
  refine sum_congr rfl fun u _ => ?_
  rw [finitePart,show Ideal.Quotient.mk _ ↑(Cells.lift ht u) = u from Cells.reduce_lift ht _]
lemma reindex (h : N ∣ M) (ht : IsCoprime A (O.modIdeal M))
    (hγ : a*d-b*c=1) (hc : (M:ℤ) ∣ c) (z : ℂ) :
    (∑ i, r.localPart i * cell e M l (O.scalar M) (a • Cells.lift ht i) z) =
    central O r h d * ∑ i, r.localPart i * cell e M l (O.scalar M) (Cells.lift ht i) z := by
  have hh := O.inverse_mod h hγ hc
  let u : (𝓞 K ⧸ O.modIdeal M)ˣ := ⟨a,d,hh,(mul_comm _ _).trans hh⟩
  rw [mul_sum]
  refine Fintype.sum_equiv u.mulLeft _ _ fun i => ?_
  have he : Cells.reduce (O.modIdeal M) (a • Cells.lift ht i) =
      Cells.reduce (O.modIdeal M) (Cells.lift ht (u.mulLeft i)) := by
    rw [Cells.reduce_lift]
    have hp : Ideal.Quotient.mk _ ↑(Cells.lift ht i) = i := Cells.reduce_lift ht _
    simp only [Cells.reduce,Submodule.coe_smul_of_tower,zsmul_eq_mul,map_mul,map_intCast,hp]
    rfl
  rw [Cells.agree ht (O.mod_principal M) he,central_int,← mul_assoc,← map_mul,
    show (d:𝓞 K ⧸ O.modIdeal M)*u.mulLeft i = i by
      change (d:𝓞 K ⧸ O.modIdeal M)*(a*i) = i
      rw [← mul_assoc,mul_comm (d:𝓞 K ⧸ O.modIdeal M),hh,one_mul]]
lemma mix_law (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (ht : IsCoprime A (O.modIdeal M)) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hγ : a*d-b*c=1) (hb : (M:ℤ) ∣ b) (hc : (M:ℤ) ∣ c) (hz : 0 < z.im) :
    Assigned.mix e M l (r.finitePart A) ((a*z+b)/(c*z+d)) =
      ψ d * central O r h d * (c*z+d)^(l+1) * Assigned.mix e M l (r.finitePart A) z := by
  rw [sums O r he hA h ht (DM.raw_pos hγ hz),sums O r he hA h ht hz]
  simp_rw [cell_law O he hA h hψ hs ho hγ hb hc _ _ hz,
    mul_left_comm (r.localPart _) (_ * _ ^ _),← mul_sum]
  rw [reindex O r h ht hγ hc]
  ring
end Ray
end GLPrime.Registry
end
end

-- Orbit.Rule
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
variable [NeZero M] {f : 𝓞 K} {U : Ideal (𝓞 K)} {x y w : A}
variable {a b c d : ℤ} (r : Ray (O.modIdeal M) e l)
namespace Ray
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
include he hl hψ hs ho
theorem scaled_rule (hγ : a*d-b*c=1) (hb : (M:ℤ) ∣ b) (hc : (M:ℤ) ∣ c) (hz : 0 < z.im) :
    series (weightSum r.value) (((a*z+b)/(c*z+d))/M) =
      neb O r ψ h d * (c*z+d)^(l+1) * series (weightSum r.value) (z/M) := by
  have hF := O.mod_ne (NeZero.pos M) h
  have : Finite (𝓞 K ⧸ O.modIdeal M) := Ideal.finiteQuotientOfFreeOfNeBot _ hF
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.modIdeal M)
  have hd : IsCoprime d (M:ℤ) := (coprime_lower hγ).of_isCoprime_of_dvd_right hc
  rw [split_series O r he hF hl hψ hs ho (DM.raw_pos hγ hz),split_series O r he hF hl hψ hs ho hz,
    neb,MulChar.mul_apply,DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h hd,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hA := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF v).property
  rw [mix_law O r he hA h (reps_coprime hF v) hψ hs ho hγ hb hc hz]
  ring
def squareChar (ψ : DirichletCharacter ℂ N) (h : N ∣ M) : DirichletCharacter ℂ (M^2) :=
  (neb O r ψ h).changeLevel (dvd_pow_self _ (by decide))
include h in
theorem rule : DM.Rule (M^2) (l+1) (DM.neb (squareChar O r ψ h)) (series (weightSum r.value)) := by
  intro a b c d hγ hc z hz
  have hd := (coprime_lower hγ).of_isCoprime_of_dvd_right hc
  rw [DM.neb,squareChar,DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hd]
  obtain ⟨u,rfl⟩ := hc
  rw [Nat.cast_pow,sq] at hγ ⊢
  have ht : a*d - ((M:ℤ)*b)*((M:ℤ)*u) = 1 := by linear_combination hγ
  have hh := scaled_rule O r he h hl hψ hs ho ht (dvd_mul_right _ _) (dvd_mul_right _ _)
    (DM.dil_pos M hz)
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  push_cast at hh ⊢
  rw [mul_div_cancel_left₀ _ hm,
    show (M:ℂ)*u*(M*z)+d = (M:ℂ)*M*u*z+d by ring,
    show (a:ℂ)*(M*z)+M*b = M*(a*z+b) by ring,
    mul_div_assoc, mul_div_cancel_left₀ _ hm] at hh
  exact hh
end Ray
end GLPrime.Registry
end
end

-- Orbit.Stable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open ModularGroup (S T)
def Stable (V : Submodule ℂ (ℍ → ℂ)) (k : ℤ) (g : DM.SL) :=
  ∀ f : ℍ → ℂ, f ∈ V → f ∣[k] g ∈ V
namespace Stable
variable {V : Submodule ℂ (ℍ → ℂ)} {k : ℤ}
lemma span {U : ι → ℍ → ℂ} (h : ∀ i, U i ∣[k] A ∈ Submodule.span ℂ (Set.range U)) :
    Stable (Submodule.span ℂ (Set.range U)) k A := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact h i
  | zero => rw [SlashAction.zero_slash];exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [SlashAction.add_slash];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [SL_smul_slash];exact Submodule.smul_mem _ a hx
lemma mul (h : Stable V k A) (h' : Stable V k B) : Stable V k (A*B) := by
  intro f hf
  rw [SlashAction.slash_mul]
  exact h' _ (h _ hf)
lemma all (hs : Stable V k S) (ht : ∀ j : ℤ, Stable V k (DM.trans j)) (A : DM.SL) :
    Stable V k A := by
  suffices ∀ g ∈ Subgroup.closure ({S,T} : Set DM.SL), Stable V k g ∧ Stable V k g⁻¹ from
    (this A (by rw [SpecialLinearGroup.SL2Z_generators];exact Subgroup.mem_top _)).1
  intro g hg
  induction hg using Subgroup.closure_induction with
  | one =>
    have h : Stable V k 1 := by intro f hf;rwa [SlashAction.slash_one]
    exact ⟨h,by simpa using h⟩
  | mem g hg =>
    rcases (show g = S ∨ g = T by simpa using hg) with rfl|rfl
    · refine ⟨hs,?_⟩
      rw [show S⁻¹ = S*S*S by decide]
      exact (hs.mul hs).mul hs
    exact ⟨by simpa [DM.trans] using ht 1,by simpa [DM.trans] using ht (-1)⟩
  | mul g h _ _ ig ih => exact ⟨ig.1.mul ih.1,by rw [mul_inv_rev];exact ih.2.mul ig.2⟩
  | inv g _ ig => exact ⟨ig.2,by rw [inv_inv];exact ig.1⟩
end Stable
end GLPrime.Registry
end
end

-- Orbit.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
def piece (e : 𝓞 K →+* ℂ) (M l : ℕ) (u : 𝓞 K) (w : A) (τ : ℍ) :=
  cell e M l u w τ
def pieces (A : Ideal (𝓞 K)) (e : 𝓞 K →+* ℂ) (M l : ℕ) (u : 𝓞 K) :=
  Submodule.span ℂ (Set.range (piece (A:=A) e M l u))
lemma piece_mem (w : A) : piece e M l u w ∈ pieces A e M l u :=
  Submodule.subset_span ⟨w,rfl⟩
lemma mix_mem [Fintype (𝓞 K ⧸ F)] (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A F) (hf : F = Ideal.span {u}) (hn : u ≠ 0)
    {g : A → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hu : ∀ x y : A, Cells.reduce F x = Cells.reduce F y → g x = g y) (l : ℕ) :
    (fun τ : ℍ => Assigned.mix e M l g τ) ∈ pieces A e M l u := by
  have hh : (fun τ : ℍ => Assigned.mix e M l g τ) =
      ∑ i : 𝓞 K ⧸ F, g (Cells.lift hc i) • piece e M l u (Cells.lift hc i) := by
    funext τ
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,piece]
    exact Cells.decompose O he hA hc hf hn hg hu l τ.im_pos
  rw [hh]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (piece_mem _)
lemma atom_period (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (w x : A) (j : ℤ) (l : ℕ) (z : ℂ) :
    atom e M l (j+z) (w+O.scalar M • x) =
      Heat.wave ((j:ℂ)*quad w/M)*atom e M l z (w+O.scalar M • x) := by
  have hd : (M:ℤ) ∣ j*quad (w+O.scalar M • x)-j*quad w := by
    rw [← mul_sub];exact dvd_mul_of_dvd_right (O.quad_period w x he hA h) _
  have ht := wave_congr hd
  simp only [Int.cast_mul,Int.cast_natCast] at ht
  rw [atom,mul_add,add_div,wave_add,mul_comm _ (j:ℂ),ht,atom,mul_left_comm]
lemma piece_trans (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (w : A) (l : ℕ) (j : ℤ) :
    piece e M l (O.scalar M) w ∣[((l+1:ℕ):ℤ)] DM.trans j =
      Heat.wave ((j:ℂ)*quad w/M) • piece e M l (O.scalar M) w := by
  funext τ
  rw [at_trans,Pi.smul_apply,smul_eq_mul,piece,piece,cell,cell,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simpa using atom_period O he hA h w x j l τ
lemma piece_S (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (w : A) (l : ℕ) :
    piece e M l (O.scalar M) w ∣[((l+1:ℕ):ℤ)] S =
      (e (O.scalar M))⁻¹ • (fun τ : ℍ => Assigned.mix e M l (twistCoe M 1 w) τ) := by
  apply slash_of
  intro τ
  rw [piece,top,ModularGroup.denom_S,zpow_natCast,Pi.smul_apply,smul_eq_mul,
    modular_S_smul,coe_mk,show (-(τ:ℂ))⁻¹ = -1/(τ:ℂ) by rw [neg_div,one_div,inv_neg],
    invert_cell O he hA h w l τ.im_pos,div_eq_mul_inv,mul_assoc]
  rfl
end GLPrime.Registry
end
end

-- Orbit.Preserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
lemma twist_constant (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : IsCoprime A (O.modIdeal M)) (w x y : A)
    (he' : Cells.reduce (O.modIdeal M) x = Cells.reduce (O.modIdeal M) y) :
    twistCoe M 1 w x = twistCoe M 1 w y := by
  obtain ⟨u,rfl⟩ := (Cells.same hc (O.mod_principal M) x y).mp he'
  have ht : (M:ℤ) ∣ -polar w (y+O.scalar M • u) - -polar w y := by
    obtain ⟨j,hj⟩ := O.polar_dvd w u he hA h
    rw [polar_add O _ _ hA e,hj]
    exact ⟨-j,by ring⟩
  simpa [twistCoe] using wave_congr ht
lemma pieces_stable (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : IsCoprime A (O.modIdeal M)) (l : ℕ) (G : DM.SL) :
    Stable (pieces A e M l (O.scalar M)) ((l+1:ℕ):ℤ) G := by
  have : Finite (𝓞 K ⧸ O.modIdeal M) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (O.mod_ne (NeZero.pos M) h)
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.modIdeal M)
  apply Stable.all
  · apply Stable.span
    intro w
    rw [piece_S O he hA h]
    exact Submodule.smul_mem _ _ (mix_mem O he hA hc (O.mod_principal M) (O.scalar_ne h)
      (fun y => (norm_twistCoe _ _ w y).le) (twist_constant O he hA h hc w) _)
  intro j
  apply Stable.span
  intro w
  rw [piece_trans O he hA h]
  exact Submodule.smul_mem _ _ (piece_mem _)
end GLPrime.Registry
end
end

-- Cuspidal.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
def onH (M : ℕ) (c : ℕ → ℂ) (τ : ℍ) := series c (τ/M)
lemma div_im_pos (M : ℕ) [NeZero M] (hz : 0 < z.im) : 0 < (z/(M:ℂ)).im := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
  have := NeZero.pos M
  positivity
lemma onH_add (hc : Fourier c) (hd : Fourier d) : onH M (c+d) = onH M c + onH M d := by
  funext τ
  simp only [onH,series,Pi.add_apply]
  rw [← (hc _ (div_im_pos M τ.im_pos)).tsum_add (hd _ (div_im_pos M τ.im_pos))]
  exact tsum_congr fun n => by simp [term,add_mul]
lemma onH_smul (z : ℂ) (c : ℕ → ℂ) (M : ℕ) : onH M (z • c) = z • onH M c := by
  funext τ
  simp only [onH,series,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
  exact tsum_congr fun n => by simp [term,mul_assoc]
lemma add_fourier (hc : Fourier c) (hd : Fourier d) : Fourier (c+d) := by
  intro z hz
  unfold term
  simpa only [term,Pi.add_apply,add_mul] using (hc z hz).add (hd z hz)
lemma smul_fourier (hc : Fourier c) (w : ℂ) : Fourier (w • c) := by
  intro z hz
  unfold term
  simpa only [term,Pi.smul_apply,smul_eq_mul,mul_assoc] using (hc z hz).mul_left w
lemma add_planar (hc : Planar k c) (hd : Planar k d) : Planar k (c+d) := by
  intro p hp
  obtain ⟨C,hC,h⟩ := hc p hp
  obtain ⟨D,hD,t⟩ := hd p hp
  refine ⟨C+D,by positivity,fun j => ?_⟩
  rw [normalized,Pi.add_apply,add_div,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h j) (t j))
lemma smul_planar (hc : Planar k c) (w : ℂ) : Planar k (w • c) := by
  intro p hp
  obtain ⟨C,hC,h⟩ := hc p hp
  refine ⟨(‖w‖+1)*C,by positivity,fun j => ?_⟩
  rw [normalized,Pi.smul_apply,smul_eq_mul,mul_div_assoc,norm_mul,mul_assoc]
  exact mul_le_mul (by linarith) (h j) (norm_nonneg _) (by positivity)
def expanded (M : ℕ) [NeZero M] (k : ℕ) : Submodule ℂ (ℍ → ℂ) := {
  carrier := {f | ∃ c : ℕ → ℂ, Fourier c ∧ Planar k c ∧ c 0 = 0 ∧ f = onH M c}
  zero_mem' := by
    refine ⟨0,fun z _ => by unfold term; simp,fun p hp => ⟨1,one_pos,fun j => ?_⟩,rfl,?_⟩
    · simp [normalized]; positivity
    funext τ
    simp [onH,series,term]
  , add_mem' := by
    rintro f g ⟨c,hc,pc,zc,rfl⟩ ⟨d,hd,pd,zd,rfl⟩
    exact ⟨_,add_fourier hc hd,add_planar pc pd,by simp [zc,zd],(onH_add hc hd).symm⟩
  smul_mem' := by
    rintro w f ⟨c,hc,pc,zc,rfl⟩
    exact ⟨_,smul_fourier hc w,smul_planar pc w,by simp [zc],(onH_smul _ _ _).symm⟩
}
end GLPrime.Registry
end
end

-- Cuspidal.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
include he h hl hψ hs ho
lemma pieces_le (hA : A ≠ 0) (hc : IsCoprime A (O.modIdeal M)) :
    pieces A e M l (O.scalar M) ≤ expanded M (l+1) := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨w,rfl⟩
  obtain ⟨c,hh,hc⟩ := Cells.expansion (M:=M) O he hA hc (O.mod_principal M) (O.scalar_ne h) w hl
  exact ⟨c,hh.fourier O hψ hs ho,hh.planar O hψ hs ho,hh.zero hl,
    funext fun τ => hc _ τ.im_pos⟩
theorem Ray.cusp_expansion (G : DM.SL) :
    onH M (weightSum r.value) ∣[((l+1:ℕ):ℤ)] G ∈ expanded M (l+1) := by
  have hF := O.mod_ne (NeZero.pos M) h
  have : Finite (𝓞 K ⧸ O.modIdeal M) := Ideal.finiteQuotientOfFreeOfNeBot _ hF
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.modIdeal M)
  have hs' : onH M (weightSum r.value) =
      ∑ v, r.partScale hF v • (fun τ : ℍ => Assigned.mix e M l
        (r.finitePart (reps hF v).val) τ) := by
    funext τ
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Ray.split_series O r he hF hl hψ hs ho τ.im_pos
  rw [hs',SlashAction.sum_slash]
  refine Submodule.sum_mem _ fun v _ => ?_
  have hA := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF v).property
  have hc := reps_coprime hF v
  rw [SL_smul_slash]
  refine Submodule.smul_mem _ _ (pieces_le O he h hl hψ hs ho hA hc
    (pieces_stable O he hA h hc l G _ ?_))
  exact mix_mem O he hA hc (O.mod_principal M) (O.scalar_ne h)
    (r.finite_le hF _) (fun _ _ hh => congrArg r.localPart hh) _
theorem Ray.all_cusps : AtCusps (l+1) M (weightSum r.value) := by
  intro a b c d hγ
  let G : DM.SL := ⟨!![a,b;c,d],by simp [Matrix.det_fin_two,hγ]⟩
  obtain ⟨v,hv,pv,_,hh⟩ := Ray.cusp_expansion O r he h hl hψ hs ho G
  refine ⟨v,hv,pv,fun z hz => ?_⟩
  have hw := slash_val hh ⟨z,hz⟩
  rw [onH,onH,top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast] at hw
  exact hw
end GLPrime.Registry
end
end

-- Cuspidal.Hol
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
lemma onH_sum (hc : Fourier c) (τ : ℍ) :
    HasSum (fun n => c n • qt M τ ^ n) (onH M c τ) := by
  refine (hc _ (div_im_pos M τ.im_pos)).hasSum.congr_fun ?_
  intro n
  rw [term,qt,Function.Periodic.qParam,smul_eq_mul,← Complex.exp_nat_mul,
    Complex.ofReal_natCast]
  congr 2
  ring
lemma onH_limit (hc : Fourier c) : Tendsto (onH M c) atImInfty (𝓝 (c 0)) :=
  tendsto_atImInfty_of_hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos M)) (onH_sum hc)
lemma series_hol (hc : Fourier c) :
    DifferentiableOn ℂ (series c) {z | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  let y := z.im/2
  let w : ℂ := ↑y * Complex.I
  have hw : w.im = y := by simp [w]
  have hs := (hc w (by rw [hw]; unfold y; positivity)).norm
  have ho : IsOpen {t : ℂ | y < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (series c) {t : ℂ | y < t.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => term c z n)
      hs (fun i => by unfold term; fun_prop) ho ?_
    intro i t ht
    change y < t.im at ht
    rw [term_eq, term_eq, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    rw [Function.Periodic.norm_qParam,Function.Periodic.norm_qParam,hw,Real.exp_le_exp,div_one,div_one]
    nlinarith only [ht,Real.pi_pos]
  have hmem : z ∈ {t : ℂ | y < t.im} := show z.im/2 < z.im from half_lt_self hz
  exact (hd.differentiableAt (ho.mem_nhds hmem)).differentiableWithinAt
lemma onH_hol (hc : Fourier c) : MDiff (onH M c) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine ((series_hol hc).comp (show DifferentiableOn ℂ (fun z : ℂ => z/(M:ℂ))
      {z : ℂ | 0 < z.im} by fun_prop) (fun z hz => div_im_pos M hz)).congr ?_
  intro z hz
  simp [onH, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
lemma onH_period (c : ℕ → ℂ) :
    Function.Periodic (onH M c ∘ ofComplex) ((M:ℝ):ℂ) := by
  apply periodic_comp_ofComplex
  intro τ
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [onH,coe_vadd,Complex.ofReal_natCast,add_div,div_self hn,series_period]
lemma onH_coeff (hc : Fourier c) (n : ℕ) :
    c n = (qExpansion M (onH M c)).coeff n :=
  @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ M (onH M c) c
    (Nat.cast_pos.mpr (NeZero.pos M))
    (analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (NeZero.pos M))
      (onH_period c) (onH_hol hc) ((onH_limit hc).isBigO_one ℝ)) (onH_sum hc) n
lemma onH_inj (hc : Fourier c) (hd : Fourier d) (h : onH M c = onH M d) : c = d := by
  funext n
  rw [onH_coeff (M:=M) hc,h,← onH_coeff hd]
end GLPrime.Registry
end
end

-- Cuspidal.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
structure Vanishing (N : ℕ) (l : ℤ) (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  law : ∀ G : DM.SL, label N G = 1 → f ∣[l] G = f
  zero : ∀ G : DM.SL, IsZeroAtImInfty (f ∣[l] G)
lemma Vanishing.scalar (h : Vanishing N l f) : Scalar N l f :=
  ⟨h.hol,h.law,fun G => (h.zero G).isBigO_one ℝ⟩
def Vanishing.pack [NeZero N] (h : Vanishing N l f) : CuspForm (Gamma N) l where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    change f ∣[l] (γ : GL (Fin 2) ℝ) = f
    rw [← SL_slash]
    exact h.law γ (Subtype.ext (Gamma_mem'.mp hγ))
  holo' := h.hol
  zero_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact h.zero γ
theorem Vanishing.bound [NeZero N] (h : Vanishing N l f) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, ‖f τ‖ * τ.im ^ ((l:ℝ)/2) ≤ C := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound h.pack
  refine ⟨|C|+1,by positivity,fun τ => ?_⟩
  exact ((le_div_iff₀ (by positivity)).mp (hC τ)).trans
    ((le_abs_self C).trans (by linarith))
theorem Vanishing.global (h : Vanishing M k (onH M c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
      ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C,hC,fun z hz => ?_⟩
  have hd := hb ⟨_,DM.dil_pos M hz⟩
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [onH,coe_mk,mul_div_cancel_left₀ _ hn,Int.cast_natCast,← UpperHalfPlane.coe_im,
    coe_mk,← Complex.ofReal_natCast,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero] at hd
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hz.le ?_ (by positivity)) (norm_nonneg _)) hd
  exact le_mul_of_one_le_left hz.le (by exact_mod_cast (show 1 ≤ M from NeZero.one_le))
end GLPrime.Registry
end
end

-- Cuspidal.Forms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
include he h hl hψ hs ho
theorem Ray.vanishing : Vanishing M (l+1:ℕ) (onH M (weightSum r.value)) where
  hol := onH_hol ((Ray.bounds O r (O.mod_ne (NeZero.pos M) h)).fourier O hψ hs ho)
  law G hG := by
    obtain ⟨hc,hd⟩ := DM.lower_zero G hG
    have hb : (M:ℤ) ∣ G 0 1 := by
      have hh : DM.reduce M G = 1 := congrArg Subtype.val hG
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,hh]
      simp
    have hg := G.property
    rw [Matrix.det_fin_two] at hg
    apply slash_of
    intro τ
    rw [onH,onH,DM.image_eq,DM.top,top,ModularGroup.denom_apply,zpow_natCast,
      Ray.scaled_rule O r he h hl hψ hs ho hg hb hc τ.im_pos,hd,map_one,one_mul]
  zero G := by
    obtain ⟨c,hc,_,hz,hh⟩ := Ray.cusp_expansion O r he h hl hψ hs ho G
    rw [hh]
    have ht := onH_limit (M:=M) hc
    rw [hz] at ht
    exact ht
theorem Ray.form : OGP.Form (M^2) (l+1) (Ray.squareChar O r ψ h) (weightSum r.value) := by
  have ht := Ray.bounds O r (O.mod_ne (NeZero.pos M) h)
  exact ⟨pow_pos (NeZero.pos M) _,by omega,ht.zero hl,weight_one _,
    ht.fourier O hψ hs ho,(Ray.vanishing O r he h hl hψ hs ho).global,
    Ray.rule O r he h hl hψ hs ho,(Ray.full_hecke O r h hψ hs ho).hecke⟩
end GLPrime.Registry
end
end

-- Blocks.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
namespace Vanishing
lemma plus (h : Vanishing N l f) (h' : Vanishing N l g) : Vanishing N l (f+g) := by
  have hs := h.scalar.add h'.scalar
  refine ⟨hs.hol,hs.law,fun G => ?_⟩
  rw [SlashAction.add_slash]
  simpa only [add_zero] using! ((show Tendsto _ _ _ from h.zero G).add (h'.zero G))
lemma scale (h : Vanishing N l f) (z : ℂ) : Vanishing N l (z • f) := by
  have hs := h.scalar.scale z
  refine ⟨hs.hol,hs.law,fun G => ?_⟩
  rw [SL_smul_slash]
  simpa only [smul_zero] using! (show Tendsto _ _ _ from h.zero G).const_smul z
lemma slash (h : Vanishing N l f) (γ : Label N) : Vanishing N l (atG l f γ) := by
  have hs := h.scalar.slash γ
  refine ⟨hs.hol,hs.law,fun G => ?_⟩
  rw [atG,← SlashAction.slash_mul]
  exact h.zero _
lemma void (N : ℕ) (l : ℤ) : Vanishing N l 0 := by
  refine ⟨(Scalar.zero N l).hol,(Scalar.zero N l).law,fun G => ?_⟩
  rw [SlashAction.zero_slash]
  exact tendsto_const_nhds
lemma sum {S : Finset ι} {w : ι → ℍ → ℂ}
    (h : ∀ j ∈ S, Vanishing N l (w j)) : Vanishing N l (∑ j ∈ S, w j) := by
  induction S using Finset.induction_on with
  | empty => simpa using void N l
  | @insert j S hj ih =>
    rw [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).plus (ih fun i hi => h i (mem_insert_of_mem hi))
lemma project (h : Vanishing M l f) (u : ZMod M) : Vanishing M l (Registry.project u l f) :=
  sum fun x _ => (h.slash (shift x)).scale _
end Vanishing
def principal (M k : ℕ) [NeZero M] : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | Fourier c ∧ Vanishing M k (onH M c)}
  zero_mem' := by
    refine ⟨fun z _ => by unfold term; simp,?_⟩
    rw [show onH M 0 = 0 by funext τ; simp [onH,series,term]]
    exact Vanishing.void _ _
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    refine ⟨add_fourier hc hd,?_⟩
    rw [onH_add hc hd]
    exact h.plus t
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    refine ⟨smul_fourier hc _,?_⟩
    rw [onH_smul]
    exact h.scale _
}
end GLPrime.Registry
end
end

-- Blocks.Coefficients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
lemma onH_term (c : ℕ → ℂ) (M : ℕ) (τ : ℍ) (n : ℕ) :
    term c (τ/M) n = c n • qt M τ ^ n := by
  rw [term,qt,Function.Periodic.qParam,smul_eq_mul,← Complex.exp_nat_mul,
    Complex.ofReal_natCast]
  congr 2
  ring
lemma of_onH_sum (h : ∀ τ : ℍ, HasSum (fun n => c n • qt M τ ^ n) (f τ)) :
    Fourier c ∧ onH M c = f := by
  have hx (τ : ℍ) : HasSum (term c (τ/M)) (f τ) :=
    (h τ).congr_fun fun n => onH_term c M τ n
  refine ⟨fun z hz => ?_,funext fun τ => (hx τ).tsum_eq⟩
  have hh := (hx ⟨_,DM.dil_pos M hz⟩).summable
  rwa [coe_mk,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)] at hh
def coeffs (M : ℕ) (f : ℍ → ℂ) (n : ℕ) := (qExpansion M f).coeff n
lemma Scalar.coeffs (h : Scalar M l f) :
    Fourier (Registry.coeffs M f) ∧ onH M (Registry.coeffs M f) = f := by
  apply of_onH_sum
  have hb := (h.slash 1).bdd 1
  rw [h.identity,SlashAction.slash_one] at hb
  exact hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos M))
    (periodic_comp_ofComplex h.period) h.hol hb
lemma Vanishing.coeffs (h : Vanishing M k f) :
    Registry.coeffs M f ∈ principal M k ∧ onH M (Registry.coeffs M f) = f := by
  obtain ⟨h₁,h₂⟩ := h.scalar.coeffs
  exact ⟨⟨h₁,by rwa [h₂]⟩,h₂⟩
lemma principal_zero (hc : c ∈ principal M k) : c 0 = 0 := by
  have hh := hc.2.zero 1
  rw [SlashAction.slash_one] at hh
  exact tendsto_nhds_unique (onH_limit (M:=M) hc.1) hh
end GLPrime.Registry
end
end

-- Blocks.Cut
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
def cut (u : ZMod M) (c : ℕ → ℂ) (n : ℕ) := if u=n then c n else 0
lemma onH_shift (hc : c ∈ principal M k) (x : ZMod M) (τ : ℍ) :
    HasSum (fun n : ℕ => stdAddChar (x*(n:ZMod M)) * (c n • qt M τ ^ n))
      (atG k (onH M c) (shift x) τ) := by
  rw [shift,← by_label hc.2.law rfl,at_trans]
  refine (onH_sum hc.1 _).congr_fun fun n => ?_
  rw [qt_trans,mul_pow,← zpow_natCast (omegaN M ^ (x.val:ℤ)) n,← zpow_mul]
  simp only [smul_eq_mul,← std_int,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  ring
lemma project_sum (hc : c ∈ principal M k) (u : ZMod M) (τ : ℍ) :
    HasSum (fun n => (M:ℂ) * (cut u c n • qt M τ ^ n))
      (project u k (onH M c) τ) := by
  rw [project,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  refine (hasSum_sum (s:=univ) fun x (_ : x ∈ univ) =>
    (onH_shift hc x τ).mul_left (stdAddChar (-(u*x)))).congr_fun fun n => ?_
  simp only [← mul_assoc,← sum_mul]
  rw [show (∑ x : ZMod M, stdAddChar (-(u*x)) * stdAddChar (x*(n:ZMod M))) =
    if u=n then (M:ℂ) else 0 by simpa only [mul_comm u] using std_sum u n]
  unfold cut
  split <;> simp [mul_assoc]
lemma cut_mem (hc : c ∈ principal M k) (u : ZMod M) :
    cut u c ∈ principal M k ∧
    onH M (cut u c) = (M:ℂ)⁻¹ • project u k (onH M c) := by
  have h : ∀ τ : ℍ, HasSum (fun n => cut u c n • qt M τ ^ n)
      (((M:ℂ)⁻¹ • project u k (onH M c)) τ) := by
    intro τ
    have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    rw [Pi.smul_apply,smul_eq_mul]
    simpa only [inv_mul_cancel_left₀ hn] using (project_sum hc u τ).mul_left (M:ℂ)⁻¹
  obtain ⟨h₁,h₂⟩ := of_onH_sum h
  exact ⟨⟨h₁,by rw [h₂];exact (hc.2.project _).scale _⟩,h₂⟩
end GLPrime.Registry
end
end

-- Blocks.Strand
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
def strand (k : ℕ) (u : ZMod M) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ principal M k ∧ ∀ n : ℕ, u ≠ n → c n = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun n hn => by simp [h n hn,t n hn]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ w hc,fun n hn => by simp [h n hn]⟩
}
lemma cut_strand (hc : c ∈ principal M k) (u : ZMod M) : cut u c ∈ strand k u :=
  ⟨(cut_mem hc u).1,fun _ hn => ite_eq_right hn⟩
lemma strand_cut (hc : c ∈ strand k u) : cut u c = c := by
  funext n
  exact ite_eq_left_iff.mpr fun hn => (hc.2 n hn).symm
lemma cut_sum (M : ℕ) [NeZero M] (c : ℕ → ℂ) : ∑ u : ZMod M, cut u c = c := by
  funext n
  simp [cut,Finset.sum_apply]
lemma cut_own (hc : c ∈ principal M k) (u : ZMod M) : Own k u (onH M (cut u c)) := by
  rw [(cut_mem hc u).2]
  intro t
  rw [atG,SL_smul_slash]
  change _ • atG _ _ _ = _
  rw [hc.2.scalar.project_own,smul_comm]
lemma strand_own (hc : c ∈ strand k u) : Own k u (onH M c) := by
  simpa only [strand_cut hc] using cut_own hc.1 u
lemma own_strand (hc : c ∈ principal M k) (ho : Own k u (onH M c)) : c ∈ strand k u := by
  have h : project u k (onH M c) = (M:ℂ) • onH M c := by
    unfold project
    have hh (x : ZMod M) : atG k (onH M c) (shift x) =
        stdAddChar (u*x) • onH M c := by
      rw [← shift_tag,ho,tagChar_shift]
    simp only [hh,smul_smul,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,
      one_smul,sum_const,card_univ,ZMod.card,Nat.cast_smul_eq_nsmul]
  have he : cut u c = c := by
    apply onH_inj (M:=M) (cut_mem hc u).1.1 hc.1
    rw [(cut_mem hc u).2,h,inv_smul_smul₀ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)]
  rw [← he]
  exact cut_strand hc _
end GLPrime.Registry
end
end

-- Blocks.Decode
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable [Fintype ι] [DecidableEq ι] (C : Atlas M ι) {F : ℍ → ι → ℂ}
namespace Atlas
def decode (l : ℤ) (u : ZMod M) (F : ℍ → ι → ℂ) (τ : ℍ) :=
  C.sectionAt l u (F τ) 1
lemma decode_slash (h : VectorForm (C.action l u) l F) (G : DM.SL) :
    C.decode l u F ∣[l] G = fun τ => C.sectionAt l u (F τ) (label M G) := by
  apply slash_of
  intro τ
  rw [decode,h.law,← one_mul (label M G),← C.covariance]
  simp only [one_mul,sectionAt,Pi.smul_apply,smul_eq_mul]
  ring
lemma decode_vanish (h : F ∈ layer (C.action l u) l 1) :
    Vanishing M l (C.decode l u F) := by
  obtain ⟨hf,v,hv⟩ := h
  refine ⟨mdifferentiable_const.mul (hf.hol _),fun G hG => ?_,fun G => ?_⟩
  · rw [C.decode_slash hf,hG];rfl
  rw [C.decode_slash hf]
  exact ((hv _).scale _).later one_pos
lemma decode_at (h : VectorForm (C.action l u) l F) (γ : Label M) :
    atG l (C.decode l u F) γ = fun τ => C.sectionAt l u (F τ) γ := by
  rw [atG,C.decode_slash h,DM.label_lift]
lemma decode_own (h : VectorForm (C.action l u) l F) :
    Own l u (C.decode l u F) := by
  intro t
  rw [C.decode_at h]
  funext τ
  rw [Pi.smul_apply,smul_eq_mul,decode,← C.section_map,mul_one]
lemma pack_decode (h : VectorForm (C.action l u) l F) :
    C.pack l (C.decode l u F) = F := by
  funext τ i
  rw [pack,C.decode_at h]
  exact C.section_rep _ _ _ _
lemma induce_cusp (h : Vanishing M l f) (ho : Own l u f) :
    C.pack l f ∈ layer (C.action l u) l 1 := by
  have hh (i : ι) : ∃ z, Leading M 1 (atG l f (C.rep i)) z := by
    have t : Leading M 0 (atG l f (C.rep i)) 0 := Leading.zero.mpr (h.zero _)
    have hd := h.scalar.slash (C.rep i)
    simpa using t.next hd.hol hd.period
  choose v hv using hh
  exact ⟨(C.induce h.scalar ho).1,v,hv⟩
end Atlas
end GLPrime.Registry
end
end

-- Blocks.Rank
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable [Fintype ι] [DecidableEq ι] (C : Atlas M ι) {F : ℍ → ι → ℂ}
namespace Atlas
def induceMap (k : ℕ) (u : ZMod M) : strand k u →ₗ[ℂ] layer (C.action k u) k 1 where
  toFun a := ⟨C.pack k (onH M a.val),C.induce_cusp a.property.1.2 (strand_own a.property)⟩
  map_add' a b := by
    ext τ i
    change atG k (onH M (a.val+b.val)) (C.rep i) τ = _ + _
    rw [onH_add a.property.1.1 b.property.1.1,atG,SlashAction.add_slash]
    rfl
  map_smul' z a := by
    apply Subtype.ext
    funext τ i
    change atG k (onH M (z • a.val)) (C.rep i) τ = _
    rw [onH_smul,atG,SL_smul_slash]
    rfl
lemma induce_bijective (k : ℕ) (u : ZMod M) : Function.Bijective (C.induceMap k u) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply onH_inj (M:=M) a.property.1.1 b.property.1.1
    funext τ
    exact ((C.recover a.property.1.2.scalar (strand_own a.property) τ).symm.trans
      (congrArg (fun t : layer (C.action k u) k 1 => C.sectionAt k u (t.val τ) 1) he)).trans
      (C.recover b.property.1.2.scalar (strand_own b.property) τ)
  intro t
  obtain ⟨ha,hh⟩ := (C.decode_vanish t.property).coeffs
  have ht := own_strand ha (u:=u) (by rw [hh]; exact C.decode_own t.property.1)
  refine ⟨⟨_,ht⟩,Subtype.ext ?_⟩
  change C.pack k (onH M (coeffs M (C.decode k u t.val))) = t.val
  rw [hh,C.pack_decode t.property.1]
def equivLayer (k : ℕ) (u : ZMod M) : strand k u ≃ₗ[ℂ] layer (C.action k u) k 1 :=
  LinearEquiv.ofBijective (C.induceMap k u) (C.induce_bijective k u)
theorem strand_rank (k : ℕ) (u : ZMod M) :
    Module.finrank ℂ (strand k u) = Module.finrank ℂ (layer (C.action k u) k 1) :=
  (C.equivLayer k u).finrank_eq
include C in
theorem strand_finite (k : ℕ) (u : ZMod M) : FiniteDimensional ℂ (strand k u) := by
  obtain ⟨_,_,_,ho⟩ := (C.supply u k).eligible.optimize
  have := ho.finite 1
  exact Module.Finite.of_injective _ (C.equivLayer k u).injective
end Atlas
end GLPrime.Registry
end
end

-- Blocks.Unit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
def unitPart (M k : ℕ) [NeZero M] : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ principal M k ∧ ∀ n : ℕ, ¬ n.Coprime M → c n = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun n hn => by simp [h n hn,t n hn]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ w hc,fun n hn => by simp [h n hn]⟩
}
lemma strand_unit (hc : c ∈ strand k u) (hu : IsUnit u) : c ∈ unitPart M k :=
  ⟨hc.1,fun n hn => hc.2 n (fun he => hn ((ZMod.isUnit_iff_coprime _ _).mp (he ▸ hu)))⟩
lemma cut_vanish (hc : c ∈ unitPart M k) (hu : ¬ IsUnit u) : cut u c = 0 := by
  funext n
  unfold cut
  split
  · rename_i he
    exact hc.2 _ (fun h => hu (he.symm ▸ (ZMod.isUnit_iff_coprime _ _).mpr h))
  rfl
def takeStrand (k : ℕ) (u : ZMod M) : unitPart M k →ₗ[ℂ] strand k u where
  toFun c := ⟨cut u c.val,cut_strand c.property.1 _⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change cut u (c.val+d.val) n = cut u c.val n + cut u d.val n
    unfold cut
    split <;> simp
  map_smul' w c := by
    apply Subtype.ext
    funext n
    change cut u (w • c.val) n = w • cut u c.val n
    unfold cut
    split <;> simp
lemma injective_strands (k : ℕ) :
    Function.Injective (LinearMap.pi (takeStrand (M:=M) k)) := by
  intro c d he
  apply Subtype.ext
  rw [← cut_sum M c.val,← cut_sum M d.val]
  exact sum_congr rfl fun u _ => congrArg Subtype.val (congrFun he u)
include M in
theorem unitPart_finite (hM : 5 ≤ M) (k : ℕ) : FiniteDimensional ℂ (unitPart M k) := by
  obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
  have hi (u : ZMod M) := C.strand_finite k u
  exact Module.Finite.of_injective _ (injective_strands (M:=M) k)
end GLPrime.Registry
end
end

-- Blocks.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable (ψ : DirichletCharacter ℂ M)
def putStrand (k : ℕ) (u : ZMod M) : strand k u →ₗ[ℂ] unitPart M k where
  toFun c := ⟨ψ u • c.val,by
    by_cases hu : IsUnit u
    · exact Submodule.smul_mem _ _ (strand_unit c.property hu)
    rw [ψ.map_nonunit hu,zero_smul]
    exact Submodule.zero_mem _⟩
  map_add' c d := Subtype.ext (smul_add _ _ _)
  map_smul' z c := Subtype.ext (smul_comm (ψ u) z c.val)
lemma take_put (k : ℕ) (u : ZMod M) :
    (takeStrand k u).comp (putStrand ψ k u) = ψ u • LinearMap.id := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact strand_cut (Submodule.smul_mem _ _ c.property)
def twister (k : ℕ) : Module.End ℂ (unitPart M k) :=
  ∑ u : ZMod M, (putStrand ψ k u).comp (takeStrand k u)
lemma twister_val (a : unitPart M k) : (twister ψ k a).val = DM.twist a.val ψ := by
  funext n
  rw [twister,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  change ∑ u : ZMod M, ψ u * cut u a.val n = a.val n * ψ n
  simp [cut,mul_ite,mul_comm]
lemma twist_mem (hc : c ∈ unitPart M k) : DM.twist c ψ ∈ unitPart M k :=
  (twister_val ψ ⟨c,hc⟩) ▸ (twister ψ k ⟨c,hc⟩).property
theorem Atlas.twist_trace [Fintype ι] [DecidableEq ι] (C : Atlas M ι)
    (hM : 5 ≤ M) (k : ℕ) :
    LinearMap.trace ℂ _ (twister ψ k) = C.rankSum k ψ := by
  have := unitPart_finite hM k
  rw [twister,map_sum,rankSum]
  refine sum_congr rfl fun u _ => ?_
  have := C.strand_finite k u
  rw [LinearMap.trace_comp_comm',take_put,map_smul,LinearMap.trace_id,C.strand_rank,
    smul_eq_mul]
end GLPrime.Registry
end
end

-- Diamond.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
lemma diag_matrix {γ : Label M} (hb : γ.val 0 1 = 0) (hc : γ.val 1 0 = 0)
    (hd : γ.val 1 1 = g.val) :
    γ.val.val = !![(g⁻¹).val,0;0,g.val] := by
  have hh := γ.val.property
  rw [Matrix.det_fin_two,hb,zero_mul,sub_zero,hd] at hh
  have ha : γ.val 0 0 = (g⁻¹).val := by
    simpa only [mul_assoc,Units.mul_inv,mul_one,one_mul] using
      congrArg (· * (g⁻¹).val) hh
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
lemma diag_exists (g : (ZMod M)ˣ) :
    ∃ γ : Label M, γ.val.val = !![(g⁻¹).val,0;0,g.val] := by
  obtain ⟨γ,hg⟩ := bottom_exists (isCoprime_zero_left.mpr g.isUnit)
  let t := -γ.val 0 1*(g⁻¹).val
  refine ⟨shift t*γ,diag_matrix ?_ ?_ ?_⟩
  · have hd : γ.val 1 1 = g.val := congrArg Prod.snd hg
    change (shift t*γ).val.val 0 1 = 0
    rw [shift_left]
    simp [Matrix.mul_apply,Fin.sum_univ_two,t,hd,mul_assoc]
  · exact congrArg Prod.fst ((bottom_shift _ _).trans hg)
  exact congrArg Prod.snd ((bottom_shift _ _).trans hg)
def diag (g : (ZMod M)ˣ) : Label M := (diag_exists g).choose
lemma diag_eq (g : (ZMod M)ˣ) : (diag g).val.val = !![(g⁻¹).val,0;0,g.val] :=
  (diag_exists g).choose_spec
lemma diag_one (M : ℕ) [NeZero M] : diag (1:(ZMod M)ˣ) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [diag_eq]
  change _ = (1 : Matrix (Fin 2) (Fin 2) (ZMod M))
  ext i j
  fin_cases i <;> fin_cases j <;> simp
lemma diag_mul (g h : (ZMod M)ˣ) : diag (g*h) = diag g * diag h := by
  apply Subtype.ext
  apply Subtype.ext
  change _ = (diag g).val.val*(diag h).val.val
  rw [diag_eq,diag_eq,diag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
lemma diag_shift (g : (ZMod M)ˣ) (x : ZMod M) :
    diag g * shift x = shift ((g⁻¹).val^2*x) * diag g := by
  apply Subtype.ext
  apply Subtype.ext
  rw [shift_right,shift_left,diag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [sq,mul_assoc,mul_comm x,mul_assoc,← mul_assoc (g⁻¹).val g.val,Units.inv_mul,one_mul]
end GLPrime.Registry
end
end

-- Diamond.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def diamond (k : ℕ) (g : (ZMod M)ˣ) (c : ℕ → ℂ) := coeffs M (atG k (onH M c) (diag g))
lemma dmem (hc : c ∈ principal M k) (g : (ZMod M)ˣ) :
    diamond k g c ∈ principal M k := (hc.2.slash _).coeffs.1
lemma dval (hc : c ∈ principal M k) (g : (ZMod M)ˣ) :
    onH M (diamond k g c) = atG k (onH M c) (diag g) := (hc.2.slash _).coeffs.2
lemma done (hc : c ∈ principal M k) : diamond k (1:(ZMod M)ˣ) c = c := by
  apply onH_inj (M:=M) (dmem hc _).1 hc.1
  rw [dval hc,diag_one,hc.2.scalar.identity]
lemma dmul (hc : c ∈ principal M k) (g h : (ZMod M)ˣ) :
    diamond k g (diamond k h c) = diamond k (h*g) c := by
  apply onH_inj (M:=M) (dmem (dmem hc _) _).1 (dmem hc _).1
  rw [dval (dmem hc _),dval hc,dval hc,hc.2.scalar.translate,diag_mul]
lemma dadd (hc : c ∈ principal M k) (hd : d ∈ principal M k) (g : (ZMod M)ˣ) :
    diamond k g (c+d) = diamond k g c + diamond k g d := by
  apply onH_inj (M:=M) (dmem (Submodule.add_mem _ hc hd) _).1
    (add_fourier (dmem hc _).1 (dmem hd _).1)
  rw [dval (Submodule.add_mem _ hc hd),onH_add (dmem hc _).1 (dmem hd _).1,
    dval hc,dval hd,onH_add hc.1 hd.1,atG,SlashAction.add_slash]
  rfl
lemma dscale (hc : c ∈ principal M k) (g : (ZMod M)ˣ) (w : ℂ) :
    diamond k g (w • c) = w • diamond k g c := by
  apply onH_inj (M:=M) (dmem (Submodule.smul_mem _ w hc) _).1 (smul_fourier (dmem hc _).1 _)
  rw [dval (Submodule.smul_mem _ _ hc),onH_smul,onH_smul,dval hc,atG,SL_smul_slash]
  rfl
lemma dstrand (hc : c ∈ strand k u) (g : (ZMod M)ˣ) :
    diamond k g c ∈ strand k (u*(g⁻¹).val^2) := by
  apply own_strand (dmem hc.1 _)
  rw [dval hc.1]
  apply (hc.1.2.scalar.slash _).own_of
  intro x
  rw [hc.1.2.scalar.translate,diag_shift,← hc.1.2.scalar.translate,← shift_tag,
    strand_own hc _,tagChar_shift,atG,SL_smul_slash,mul_assoc]
  rfl
end GLPrime.Registry
end
end

-- Diamond.Unit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
lemma dzero (k : ℕ) (g : (ZMod M)ˣ) : diamond k g 0 = 0 := by
  simpa using dscale (Submodule.zero_mem (principal M k)) g 0
lemma dsum {S : Finset ι} {v : ι → ℕ → ℂ}
    (hv : ∀ i ∈ S, v i ∈ principal M k) (g : (ZMod M)ˣ) :
    diamond k g (∑ i ∈ S, v i) = ∑ i ∈ S, diamond k g (v i) := by
  induction S using Finset.induction_on with
  | empty => simp [dzero]
  | @insert i S hi ih =>
    have ht : ∀ j ∈ S, v j ∈ principal M k := fun j hj => hv j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,
      dadd (hv i (mem_insert_self _ _)) (Submodule.sum_mem _ ht),ih ht]
lemma dunit (hc : c ∈ unitPart M k) (g : (ZMod M)ˣ) : diamond k g c ∈ unitPart M k := by
  rw [← cut_sum M c,dsum (fun u _ => (cut_mem hc.1 u).1)]
  refine Submodule.sum_mem _ fun u _ => ?_
  by_cases hu : IsUnit u
  · exact strand_unit (dstrand (cut_strand hc.1 u) _) (hu.mul ((g⁻¹).isUnit.pow _))
  rw [cut_vanish hc hu,dzero]
  exact Submodule.zero_mem _
lemma twist_strand (hc : c ∈ strand k u) (ψ : DirichletCharacter ℂ M) :
    DM.twist c ψ = ψ u • c := by
  funext n
  rw [DM.twist,Pi.smul_apply,smul_eq_mul]
  by_cases hu : u = (n:ZMod M)
  · rw [hu,mul_comm]
  rw [hc.2 n hu,zero_mul,mul_zero]
omit [NeZero M] in
lemma twist_sum (ψ : DirichletCharacter ℂ M) (S : Finset ι) (v : ι → ℕ → ℂ) :
    DM.twist (∑ i ∈ S, v i) ψ = ∑ i ∈ S, DM.twist (v i) ψ := by
  funext n
  simp only [DM.twist,Finset.sum_apply,sum_mul]
lemma dtwist (hc : c ∈ principal M k) (g : (ZMod M)ˣ) (hs : ψ^2 = 1) :
    diamond k g (DM.twist c ψ) = DM.twist (diamond k g c) ψ := by
  have h (u : ZMod M) : DM.twist (cut u c) ψ ∈ principal M k := by
    rw [twist_strand (cut_strand hc u)]
    exact Submodule.smul_mem _ _ (cut_mem hc u).1
  rw [← cut_sum M c,twist_sum,dsum (fun u _ => h u),dsum (fun u _ => (cut_mem hc u).1),twist_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [twist_strand (cut_strand hc u),dscale (cut_mem hc u).1,
    twist_strand (dstrand (cut_strand hc u) _),map_mul,map_pow,← MulChar.pow_apply_coe,hs,
    MulChar.one_apply_coe,mul_one]
end GLPrime.Registry
end
end

-- Diamond.Neb
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def nebSpace (k : ℕ) (χ : DirichletCharacter ℂ M) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ unitPart M k ∧ ∀ g : (ZMod M)ˣ, diamond k g c = χ g • c}
  zero_mem' := ⟨Submodule.zero_mem _,fun g => by rw [dzero,smul_zero]⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun g => by rw [dadd hc.1 hd.1,h,t,smul_add]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ _ hc,fun g => by rw [dscale hc.1,h,smul_comm]⟩
}
lemma neb_twist (hc : c ∈ nebSpace k χ) (hs : ψ^2 = 1) : DM.twist c ψ ∈ nebSpace k χ := by
  refine ⟨twist_mem ψ hc.1,fun g => ?_⟩
  rw [dtwist hc.1.1 _ hs,hc.2]
  funext n
  simp only [DM.twist,Pi.smul_apply,smul_eq_mul,mul_assoc]
def component (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :=
  ∑ g : (ZMod M)ˣ, χ g • diamond k g⁻¹ c
lemma component_mem (hc : c ∈ unitPart M k) (χ : DirichletCharacter ℂ M) :
    component k χ c ∈ nebSpace k χ := by
  have hh (g : (ZMod M)ˣ) : χ g • diamond k g⁻¹ c ∈ unitPart M k :=
    Submodule.smul_mem _ _ (dunit hc _)
  refine ⟨Submodule.sum_mem _ (fun g _ => hh g),fun g => ?_⟩
  rw [component,dsum (fun v _ => (hh v).1),Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun v : (ZMod M)ˣ =>
    diamond k g (χ v • diamond k v⁻¹ c))]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_mulLeft,dscale (dmem hc.1 _),dmul hc.1,Units.val_mul,map_mul,smul_smul,
    mul_inv_rev,inv_mul_cancel_right]
lemma component_sum (hc : c ∈ unitPart M k) :
    ∑ χ : DirichletCharacter ℂ M, component k χ c = (M.totient:ℂ) • c := by
  simp only [component]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul,DirichletCharacter.sum_characters_eq]
  rw [sum_eq_single 1]
  · simp [done hc.1]
  · intro g _ hg
    rw [ite_eq_right (show g.val ≠ 1 from fun e => hg (Units.ext e)),zero_smul]
  simp
end GLPrime.Registry
end
end

-- Diamond.Rescale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def Scaled (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :=
  ∀ G : DM.SL, (M:ℤ) ∣ G 0 1 → (M:ℤ) ∣ G 1 0 →
    onH M c ∣[(k:ℤ)] G = χ (G 1 1:ZMod M) • onH M c
omit [NeZero M] in
lemma scaling (h : DM.Rule (M^2) k (DM.neb χ) (series c))
    (G : DM.SL) (hb : (M:ℤ) ∣ G 0 1) (hc : (M:ℤ) ∣ G 1 0)
    (hz : 0 < z.im) (hM : 0 < M) :
    series c (((G 0 0*z+G 0 1)/(G 1 0*z+G 1 1))/M) =
    (G 1 0*z+G 1 1)^k * (χ (G 1 1:ZMod M)*series c (z/M)) := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨b,hb⟩ := hb
  have he := G.property
  rw [Matrix.det_fin_two,hb] at he
  have hg : G 0 0*G 1 1-b*((M:ℤ)*G 1 0) = 1 := by linear_combination he
  have hd : ((M^2:ℕ):ℤ) ∣ (M:ℤ)*G 1 0 := by
    rw [Nat.cast_pow,sq]
    exact mul_dvd_mul_left _ hc
  have hh := h _ _ _ _ hg hd _ (div_im_pos M hz)
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [DM.neb,Int.cast_mul,Int.cast_natCast,
    show (M:ℂ)*G 1 0*(z/M) = G 1 0*z by field_simp,
    show (G 0 0:ℂ)*(z/M)+b = (G 0 0*z+M*b)/M by field_simp] at hh
  rw [hb,Int.cast_mul,Int.cast_natCast,div_right_comm,hh,mul_left_comm,← mul_assoc]
lemma scaled_of (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : Scaled k χ c := by
  intro G hb hc
  apply slash_of
  intro τ
  rw [onH,Pi.smul_apply,smul_eq_mul,onH,top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast]
  exact scaling h G hb hc τ.im_pos (NeZero.pos M)
lemma Scaled.rule (h : Scaled k χ c) : DM.Rule (M^2) k (DM.neb χ) (series c) := by
  intro a b t d hγ hc z hz
  obtain ⟨u,rfl⟩ := hc
  rw [Nat.cast_pow,sq] at hγ ⊢
  have ht : a*d - ((M:ℤ)*b)*((M:ℤ)*u) = 1 := by linear_combination hγ
  let G : DM.SL := ⟨!![a,(M:ℤ)*b;(M:ℤ)*u,d],by simp [Matrix.det_fin_two,ht]⟩
  have hh := slash_val (h G (dvd_mul_right _ _) (dvd_mul_right _ _)) ⟨_,DM.dil_pos M hz⟩
  rw [onH,Pi.smul_apply,smul_eq_mul,onH,top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast,
    coe_mk] at hh
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [show G 0 0 = a from rfl,show G 0 1 = (M:ℤ)*b from rfl,
    show G 1 0 = (M:ℤ)*u from rfl,show G 1 1 = d from rfl] at hh
  push_cast at hh ⊢
  rw [mul_div_cancel_left₀ _ hm,
    show (M:ℂ)*u*(M*z)+d = (M:ℂ)*M*u*z+d by ring,
    show (a:ℂ)*(M*z)+M*b = M*(a*z+b) by ring,
    mul_div_assoc, mul_div_cancel_left₀ _ hm] at hh
  rw [hh,DM.neb]
  ring
end GLPrime.Registry
end
end

-- Diamond.Rule
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
lemma neb_scaled (hc : c ∈ nebSpace k χ) : Scaled k χ c := by
  intro G hb ht
  have hh : (G 0 0:ZMod M)*G 1 1 = 1 := by
    have he := G.property
    rw [Matrix.det_fin_two] at he
    exact inverse_mod he ht
  let g : (ZMod M)ˣ := ⟨G 1 1,G 0 0,(mul_comm _ _).trans hh,hh⟩
  have hg : label M G = diag g := by
    apply Subtype.ext
    apply Subtype.ext
    rw [diag_eq]
    exact diag_matrix (γ:=label M G) (g:=g)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht) rfl
  rw [by_label hc.1.1.2.law hg,← dval hc.1.1,hc.2,onH_smul]
lemma neb_rule (hc : c ∈ nebSpace k χ) :
    DM.Rule (M^2) k (DM.neb χ) (series c) := (neb_scaled hc).rule
omit [NeZero M] in
lemma Scaled.law (h : Scaled k χ c) (G : DM.SL) (hG : label M G = 1) :
    onH M c ∣[(k:ℤ)] G = onH M c := by
  obtain ⟨ht,hd⟩ := DM.lower_zero G hG
  rw [h G (DM.upper_right _ hG) ht,hd,map_one,one_smul]
lemma Scaled.neb (h : Scaled k χ c) (hc : c ∈ unitPart M k) : c ∈ nebSpace k χ := by
  refine ⟨hc,fun g => ?_⟩
  let G := DM.lift (diag g)
  have he : (DM.reduce M G).val = !![(g⁻¹).val,0;0,g.val] := by
    change (label M (DM.lift (diag g))).val.val = _
    rw [DM.label_lift,diag_eq]
  have hb : (M:ℤ) ∣ G 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have ht : (M:ℤ) ∣ G 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have hd : (G 1 1:ZMod M) = g.val := by rw [← DM.reduce_apply,he]; rfl
  apply onH_inj (M:=M) (dmem hc.1 _).1 (smul_fourier hc.1.1 _)
  rw [dval hc.1,onH_smul,atG]
  exact hd ▸ h G hb ht
lemma neb_finite (hM : 5 ≤ M) (k : ℕ) (χ : DirichletCharacter ℂ M) :
    FiniteDimensional ℂ (nebSpace k χ) := by
  have := unitPart_finite hM k
  exact Module.Finite.of_injective (Submodule.inclusion
    (show nebSpace k χ ≤ unitPart M k from fun _ h => h.1)) (Submodule.inclusion_injective _)
end GLPrime.Registry
end
end

-- Diamond.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
variable {C : ℝ}
lemma weight_sq (f : ℍ → ℂ) (k : ℕ) (τ : ℍ) :
    (‖f τ‖ * τ.im ^ ((k:ℝ)/2))^2 = ‖petersson k f f τ‖ := by
  rw [mul_pow,← Real.rpow_mul_natCast τ.im_pos.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]
  simp [petersson,sq,abs_of_pos τ.im_pos]
lemma weight_slash (f : ℍ → ℂ) (k : ℕ) (G : DM.SL) (τ : ℍ) :
    ‖(f ∣[(k:ℤ)] G) τ‖ * τ.im ^ ((k:ℝ)/2) =
    ‖f (G • τ)‖ * (G • τ : ℍ).im ^ ((k:ℝ)/2) := by
  apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp
  rw [weight_sq,weight_sq,petersson_slash_SL]
lemma weight_zero (f : ℍ → ℂ) (hk : 0 < k) (hf : ∀ τ : ℍ, ‖f τ‖ * τ.im ^ ((k:ℝ)/2) ≤ C)
    (G : DM.SL) : IsZeroAtImInfty (f ∣[(k:ℤ)] G) := by
  have ht : Tendsto (fun τ : ℍ => C / τ.im ^ ((k:ℝ)/2)) atImInfty (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0 < (k:ℝ)/2)).comp
      (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun τ => norm_nonneg _) (fun τ => ?_) ht
  rw [le_div_iff₀ (by positivity),weight_slash]
  exact hf _
lemma vanishing_of (hc : Fourier c) (hk : 0 < k)
    (hb : ∀ z : ℂ, 0 < z.im → ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : Vanishing M k (onH M c) := by
  refine ⟨onH_hol hc,(scaled_of h).law,weight_zero _ hk (C:=C*M^((k:ℝ)/2)) ?_⟩
  intro τ
  have ht := hb _ (div_im_pos M τ.im_pos)
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,UpperHalfPlane.coe_im,
    Real.div_rpow τ.im_pos.le hm.le,← mul_div_assoc,div_le_iff₀ (by positivity),
    Complex.ofReal_natCast] at ht
  exact ht
lemma neb_of (hc : Fourier c) (hk : 0 < k)
    (hb : ∀ z : ℂ, 0 < z.im → ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    (hu : ∀ n : ℕ, ¬ n.Coprime M → c n = 0)
    (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : c ∈ nebSpace k χ :=
  (scaled_of h).neb ⟨⟨hc,vanishing_of hc hk hb h⟩,hu⟩
lemma principal_moderate (hc : c ∈ principal M k) : ∃ C, DM.Moderate k C (series c) := by
  obtain ⟨C,hC,ht⟩ := hc.2.global
  exact ⟨C,hC,fun z hz => (series_hol hc.1).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz),ht⟩
end GLPrime.Registry
end
end

-- Hecke.Representatives
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
section Ratio
variable {R : Type*} [Field R] [DecidableEq R]
def ratio (x y : R) := if y = 0 then none else some (x/y)
lemma ratio_cross {x y z w : R} (h : ratio x y = ratio z w) : x*w = z*y := by
  unfold ratio at h
  split_ifs at h with hy hw hw
  · simp [hy,hw]
  exact (div_eq_div_iff hy hw).mp (Option.some.inj h)
def perm (a b u v : R) : Option R → Option R
  | none => ratio v u
  | some x => ratio (b+x*v) (a+x*u)
lemma perm_injective {a b u v : R} (he : a*v-b*u=1) :
    Function.Injective (perm a b u v) := by
  rintro (_|x) (_|y) h
  · rfl
  · have hh := ratio_cross (show ratio v u = ratio (b+y*v) (a+y*u) from h)
    exact (one_ne_zero (α:=R) (by linear_combination hh - he)).elim
  · have hh := ratio_cross (show ratio v u = ratio (b+x*v) (a+x*u) from h.symm)
    exact (one_ne_zero (α:=R) (by linear_combination hh - he)).elim
  have hh := ratio_cross (show ratio (b+x*v) (a+x*u) = ratio (b+y*v) (a+y*u) from h)
  congr 1
  linear_combination hh - (x-y)*he
end Ratio
variable [Fact p.Prime]
def rearrange (p : ℕ) [Fact p.Prime] (a b u v : ℤ) (he : a*v-b*u=1) :
    Equiv.Perm (Option (ZMod p)) :=
  Equiv.ofBijective (perm (a:ZMod p) b u v)
    (Finite.injective_iff_bijective.mp (perm_injective (by
      simpa using congrArg (Int.cast (R:=ZMod p)) he)))
lemma perm_div (a b : ℤ) (ha : (a:ZMod p) ≠ 0) :
    (p:ℤ) ∣ b - a * (((b:ZMod p)/a).val:ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ ha,sub_self]
end GLPrime.Registry.Operators
end
end

-- Hecke.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [NeZero M] [NeZero p] (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
omit [NeZero M] in
lemma neb_sub (χ : DirichletCharacter ℂ M) (hu : ((M^2:ℕ):ℤ) ∣ u) (v i : ℤ) :
    neb χ (v-u*i) = neb χ v := by
  have hd : (M:ℤ) ∣ u := dvd_trans (by rw [Nat.cast_pow,sq]; exact dvd_mul_right _ _) hu
  rw [neb,neb,Int.cast_sub,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,
    zero_mul,sub_zero]
include h he hu hz
omit [NeZero M] in
lemma finite_to_finite (j i : ℕ) {t : ℤ} (ht : (b+j*v)-(a+j*u)*i = p*t) :
    F ((j+(a*z+b)/(u*z+v))/p) =
      neb χ v * (u*z+v)^k * F ((i+z)/p) := by
  have hδ : (a+j*u)*(v-u*i)-t*((p:ℤ)*u)=1 := by linear_combination he + u*ht
  have hh := h _ _ _ _ hδ (dvd_mul_of_dvd_right hu _) _
    (shr_pos p (by simpa using hz : 0 < ((i:ℂ)+z).im))
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (b:ℂ)+j*v-(a+j*u)*i = p*t := by exact_mod_cast ht
  rw [neb_sub χ hu] at hh
  push_cast at hh
  rw [show (p:ℂ)*u*((i+z)/p)+(v-u*i) = u*z+v by field_simp; ring] at hh
  rw [← hh]
  congr 1
  have h₁ := raw_ne he hz
  rw [eq_div_iff h₁,div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ h₁]
  field_simp
  linear_combination hh'
omit [NeZero M] in
lemma finite_to_infty (j : ℕ) {t : ℤ} (ht : a+j*u = p*t) :
    F ((j+(a*z+b)/(u*z+v))/p) =
      neb χ v * (u*z+v)^k * (χ p * (p:ℂ)^k * F (p*z)) := by
  have hδ : t*((p:ℤ)*v)-(b+j*v)*u=1 := by linear_combination he - v*ht
  have hh := h _ _ _ _ hδ hu _ (dil_pos p hz)
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (a:ℂ)+j*u = p*t := by exact_mod_cast ht
  rw [neb] at hh
  push_cast at hh
  rw [map_mul] at hh
  rw [show (u:ℂ)*(p*z)+p*v = p*(u*z+v) by ring,mul_pow] at hh
  rw [show (j+(a*z+b)/(u*z+v))/p =
    (t*(p*z)+(b+j*v))/(p*(u*z+v)) by
      have h₁ := raw_ne he hz
      rw [mul_comm (p:ℂ) (u*z+v),← div_div,add_div_eq_mul_add_div _ _ h₁]
      congr 2
      linear_combination z*hh',hh,neb]
  ring
end GLPrime.Registry.Operators
end
end

-- Hecke.Infty
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [NeZero M] [NeZero p] (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
include h he hu hz
omit [NeZero M] in
lemma infty_to_finite (i : ℕ) {t : ℤ} (ht : v-u*i = p*t) :
    χ p * (p:ℂ)^k * F (p*((a*z+b)/(u*z+v))) =
      neb χ v * (u*z+v)^k * F ((i+z)/p) := by
  have hδ : ((p:ℤ)*a)*t-(b-a*i)*u=1 := by linear_combination he - a*ht
  have hh := h _ _ _ _ hδ hu _
    (shr_pos p (by simpa using hz : 0 < ((i:ℂ)+z).im))
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (v:ℂ)-u*i = p*t := by exact_mod_cast ht
  have hχ : χ p * neb χ t = neb χ v := by
    rw [← neb_sub χ hu v i,ht,neb,neb,Int.cast_mul,Int.cast_natCast,map_mul]
  push_cast at hh
  rw [show (p:ℂ)*a*((i+z)/p)+(b-a*i)=a*z+b by field_simp; ring,
    show (u:ℂ)*((i+z)/p)+t=(u*z+v)/p by field_simp;linear_combination -hh',
    div_div_eq_mul_div,mul_comm _ (p:ℂ),mul_div_assoc,div_pow] at hh
  rw [hh,← hχ]
  field_simp
omit [NeZero M] in
lemma infty_to_infty (hc : p.Coprime M) {t : ℤ} (ht : u = (p:ℤ)*t) :
    χ p * (p:ℂ)^k * F (p*((a*z+b)/(u*z+v))) =
      neb χ v * (u*z+v)^k * (χ p * (p:ℂ)^k * F (p*z)) := by
  have hδ : a*v-((p:ℤ)*b)*t=1 := by rw [ht] at he;linear_combination he
  have hd : ((M^2:ℕ):ℤ) ∣ t := by
    rw [ht] at hu
    exact (hc.pow_right 2).isCoprime.symm.dvd_of_dvd_mul_left hu
  have hh := h _ _ _ _ hδ hd _ (dil_pos p hz)
  push_cast at hh
  rw [show (t:ℂ)*(p*z)+v=u*z+v by rw [ht,Int.cast_mul,Int.cast_natCast];ring,
    show (a:ℂ)*(p*z)+p*b=p*(a*z+b) by ring,mul_div_assoc] at hh
  rw [hh]
  ring
end GLPrime.Registry.Operators
end
end

-- Hecke.Permutation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [Fact p.Prime]
def branch (p k : ℕ) (χ : DirichletCharacter ℂ M) (F : ℂ → ℂ) (z : ℂ) :
    Option (ZMod p) → ℂ
  | none => χ p * (p:ℂ)^k * F (p*z)
  | some j => F ((j.val+z)/p)
lemma branch_law (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
    (hc : p.Coprime M) (x : Option (ZMod p)) :
    branch p k χ F ((a*z+b)/(u*z+v)) x =
      neb χ v * (u*z+v)^k * branch p k χ F z (rearrange p a b u v he x) := by
  change _ = _ * branch p k χ F z (perm (a:ZMod p) b u v x)
  cases x with
  | none =>
    rw [perm,ratio]
    split
    · rename_i h₀
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
      exact infty_to_infty h he hu hz hc ht
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div u v h₀
    exact infty_to_finite h he hu hz _ ht
  | some j =>
    rw [perm]
    have hi (s t : ℤ) : (s:ZMod p)+j*t = ↑(s+j.val*t) := by simp
    rw [hi,hi,ratio]
    split
    · rename_i h₀
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
      exact finite_to_infty h he hu hz _ ht
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div (a+j.val*u) (b+j.val*v) h₀
    exact finite_to_finite h he hu hz _ _ ht
theorem sum_rule (h : Rule (M^2) k (neb χ) F) (hc : p.Coprime M) :
    Rule (M^2) k (neb χ) (fun z => ∑ x, branch p k χ F z x) := by
  intro a b u v he hu z hz
  dsimp only
  rw [← Equiv.sum_comp (rearrange p a b u v he) (branch p k χ F z),mul_sum]
  exact sum_congr rfl fun x _ => branch_law h he hu hz hc x
end GLPrime.Registry.Operators
end
end

-- Hecke.Apply
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
def apply (k p : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :=
  thin p c + (χ p * (p:ℂ)^(k-1)) • DM.stretch p c
lemma at_n (k p : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) (n : ℕ) :
    apply k p χ c n = c (p*n) + if p ∣ n then χ p * (p:ℂ)^(k-1)*c (n/p) else 0 := by
  simp [apply,thin,DM.stretch,mul_ite]
lemma support [NeZero M] (hc : c ∈ nebSpace k χ) (h : p.Coprime M) (n : ℕ)
    (hn : ¬ n.Coprime M) : apply k p χ c n = 0 := by
  rw [at_n,hc.1.2 _ (fun ht => hn (Nat.coprime_mul_iff_left.mp ht).2),zero_add]
  split
  · rename_i hd
    rw [hc.1.2 _ (fun ht => hn (by simpa [Nat.mul_div_cancel' hd] using h.mul_left ht)),mul_zero]
  rfl
lemma fourier [NeZero p] (hc : Fourier c) (k : ℕ) (χ : DirichletCharacter ℂ M) :
    Fourier (apply k p χ c) := add_fourier (hc.thin p) (smul_fourier (hc.stretch p) (χ p * (p:ℂ)^(k-1)))
lemma formula [NeZero p] (hc : Fourier c) (hk : 0 < k) (χ : DirichletCharacter ℂ M)
    (hz : 0 < z.im) :
    (p:ℂ) * series (apply k p χ c) z = ∑ x, branch p k χ (series c) z x := by
  have hh : series (apply k p χ c) z =
      series (thin p c) z + (χ p * (p:ℂ)^(k-1)) * raise p (series c) z := by
    refine HasSum.tsum_eq ?_
    refine (((hc.thin p _ hz).hasSum).add
      ((stretch_sum hc p hz).mul_left (χ p * (p:ℂ)^(k-1)))).congr_fun fun n => ?_
    simp only [apply,term,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  have ha : (p:ℂ) * (p:ℂ)^(k-1) = (p:ℂ)^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [hh,Fintype.sum_option]
  change _ = χ p * (p:ℂ)^k * raise p (series c) z + ∑ j : ZMod p, lower p (series c) (j.val+z)
  rw [trace_thin hc p hz,← ha]
  ring
lemma rule [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k) (hp : p.Prime) (h : p.Coprime M) :
    Rule (M^2) k (neb χ) (series (apply k p χ c)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a b u v he hu z hz
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [formula hc.1.1.1 hk χ (raw_pos he hz),mul_left_comm (p:ℂ),formula hc.1.1.1 hk χ hz]
  exact sum_rule (neb_rule hc) h _ _ _ _ he hu _ hz
end GLPrime.Registry.Operators
end
end

end Ogp01AnglesFixedProof
end SignedDelta

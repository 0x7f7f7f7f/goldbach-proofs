import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup020LinearGroup
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup028ActiveTest
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup026Direction

section zTorusFourier

/-! Multiplicative inversion with normalized Fourier coefficients. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {E : Type} [Field E] [Fintype E]

def coeff (f : Eˣ → ℂ) (χ : MulChar E ℂ) : ℂ := mellin χ f / Fintype.card Eˣ

lemma card_ne (E : Type) [Field E] [Fintype E] : (Fintype.card Eˣ:ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma coeff_one (f : Eˣ → ℂ) (hz : ∑ z, f z=0) : coeff f 1=0 := by
  simp only [coeff,mellin,MulChar.one_apply (Units.isUnit _),one_mul,hz,zero_div]

variable [Fintype (MulChar E ℂ)]

lemma coeff_invert (f : Eˣ → ℂ) (z : Eˣ) :
    (∑ χ : MulChar E ℂ, χ (z:E)*coeff f χ)=f z := by
  simp only [coeff,← mul_div_assoc,← sum_div]
  rw [inversion,← Nat.card_eq_fintype_card,MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card,mul_div_cancel_left₀ _ (card_ne E)]

lemma coeff_sum (f : Eˣ → ℂ) : ∑ χ, coeff f χ=f 1 := by simpa using coeff_invert f 1

lemma coeff_parseval (f : Eˣ → ℂ) (hi : ∀ z, f z⁻¹=f z) :
    (∑ χ, coeff f χ ^ 2)=(∑ z, f z ^ 2) / Fintype.card Eˣ := by
  have e (χ : MulChar E ℂ) : coeff f χ ^ 2 =
      (∑ z : Eˣ, χ (↑z⁻¹:E) * coeff f χ * f z) / Fintype.card Eˣ := by
    rw [sq]
    conv => lhs; rhs; unfold coeff mellin
    rw [← mul_div_assoc,mul_sum]
    exact congrArg (· / (Fintype.card Eˣ:ℂ)) (sum_congr rfl fun z _ => by ring)
  simp only [e,← sum_div]
  rw [sum_comm]
  simp only [← sum_mul,coeff_invert,hi,sq]

end DSWBlock.Lin

end

end zTorusFourier

section zIntegralModes

/-! Restricting a complex representation to the nonsplit torus.
Fourier coefficients of its character are dimensions of invariant spaces
after twisting by the inverse character. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V}

def twisted (ρ : Representation ℂ (Lin K) V) (α : Eˣ →* Lin K) (χ : MulChar E ℂ) :
    Representation ℂ Eˣ V where
  toFun z := χ (↑z⁻¹:E) • ρ (α z)
  map_one' := by simp
  map_mul' z w := by
    simp only [mul_inv,Units.val_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (χ _)]

omit [Fintype K] [Algebra K E] [Module.Finite K E] in
lemma torus_mult (ρ : Representation ℂ (Lin K) V) (α : Eˣ →* Lin K) (χ : MulChar E ℂ) :
    mellin χ (fun z => ρ.character (α z)) =
      Fintype.card Eˣ * (Module.finrank ℂ (twisted ρ α χ).invariants:ℂ) := by
  rw [← char_sum,mellin]
  refine sum_congr rfl fun z _ => ?_
  change _=(LinearMap.trace ℂ V) (χ (↑z⁻¹:E) • ρ (α z))
  rw [map_smul,smul_eq_mul]
  rfl

namespace Basis
variable (B : Basis K E)

omit [Module.Finite K E] [Fintype E] in
lemma restrict_sum (χ : MulChar E ℂ) :
    ∃ n : ℕ, ∑ u : Kˣ, χ (↑(incl K E u)⁻¹:E) = Fintype.card Kˣ * (n:ℂ) := by
  by_cases he : ∀ u, χ (↑(incl K E u)⁻¹:E) = 1
  · exact ⟨1,by simp only [he,sum_const,card_univ,nsmul_eq_mul,Nat.cast_one]⟩
  push Not at he
  obtain ⟨u,hu⟩ := he
  let f : Kˣ → ℂ := fun v => χ (↑(incl K E v)⁻¹:E)
  have h : f u * ∑ v, f v = ∑ v, f v := by
    rw [mul_sum,← Equiv.sum_comp (Equiv.mulLeft u) f]
    exact sum_congr rfl (fun v _ => by
      change f u*f v=f (u*v)
      simp [f,mul_comm])
  refine ⟨0,?_⟩
  rw [Nat.cast_zero,mul_zero]
  exact (mul_eq_zero.mp (show (f u-1)*∑ v, f v=0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hu)

include B in
lemma ext_card : (Fintype.card Eˣ:ℂ) =
    ((Fintype.card K:ℂ)+1)*Fintype.card Kˣ := by
  rw [units_cast E,B.deg.card,Nat.cast_pow,units_cast K]
  ring

lemma integral (h : Cusp ρ) (χ : MulChar E ℂ) : ∃ n : ℤ, coeff (B.deficit ρ) χ = n := by
  obtain ⟨a,ha⟩ := restrict_sum (K:=K) χ
  let b := Module.finrank ℂ (twisted ρ B.tor χ).invariants
  refine ⟨(a:ℤ)*mult ρ-b,?_⟩
  have hv := torus_mult ρ B.tor χ
  change mellin χ _=Fintype.card Eˣ * (b:ℂ) at hv
  rw [coeff,div_eq_iff (card_ne E)]
  simp only [mellin,B.explicit h,mul_sub,sum_sub_distrib,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [show (∑ u : Eˣ, χ (↑u⁻¹:E)*ρ.character (B.tor u))=_ from hv]
  simp only [mul_ite,mul_zero]
  rw [rational_sum (K:=K) (fun z : Eˣ =>
    χ (↑z⁻¹:E)*(((Fintype.card K:ℂ)+1)*mult ρ)),← sum_mul,ha,B.ext_card]
  ring

end Basis
end DSWBlock.Lin

end

end zIntegralModes

section zTorusMass

/-! The normalized coefficients have total absolute value at most two.
The split torus invariants consequently form a line. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin

lemma integral_norm {z : ℂ} (h : ∃ n : ℤ, z=n) : ‖z‖ ≤ (z^2).re := by
  obtain ⟨n,rfl⟩ := h
  rw [← Int.cast_pow,Complex.intCast_re,Complex.norm_intCast]
  have hn : |n| ≤ n^2 := by
    rw [← sq_abs]
    rcases eq_or_ne n 0 with rfl|h
    · simp
    have h₁ : 1 ≤ |n| := by have := abs_pos.mpr h; omega
    nlinarith
  exact_mod_cast hn

namespace Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} [ρ.IsIrreducible] {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

lemma coeff_norm [Fintype (MulChar E ℂ)] (ho : Odd (Fintype.card K)) (h : Cusp ρ) :
    ∑ χ, ‖coeff (B.deficit ρ) χ‖ ≤ 2 := by
  refine (sum_le_sum (fun χ _ => integral_norm (B.integral h χ))).trans ?_
  rw [← Complex.re_sum,coeff_parseval _ (B.deficit_inv h),B.deficit_square ho h,
    mul_div_cancel_right₀ _ (card_ne E)]
  simp

include B in
lemma mult_one (ho : Odd (Fintype.card K)) (h : Cusp ρ) (hv : Eig g μ ρ v) :
    mult ρ=1 := by
  let := Fintype.ofFinite (MulChar E ℂ)
  have hm : ‖∑ χ, coeff (B.deficit ρ) χ‖ ≤ 2 :=
    (norm_sum_le _ _).trans (B.coeff_norm ho h)
  rw [coeff_sum,B.deficit_one,norm_mul,Complex.norm_ofNat,Complex.norm_natCast] at hm
  have hn := hv.mult_pos
  have : (mult ρ:ℝ) ≤ 1 := by linarith
  exact Nat.le_antisymm (by exact_mod_cast this) hn

lemma expansion (ho : Odd (Fintype.card K)) (h : Cusp ρ) (hv : Eig g μ ρ v)
    [Fintype (MulChar E ℂ)] :
    ∃ c : MulChar E ℂ → ℂ, c 1=0 ∧ (∑ χ, ‖c χ‖) ≤ 2 ∧
      ∀ z : Eˣ, B.weight ρ id z = -(∑ χ : MulChar E ℂ, χ z*c χ) := by
  exact ⟨coeff (B.deficit ρ),coeff_one _ (B.deficit_sum ho h hv),B.coeff_norm ho h,
    fun z => by rw [coeff_invert,deficit,neg_neg]⟩

end Basis
end DSWBlock.Lin

end

end zTorusMass

section zMixedWeight

/-! Only characters trivial on scalar matrices contribute to the deficit. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

lemma deficit_scalar (h : Cusp ρ) (u : Kˣ) (z : Eˣ) :
    B.deficit ρ (incl K E u*z)=B.deficit ρ z := by
  have he : (bar K E) (incl K E u:E)=incl K E u := bar_scalar (u:K)
  rw [B.explicit h,B.explicit h,map_mul,B.tor_incl,h.scalar,Units.val_mul,map_mul,he,
    mul_right_inj' (incl K E u).ne_zero]

lemma deficit_coeff (h : Cusp ρ) (χ : MulChar E ℂ) :
    coeff (B.deficit ρ) χ =
      (∑ z : Eˣ, χ (z:E)*B.deficit ρ z)/Fintype.card Eˣ := by
  rw [coeff,mellin,← Equiv.sum_comp (Equiv.inv Eˣ) (fun z => χ (z:E)*B.deficit ρ z)]
  simp only [Equiv.inv_apply,B.deficit_inv h]

lemma coeff_scalar (h : Cusp ρ) (χ : MulChar E ℂ) (hc : coeff (B.deficit ρ) χ ≠ 0) :
    ScalarTrivial K χ := by
  intro u
  apply mul_right_cancel₀ hc
  rw [one_mul,B.deficit_coeff h,← mul_div_assoc,mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft (incl K E u))
    (fun z => χ (z:E)*B.deficit ρ z)]
  refine sum_congr rfl fun z _ => ?_
  change χ (incl K E u:E)*_=χ ((incl K E u*z:Eˣ):E)*B.deficit ρ (incl K E u*z)
  rw [B.deficit_scalar h,Units.val_mul,map_mul,mul_assoc]

lemma weight_ray [ρ.IsIrreducible] (ho : Odd (Fintype.card K)) (h : Cusp ρ)
    (hv : Eig g μ ρ v) (a : E) [Fintype (MulChar E ℂ)] :
    (∑ w : Eˣ, if (bar K E) ((w:E)*a)=w*a then B.weight ρ id w else 0) =
      -(Fintype.card Kˣ:ℂ)*(∑ χ : MulChar E ℂ, χ a * coeff (B.deficit ρ) χ) := by
  by_cases ha : a=0
  · have ht := B.deficit_sum ho h hv
    simp only [deficit,sum_neg_distrib,neg_eq_zero] at ht
    simp [ha,ht,MulChar.map_zero]
  rw [← Equiv.sum_comp (Equiv.inv Eˣ) (fun w =>
    if (bar K E) ((w:E)*a)=w*a then B.weight ρ id w else 0)]
  have he (w : Eˣ) : (if (bar K E) ((↑w⁻¹:E)*a)=↑w⁻¹*a then B.weight ρ id w⁻¹ else 0) =
      -(B.deficit ρ w * ray K (w:E) a) := by
    rw [ray_eq K w.ne_zero ha,← B.deficit_inv h,deficit,Units.val_inv_eq_inv_val,
      div_eq_inv_mul,ind]
    split <;> ring
  simp only [Equiv.inv_apply,he,sum_neg_distrib,neg_mul,neg_inj]
  conv => lhs; arg 2; ext w; rw [← coeff_invert (B.deficit ρ) w]
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  by_cases hc : coeff (B.deficit ρ) χ=0
  · simp [hc]
  rw [← mul_assoc,← ray_pair (B.coeff_scalar h χ hc),sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end DSWBlock.Lin.Basis

end

end zMixedWeight

section zMixedKey

/-! Eliminating the diagonal parameter in the product of the two tori. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

lemma tor_left (w : Eˣ) : (algebraMap K E) (B.tor w).val.a*(B.r-(bar K E) B.r)=(w:E)*B.r-(bar K E) w*(bar K E) B.r := by
  have he := (B.tor_form w).1
  have hf := congrArg (bar K E) he
  rw [map_add,map_mul,bar_scalar,bar_scalar,map_mul] at hf
  linear_combination he - hf

lemma tor_right (w : Eˣ) : (algebraMap K E) (B.tor w).val.d*(B.r-(bar K E) B.r)=(bar K E) w*B.r-(w:E)*(bar K E) B.r := by
  have he := (B.tor_form w).2
  have hf := congrArg (bar K E) he
  rw [map_add,map_mul,bar_scalar,bar_scalar] at hf
  linear_combination B.r*hf - ((bar K E) B.r)*he

lemma tor_trace_shift (w : Eˣ) (t : Kˣ) :
    (algebraMap K E) (tr (scale t*B.tor w))*(B.r-(bar K E) B.r)=
      (algebraMap K E) (t:K)*((w:E)*B.r-(bar K E) w*(bar K E) B.r)+((bar K E) w*B.r-(w:E)*(bar K E) B.r) := by
  rw [← B.tor_left,← B.tor_right,← mul_assoc,← add_mul,← map_mul,← map_add]
  simp [tr,Arr.dil]

lemma tor_trace_eq (w z : Eˣ) :
    let t := (detU (B.tor z))⁻¹
    (algebraMap K E) (tr (scale t*B.tor (w*z)))=(w:E)+(bar K E) w ↔
      (bar K E) ((w:E)*mixedVal K B.r z)=w*mixedVal K B.r z := by
  dsimp only
  have hn := sub_ne_zero.mpr B.away.symm
  have hz := (map_ne_zero_iff _ (bar K E).injective).mpr z.ne_zero
  rw [← mul_left_inj' hn,B.tor_trace_shift,Units.val_inv_eq_inv_val,map_inv₀,B.tor_det,
    Units.val_mul,map_mul,mixedVal,map_mul,map_add,map_mul,map_mul,map_sub,map_sub,map_one,
    map_inv₀,B.deg.invol,B.deg.invol]
  have hu := z.ne_zero
  field_simp
  constructor <;> intro e <;> linear_combination e

lemma key_scaled (w z : Eˣ) (t : Kˣ) :
    B.key w=(detU (scale t*B.tor (w*z)),tr (scale t*B.tor (w*z))) ↔
      t=(detU (B.tor z))⁻¹ ∧ (bar K E) ((w:E)*mixedVal K B.r z)=w*mixedVal K B.r z := by
  have he : detU (scale t*B.tor (w*z))=detU (B.tor w) ↔ t=(detU (B.tor z))⁻¹ := by
    have he : detU (scale t*B.tor (w*z))=detU (B.tor w)*(t*detU (B.tor z)) := by
      apply Units.ext
      rw [map_mul]
      simp [Arr.dil,mul_left_comm]
      left
      simp [Arr.det]
    rw [he,eq_inv_iff_mul_eq_one]
    simpa only [mul_one] using (mul_right_inj (detU (B.tor w)) (b:=t*detU (B.tor z)) (c:=1))
  rw [key,Prod.mk.injEq,eq_comm (a:=detU (B.tor w)),he]
  refine and_congr_right fun ht => ?_
  subst t
  rw [← (algebraMap K E).injective.eq_iff,B.tor_tr,eq_comm]
  exact B.tor_trace_eq w z

end DSWBlock.Lin.Basis

end

end zMixedKey

section zMixedClass

/-! Cuspidal character on products of elements from the split and nonsplit tori. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

lemma mixed_class (h : Cusp ρ) (t : Kˣ) (z : Eˣ) :
    ρ.character (scale t*B.tor z)=
      cls ρ (detU (scale t*B.tor z)) (tr (scale t*B.tor z)) +
        (if (bar K E) (z:E)=z then (if t=1 then (Fintype.card K:ℂ)*mult ρ else 0) else 0) := by
  by_cases hz : (bar K E) (z:E)=z
  · rw [ite_eq_left hz]
    obtain ⟨u,rfl⟩ := (rational _).mp hz
    have hd : detU (scale t*center u)=t*u*u := Units.ext (by
      rw [detU_coe,Units.val_mul,Units.val_mul,Units.val_mul,Arr.det_mul]
      simp [Arr.dil,Arr.scalar,Arr.det,mul_assoc])
    have ht : tr (scale t*center u)=((t*u:Kˣ):K)+u := by simp [tr,Arr.dil,Arr.scalar]
    rw [B.tor_incl,hd,ht,h.cls_pair,← center_comm,h.scalar,h.diag,h.dimension,units_cast]
    simp only [mul_eq_right]
    split <;> ring
  rw [ite_eq_right hz,add_zero]
  exact char_big _ (by simp [Arr.dil,B.big_tor hz])

def joint (ρ : Representation ℂ (Lin K) V) :=
  ∑ w : Eˣ, ∑ t : Kˣ, ρ.character (scale t*B.tor w)

def productRoots (ρ : Representation ℂ (Lin K) V) :=
  ∑ w : Eˣ, ∑ t : Kˣ,
    ∑ r ∈ B.fiber (detU (scale t*B.tor w),tr (scale t*B.tor w)), B.weight ρ id r

lemma joint_eq (ho : Odd (Fintype.card K)) (h : Cusp ρ) :
    2*B.joint ρ = B.productRoots ρ+2*Fintype.card Kˣ*Fintype.card K*mult ρ := by
  have hx (w : Eˣ) (t : Kˣ) : 2*ρ.character (scale t*B.tor w) =
      (∑ r ∈ B.fiber (detU (scale t*B.tor w),tr (scale t*B.tor w)), B.weight ρ id r) +
        (if (bar K E) (w:E)=w then (if t=1 then 2*((Fintype.card K:ℂ)*mult ρ) else 0) else 0) := by
    rw [B.mixed_class h,← B.sum_fiber ho h id rfl,id_eq,mul_add]
    split_ifs <;> simp
  simp only [joint,productRoots,mul_sum,hx,sum_add_distrib,← ite_sum_zero,sum_ite_eq',
    mem_univ,ite_true]
  rw [rational_sum (K:=K) (E:=E) (fun _ => 2*((Fintype.card K:ℂ)*mult ρ)),sum_const,
    card_univ,nsmul_eq_mul]
  ring

omit [FiniteDimensional ℂ V] in
lemma roots_eq (ρ : Representation ℂ (Lin K) V) :
    B.productRoots ρ = ∑ z : Eˣ, ∑ w : Eˣ,
      if (bar K E) ((w:E)*mixedVal K B.r z)=w*mixedVal K B.r z then B.weight ρ id w else 0 := by
  let f (u w : Eˣ) := ∑ t : Kˣ, if B.key w=(detU (scale t*B.tor u),
    tr (scale t*B.tor u)) then B.weight ρ id w else 0
  have he : B.productRoots ρ = ∑ w, ∑ u, f u w := by
    rw [sum_comm]
    simp only [productRoots,fiber,sum_filter,f]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,sum_comm (f:=fun (z w : Eˣ) => if (bar K E) ((w:E)*mixedVal K B.r z)=w*mixedVal K B.r z
    then B.weight ρ id w else 0)]
  refine sum_congr rfl fun w _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft w) (fun u => f u w)]
  change (∑ z, f (w*z) w)=_
  simp only [f,B.key_scaled,ite_and,sum_ite_eq',mem_univ,ite_true]

end DSWBlock.Lin.Basis

end

end zMixedClass

section zJointBound

/-! Trace bound for the mixed operator on a cuspidal representation. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

variable [ρ.IsIrreducible]

lemma joint_roots_bound (ho : Odd (Fintype.card K)) (h : Cusp ρ) (hv : Eig g μ ρ v) :
    ‖B.productRoots ρ‖ ≤ Fintype.card Kˣ*(3*(Fintype.card K:ℝ)*2) := by
  let := Fintype.ofFinite (MulChar E ℂ)
  rw [B.roots_eq]
  simp only [B.weight_ray ho h hv,← mul_sum,norm_mul,norm_neg,Complex.norm_natCast]
  gcongr
  rw [sum_comm]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.coeff_norm ho h)
    (show 0 ≤ 3*(Fintype.card K:ℝ) by positivity))
  rw [mul_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [← sum_mul,norm_mul]
  by_cases hc : coeff (B.deficit ρ) χ=0
  · simp [hc]
  have hn : χ ≠ 1 := by
    intro e
    apply hc
    rw [e,coeff_one _ (B.deficit_sum ho h hv)]
  exact mul_le_mul_of_nonneg_right
    (mixed_bound ho B.deg B.away hn (B.coeff_scalar h χ hc)) (norm_nonneg _)

lemma joint_bound (ho : Odd (Fintype.card K)) (h : Cusp ρ) (hv : Eig g μ ρ v) :
    ‖B.joint ρ‖ ≤ Fintype.card Kˣ*(4*(Fintype.card K:ℝ)) := by
  have he := (congrArg norm (B.joint_eq ho h)).le.trans (norm_add_le ..)
  rw [B.mult_one ho h hv,Nat.cast_one,mul_one,norm_mul,norm_mul,norm_mul,
    Complex.norm_ofNat,Complex.norm_natCast,Complex.norm_natCast] at he
  linarith [B.joint_roots_bound ho h hv]

include B in
lemma eval_adj (ho : Odd (Fintype.card K)) (h : Cusp ρ) (hv : Eig g μ ρ v) (a : Lin K) :
    ∑ t, ρ (scale t*a) v = (∑ t, ρ.character (scale t*a)) • v := by
  have hs : ℂ ∙ v = (splitRep ρ).invariants :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.diagonal))
      ((finrank_span_singleton hv.ne).trans (B.mult_one ho h hv).symm)
  have hp := adj_mem ρ a v
  rw [← hs,adjOp,LinearMap.sum_apply] at hp
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hp
  have hx : Eig a c ρ v := ⟨hv.ne,hv.central,hv.diagonal,hv.average,hc.symm⟩
  rw [hx.trace (B.mult_one ho h hv),hc]

theorem joint_eval (ho : Odd (Fintype.card K)) (h : Cusp ρ) (hv : Eig g μ ρ v) :
    (∑ t, ∑ w : Eˣ, ρ (scale t*B.tor w) v) = B.joint ρ • v := by
  rw [sum_comm,joint,sum_smul]
  exact sum_congr rfl fun _ _ => B.eval_adj ho h hv _

end DSWBlock.Lin.Basis

end

end zJointBound

section zMixedOrbit

/-! Translation orbits on the quotient by the nonsplit torus. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

variable {f : Lin K → ℂ}

omit [Fintype E] in
lemma coord_ne (g : Lin K) : (algebraMap K E) g.val.c*B.r+(algebraMap K E) g.val.d ≠ 0 := by
  intro e
  obtain ⟨hd,hc⟩ := linear_indep B.away (by rw [add_comm] at e; exact e)
  exact det_ne g (by simp [Arr.det,hc,hd])

def den (g : Lin K) : Eˣ := Units.mk0 _ (B.coord_ne g)

lemma den_inj {a b : Lin K} (h : B.den a=B.den b) : a.val.c=b.val.c ∧ a.val.d=b.val.d := by
  have he : coords B.r (a.val.d,a.val.c)=coords (K:=K) B.r (b.val.d,b.val.c) := by
    simp only [coords,add_comm ((algebraMap K E) a.val.d),add_comm ((algebraMap K E) b.val.d)]
    exact congrArg Units.val h
  simpa [and_comm] using (B.deg.coords_bij B.away).injective he

omit [Fintype E] in
lemma den_one : B.den 1=1 := Units.ext (by simp [den])

lemma den_tor (g : Lin K) (w : Eˣ) : B.den (g*B.tor w)=B.den g*w := by
  obtain ⟨ha,hc⟩ := B.tor_form w
  apply Units.ext
  simp only [den,Units.val_mk0,Units.val_mul,Arr.mul_c,Arr.mul_d,map_add,map_mul]
  linear_combination (algebraMap K E) g.val.c*ha+(algebraMap K E) g.val.d*hc

def push (f : Lin K → ℂ) (a : Lin K) := ∑ w, f (a*B.tor w)

lemma push_tor (f : Lin K → ℂ) (a : Lin K) (z : Eˣ) : B.push f (a*B.tor z)=B.push f a := by
  simp only [push,mul_assoc,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft z) (fun w => f (a*B.tor w))

def ratioU (a : Lin K) := detU a/detU (B.tor (B.den a))

lemma push_scale (hf : Orbit f) (a : Lin K) : B.push f a=B.push f (scale (B.ratioU a)) := by
  let z := (B.den a)⁻¹
  let g := a*B.tor z
  have hg : B.den g=B.den 1 := by rw [B.den_one,B.den_tor]; exact mul_inv_cancel _
  obtain ⟨hc,hd⟩ := B.den_inj hg
  change g.val.c=0 at hc
  change g.val.d=1 at hd
  have he : ratioU B a=detU g := by
    apply Units.ext
    rw [ratioU,div_eq_mul_inv]
    have inv : detU (B.tor z)=(detU (B.tor (B.den a)))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      apply Units.ext
      rw [Units.val_mul,detU_coe,detU_coe,← Arr.det_mul,← Units.val_mul,← map_mul]
      simp [z]
    rw [← inv,Units.val_mul,detU_coe,detU_coe,detU_coe]
    simp [g]
  have hx : g=shift g.val.b*scale (B.ratioU a) := by
    rw [he]
    apply Units.ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.dil,Arr.upper,Arr.det,hc,hd]
  rw [← B.push_tor f a z,show a*B.tor z=g from rfl,hx]
  simp only [push,mul_assoc,hf.underShift]

end DSWBlock.Lin.Basis

end

end zMixedOrbit

section zMobiusAction

/-! The projective action, with the affine chart represented by some x
and the point at infinity by none. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
abbrev Pt (K : Type) := Option K

variable {K : Type} [Field K]

def column : Pt K → K × K
  | none => (1,0)
  | some x => (x,1)

def proj (v : K × K) : Pt K := if v.2=0 then none else some (v.1/v.2)

def rescale (u : Kˣ) (v : K × K) : K × K := (u*v.1,u*v.2)

@[simp] lemma proj_column (p : Pt K) : proj (column p)=p := by
  cases p <;> simp [proj,column]

lemma column_ne (p : Pt K) : column p ≠ 0 := by
  cases p <;> simp [column,Prod.mk_eq_zero]

@[simp] lemma proj_rescale (u : Kˣ) (v : K × K) : proj (rescale u v)=proj v := by
  simp [proj,rescale,mul_div_mul_left _ _ u.ne_zero]

lemma act_rescale (A : Arr K) (u : Kˣ) (v : K × K) :
    A.act (rescale u v) = rescale u (A.act v) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.act,rescale] <;> ring

lemma normalize {v : K × K} (hv : v ≠ 0) : ∃ u : Kˣ, rescale u (column (proj v))=v := by
  obtain ⟨x,y⟩ := v
  by_cases hy : y=0
  · subst y
    have hx : x ≠ 0 := fun h => hv (by rw [h];rfl)
    exact ⟨Units.mk0 _ hx,by simp [proj,rescale,column]⟩
  exact ⟨Units.mk0 _ hy,by simp [proj,rescale,column,hy]; field_simp⟩

lemma act_ne (g : Lin K) {v : K × K} (hv : v ≠ 0) : g.val.act v ≠ 0 := by
  intro he
  have h := congrArg (g⁻¹).val.act he
  rw [← Arr.act_mul,Units.inv_mul,Arr.act_one] at h
  exact hv (h.trans (by simp [Arr.act]))

def mob (g : Lin K) (p : Pt K) := proj (g.val.act (column p))

lemma mob_proj (g : Lin K) {v : K × K} (hv : v ≠ 0) : mob g (proj v)=proj (g.val.act v) := by
  obtain ⟨u,hu⟩ := normalize hv
  rw [← hu,mob,proj_rescale,proj_column,act_rescale,proj_rescale]

lemma mob_mul (g h : Lin K) (p : Pt K) : mob (g*h) p = mob g (mob h p) := by
  change proj ((g*h).val.act (column p)) = mob g (proj (h.val.act (column p)))
  rw [Units.val_mul,Arr.act_mul,mob_proj g (act_ne h (column_ne _))]

@[simp] lemma mob_one (p : Pt K) : mob (1 : Lin K) p=p := by simp [mob]

def perm (g : Lin K) : Equiv.Perm (Pt K) where
  toFun := mob g
  invFun := mob g⁻¹
  left_inv _ := by rw [← mob_mul,inv_mul_cancel,mob_one]
  right_inv _ := by rw [← mob_mul,mul_inv_cancel,mob_one]

lemma mob_inj (g : Lin K) : Function.Injective (mob g) := (perm g).injective

@[simp] lemma mob_center (u : Kˣ) (p : Pt K) : mob (center u) p=p := by
  have he : (center u).val.act (column p)=rescale u (column p) := by
    simp [Arr.act,Arr.scalar,rescale]
  rw [mob,he,proj_rescale,proj_column]

@[simp] lemma mob_scale_top (u : Kˣ) : mob (scale u) none=none := by
  simp [mob,proj,column,Arr.act,Arr.dil]

@[simp] lemma mob_scale (u : Kˣ) (x : K) : mob (scale u) (some x)=some (u*x) := by
  simp [mob,proj,column,Arr.act,Arr.dil]

@[simp] lemma mob_shift_top (x : K) : mob (shift x) none=none := by
  simp [mob,proj,column,Arr.act,Arr.upper]

@[simp] lemma mob_shift (x y : K) : mob (shift x) (some y)=some (y+x) := by
  simp [mob,proj,column,Arr.act,Arr.upper]

end DSWBlock.Lin

end

end zMobiusAction

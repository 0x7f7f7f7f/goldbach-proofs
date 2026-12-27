import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup005Row
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup019HyperBound

section zLinearGroup

/-! The invertible two by two matrices and their two Bruhat cells. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock

abbrev Lin (K : Type) [Field K] := (Arr K)ˣ

namespace Lin
open Arr
variable {K : Type} [Field K]

def lift (A : Arr K) (h : A.det ≠ 0) : Lin K where
  val := A
  inv := scalar A.det⁻¹ * A.adj
  val_inv := by rw [← mul_assoc,← scalar_comm,mul_assoc,mul_adj,scalar_mul,inv_mul_cancel₀ h,scalar_one]
  inv_val := by rw [mul_assoc,adj_mul,scalar_mul,inv_mul_cancel₀ h,scalar_one]

@[simp] lemma val_lift (A : Arr K) (h : A.det ≠ 0) : (lift A h).val=A := rfl

lemma det_ne (g : Lin K) : g.val.det ≠ 0 := by
  have h := congrArg Arr.det g.val_inv
  rw [det_mul,det_one] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)

def center (z : Kˣ) : Lin K := lift (scalar (z:K)) (by simp [scalar,det])
def scale (z : Kˣ) : Lin K := lift (dil (z:K)) (by simp)
def shift (x : K) : Lin K := lift (upper x) (by simp)
def swap (K : Type) [Field K] : Lin K := lift turn (by simp)

@[simp] lemma center_val (z : Kˣ) : (center z).val=scalar (z:K) := rfl
@[simp] lemma scale_val (z : Kˣ) : (scale z).val=dil (z:K) := rfl
@[simp] lemma shift_val (x : K) : (shift x).val=upper x := rfl
@[simp] lemma swap_val (K : Type) [Field K] : (swap K).val=turn := rfl

@[simp] lemma shift_add (x y : K) : shift x * shift y = shift (x+y) :=
  Units.ext (upper_add _ _)
@[simp] lemma shift_zero : shift (0:K)=1 := Units.ext upper_zero
@[simp] lemma scale_mul (u v : Kˣ) : scale u * scale v = scale (u*v) := by
  apply Units.ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [dil]
@[simp] lemma scale_one : scale (1:Kˣ)=1 := Units.ext rfl
@[simp] lemma center_mul (u v : Kˣ) : center u * center v = center (u*v) := by
  apply Units.ext
  exact scalar_mul ..
@[simp] lemma center_one : center (1:Kˣ)=1 := Units.ext rfl

lemma scale_shift (u : Kˣ) (x : K) : scale u * shift x = shift (u*x) * scale u := by
  apply Units.ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [dil,upper]

lemma center_comm (z : Kˣ) (g : Lin K) : center z * g = g * center z :=
  Units.ext (scalar_comm _ _)

def tr (g : Lin K) := g.val.a + g.val.d
def Full (g : Lin K) : Prop :=
  g.val.a ≠ 0 ∧ g.val.b ≠ 0 ∧ g.val.c ≠ 0 ∧ g.val.d ≠ 0

def small (x y : Kˣ) (b : K) : Lin K :=
  lift ⟨x,b,0,y⟩ (by simp [Arr.det])

def big (c h : Kˣ) (a t : K) : Lin K :=
  lift ⟨a,(a*(t-a)-h)/c,c,t-a⟩ (by
    change a*(t-a)-(a*(t-a)-↑h)/↑c*↑c ≠ 0
    rw [div_mul_cancel₀ _ c.ne_zero,sub_sub_cancel]; exact h.ne_zero)

@[simp] lemma small_val (x y : Kˣ) (b : K) : (small x y b).val=⟨x,b,0,y⟩ := rfl
@[simp] lemma big_val (c h : Kˣ) (a t : K) :
    (big c h a t).val=⟨a,(a*(t-a)-h)/c,c,t-a⟩ := rfl
@[simp] lemma big_det (c h : Kˣ) (a t : K) : (big c h a t).val.det=h := by
  simp [Arr.det,div_mul_cancel₀ _ c.ne_zero]
@[simp] lemma big_tr (c h : Kˣ) (a t : K) : tr (big c h a t) = t := by simp [tr]

lemma of_small {g : Lin K} (h : g.val.c=0) :
    ∃ x y : Kˣ, ∃ b, small x y b=g := by
  have hn := det_ne g
  rw [Arr.det,h,mul_zero,sub_zero] at hn
  exact ⟨Units.mk0 _ (left_ne_zero_of_mul hn),Units.mk0 _ (right_ne_zero_of_mul hn),
    g.val.b,Units.ext (by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [h])⟩

lemma of_big {g : Lin K} (h : g.val.c ≠ 0) :
    big (Units.mk0 _ h) (Units.mk0 _ (det_ne g)) g.val.a (tr g)=g := by
  apply Units.ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tr,Arr.det,h]

end Lin
end DSWBlock

end

end zLinearGroup

section zLinearCount

/-! Count the group using the affine chart at the lower left entry. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K]

def cells : (Kˣ × Kˣ × K) ⊕ (Kˣ × Kˣ × K × K) → Lin K
  | .inl (x,y,b) => small x y b
  | .inr (c,h,a,t) => big c h a t

lemma cells_inj : Function.Injective (cells (K:=K)) := by
  rintro (⟨x,y,b⟩|⟨c,h,a,t⟩) (⟨u,v,d⟩|⟨s,k,z,w⟩) he
  · have e := congrArg Units.val he
    simp only [cells,small_val,Arr.mk.injEq] at e
    rw [Units.ext e.1,Units.ext e.2.2.2,e.2.1]
  · have e := congrArg (fun g : Lin K => g.val.c) he
    exact (s.ne_zero e.symm).elim
  · have e := congrArg (fun g : Lin K => g.val.c) he
    exact (c.ne_zero e).elim
  have hh := congrArg (fun g : Lin K => g.val.det) he
  have ht := congrArg tr he
  simp only [cells,big_det,big_tr] at hh ht
  have hc : (c:K)=s := congrArg (fun g : Lin K => g.val.c) he
  have ha : a=z := congrArg (fun g : Lin K => g.val.a) he
  rw [Units.ext hc,Units.ext hh,ha,ht]

lemma cells_onto : Function.Surjective (cells (K:=K)) := by
  intro g
  by_cases h : g.val.c=0
  · obtain ⟨x,y,b,rfl⟩ := of_small h
    exact ⟨.inl (x,y,b),rfl⟩
  exact ⟨.inr (Units.mk0 _ h,Units.mk0 _ (det_ne g),g.val.a,tr g),of_big h⟩

def cellEquiv (K : Type) [Field K] :
    (Kˣ × Kˣ × K) ⊕ (Kˣ × Kˣ × K × K) ≃ Lin K :=
  Equiv.ofBijective cells ⟨cells_inj,cells_onto⟩

variable [Fintype K]

lemma cells_sum {E : Type} [AddCommMonoid E] (f : Lin K → E) :
    (∑ g : Lin K, f g) = (∑ x : Kˣ, ∑ y : Kˣ, ∑ b : K, f (small x y b)) +
      ∑ c : Kˣ, ∑ h : Kˣ, ∑ a : K, ∑ t : K, f (big c h a t) := by
  rw [← Equiv.sum_comp (cellEquiv K) f,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rfl

lemma card_lin (K : Type) [Field K] [Fintype K] :
    Fintype.card (Lin K) = Fintype.card K * Fintype.card Kˣ ^ 2 * (Fintype.card K + 1) := by
  rw [← Fintype.card_congr (cellEquiv K),Fintype.card_sum]
  simp only [Fintype.card_prod]
  ring

lemma units_cast (K : Type) [Field K] [Fintype K] :
    (Fintype.card Kˣ:ℂ) = (Fintype.card K:ℂ)-1 := by
  rw [Fintype.card_units,Nat.cast_sub Fintype.card_pos,Nat.cast_one]

lemma card_cast (K : Type) [Field K] [Fintype K] :
    (Fintype.card (Lin K):ℂ) =
      Fintype.card K * ((Fintype.card K:ℂ)-1)^2 * ((Fintype.card K:ℂ)+1) := by
  simp only [card_lin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add_one,units_cast]

lemma units_sum {E : Type} [AddCommMonoid E] (f : K → E) :
    (∑ x, f x) = (∑ u : Kˣ, f u) + f 0 := by
  rw [← sum_erase_add _ _ (mem_univ 0)]
  congr 1
  symm
  refine sum_bij (fun u _ => (u:K)) (fun u _ => mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  exact fun x h => ⟨Units.mk0 x (mem_erase.mp h).1,mem_univ _,rfl⟩

end DSWBlock.Lin

end

end zLinearCount

section zSkewBound

/-! Sharp principal-series bound with one quadratic pair of poles. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {b : E} {χ : MulChar K ℂ}

omit [Fintype E] in
lemma skew_psi [DecidableEq K] (b : E) (χ : MulChar K ℂ) :
    psi (skewChar b χ) 1 =
      ∑ a : K, χ ((-a)/Algebra.norm K (b-(algebraMap K E) a)) := by
  rw [psi_orbit _ (Module.finrank_self K)]
  refine sum_congr rfl fun a _ => ?_
  change χ (ratioN K b (mk _ (orbitPoly K a))) = _
  rw [ratioN_mk,linear_orbit,map_sub,aeval_X,aeval_C,eval_sub,eval_X,eval_C,zero_sub]

lemma skew_bound (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b) (hn : χ ≠ 1) :
    ‖∑ a : K, χ ((-a)/Algebra.norm K (b-(algebraMap K E) a))‖ ≤ 2*Real.sqrt (Fintype.card K) := by
  have hm : (skew K b).Monic := monic_X.mul (minpoly.monic (IsIntegral.of_finite K b))
  have ht : (skew K b).natDegree=3 := by
    rw [skew,natDegree_mul X_ne_zero (minpoly.monic (IsIntegral.of_finite K b)).ne_zero,natDegree_X,deg_quad hd hb]
  have he := weil_psi hm (skew_free hb) (skew_ne hd hn b) (le_refl 1)
  rw [skew_psi,ht,pow_one] at he
  norm_num at he
  exact he

lemma skew_scale (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b) (hn : χ ≠ 1) :
    ‖∑ a : Kˣ, χ ((a:K)/Algebra.norm K ((algebraMap K E) (a:K)*b+1))‖ ≤
      2*Real.sqrt (Fintype.card K) := by
  have h : b ≠ 0 := fun e => hb (by rw [e,map_zero])
  have h' : (bar K E) (-b⁻¹) ≠ -b⁻¹ := by rw [map_neg,map_inv₀,Ne,neg_inj,inv_inj]; exact hb
  let u := (-1:K)/Algebra.norm K (-b)
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) (by simp [h])
  have he (a : K) : a/Algebra.norm K ((algebraMap K E) a*b+1) =
      u*((-a)/Algebra.norm K (-b⁻¹-(algebraMap K E) a)) := by
    have hf : (algebraMap K E) a*b+1=(-b)*(-b⁻¹-(algebraMap K E) a) := by rw [mul_sub,neg_mul_neg,mul_inv_cancel₀ h]; ring
    rw [hf,map_mul,show u = _ from rfl,div_mul_div_comm]
    simp
  simp only [he,map_mul,← mul_sum,norm_mul,char_unit_norm χ hu,one_mul]
  have ht := skew_bound hd h' hn
  rw [Lin.units_sum] at ht
  simpa only [neg_zero,zero_div,MulChar.map_zero,add_zero] using ht

end DSWBlock.Hyper

end

end zSkewBound

section zPairOrbit

/-! Translation orbits on ordered pairs of distinct projective points.
The two boundary orbits have an infinite coordinate. On the remaining
orbits the difference of the affine coordinates is a complete invariant. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Arr
variable {K : Type} [Field K] {g : Lin K} {f : Lin K → ℂ}

def pair (z : Kˣ) : Lin K := lift ⟨z,0,1,1⟩ (by simp [Arr.det])
@[simp] lemma pair_val (z : Kˣ) : (pair z).val=⟨z,0,1,1⟩ := rfl

def dist (g : Lin K) : K := g.val.det / (g.val.c * g.val.d)

def affValue (f : Lin K → ℂ) (x : K) :=
  if h : x ≠ 0 then f (pair (Units.mk0 x h)) else 0

@[simp] lemma aff_zero (f : Lin K → ℂ) : affValue f 0=0 := by simp [affValue]
@[simp] lemma aff_unit (f : Lin K → ℂ) (z : Kˣ) : affValue f z=f (pair z) := by
  rw [affValue,dite_eq_left z.ne_zero]
  rfl

structure Orbit (f : Lin K → ℂ) : Prop where
  underShift : ∀ (x : K) g, f (Lin.shift x * g) = f g
  underCenter : ∀ (x : Kˣ) g, f (Lin.center x * g) = f g
  underScale : ∀ (x : Kˣ) g, f (g * Lin.scale x) = f g

lemma Orbit.first (hf : Orbit f) (hc : g.val.c = 0) : f g = f 1 := by
  obtain ⟨x,y,b,rfl⟩ := of_small hc
  have he : small x y b = center y * (shift (b/(y:K)) * (1 * scale (x/y))) := by
    apply Units.ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,upper,dil] <;> field_simp
  rw [he,hf.underCenter,hf.underShift,hf.underScale]

lemma Orbit.second (hf : Orbit f) (hd : g.val.d = 0) : f g = f (swap K) := by
  have hn := det_ne g
  rw [Arr.det,hd,mul_zero,zero_sub,neg_ne_zero] at hn
  let b := Units.mk0 g.val.b (left_ne_zero_of_mul hn)
  let c := Units.mk0 g.val.c (right_ne_zero_of_mul hn)
  have he : g = center (-b) * (shift (g.val.a / (c:K)) * (swap K * scale (c/(-b)))) := by
    have hb := left_ne_zero_of_mul hn
    have hc := right_ne_zero_of_mul hn
    apply Units.ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,upper,turn,dil,hd,b,c] <;> field_simp
  rw [he,hf.underCenter,hf.underShift,hf.underScale]

lemma dist_ne (hc : g.val.c ≠ 0) (hd : g.val.d ≠ 0) : dist g ≠ 0 :=
  div_ne_zero (det_ne _) (mul_ne_zero hc hd)

lemma Orbit.aff (hf : Orbit f) (hc : g.val.c ≠ 0) (hd : g.val.d ≠ 0) :
    f g = affValue f (dist g) := by
  let c := Units.mk0 _ hc
  let d := Units.mk0 _ hd
  let z := Units.mk0 _ (dist_ne hc hd)
  have he : g = center d * (shift (g.val.b/g.val.d) * (pair z * scale (c/d))) := by
    apply Units.ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,upper,dil,c,d,z,dist,Arr.det] <;> field_simp; ring
  rw [affValue,dite_eq_left (dist_ne hc hd)]
  exact (congrArg f he).trans ((hf.underCenter ..).trans ((hf.underShift ..).trans (hf.underScale ..)))

lemma Orbit.all (hf : Orbit f) (g : Lin K) :
    f g = affValue f (dist g) + (if g.val.c=0 then f 1 else 0) +
      (if g.val.d=0 then f (swap K) else 0) := by
  by_cases hc : g.val.c=0
  · have hn := det_ne g
    rw [Arr.det,hc,mul_zero,sub_zero] at hn
    simp [hf.first hc,dist,hc,right_ne_zero_of_mul hn]
  by_cases hd : g.val.d=0
  · simp [hf.second hd,dist,hc,hd]
  rw [ite_eq_right hc,ite_eq_right hd,add_zero,add_zero,hf.aff hc hd]

end DSWBlock.Lin

end

end zPairOrbit

section zPairMellin

/-! Recover functions of the nonzero affine difference by multiplicative
Fourier inversion. The constant mode accounts for the boundary orbits. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K] [Fintype K] {χ : MulChar K ℂ}

def mellin (χ : MulChar K ℂ) (f : Kˣ → ℂ) := ∑ u : Kˣ, χ (↑u⁻¹:K) * f u

lemma inversion [Fintype (MulChar K ℂ)] (f : Kˣ → ℂ) (u : Kˣ) :
    (∑ χ : MulChar K ℂ, χ (u:K) * mellin χ f) = Fintype.card (MulChar K ℂ) * f u := by
  simp only [mellin,mul_sum,← mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem u (mem_univ _)]
  · simp [← map_mul]
  intro v _ hv
  rw [← sum_mul]
  have he : (↑v⁻¹:K) ≠ ↑u⁻¹ := fun e => hv (inv_injective (Units.ext e))
  have ha := GammaProg.RH.orthogonal (u⁻¹).isUnit (↑v⁻¹:K)
  rw [ite_eq_right he,Ring.inverse_unit,inv_inv] at ha
  rw [ha,zero_mul]

lemma mellin_const (f : Kˣ → ℂ) (h : ∀ χ : MulChar K ℂ, χ ≠ 1 → mellin χ f=0)
    (u v : Kˣ) : f u = f v := by
  let := Fintype.ofFinite (MulChar K ℂ)
  apply mul_left_cancel₀ (show (Fintype.card (MulChar K ℂ):ℂ) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)
  rw [← inversion,← inversion]
  refine sum_congr rfl fun χ _ => ?_
  by_cases he : χ=1
  · rw [he,MulChar.one_apply u.isUnit,MulChar.one_apply v.isUnit]
  rw [h χ he,mul_zero,mul_zero]

lemma mellin_scalar (hn : χ ≠ 1) (a : ℂ) : mellin χ (fun _ => a)=0 := by
  have he := MulChar.sum_eq_zero_of_ne_one hn
  rw [units_sum χ,MulChar.map_zero,add_zero] at he
  rw [mellin,← sum_mul]
  have hx : (∑ u : Kˣ, χ (↑u⁻¹:K)) = ∑ u : Kˣ, χ u :=
    Equiv.sum_comp (Equiv.inv Kˣ) (fun u => χ u)
  rw [hx,he,zero_mul]

lemma mellin_aff (f : Lin K → ℂ) (χ : MulChar K ℂ) (a : K) :
    mellin χ (fun u => affValue f ((u:K)*a)) = χ a * mellin χ (fun u => f (pair u)) := by
  by_cases ha : a=0
  · rw [ha,MulChar.map_zero,zero_mul]
    simp [mellin]
  obtain ⟨z,rfl⟩ := isUnit_iff_ne_zero.mpr ha
  rw [mellin,mellin,mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight z) _ _ fun u => ?_
  change χ (↑u⁻¹:K) * affValue f (↑(u*z):K) = χ z * (χ (↑(u*z)⁻¹:K) * f (pair (u*z)))
  rw [aff_unit,← mul_assoc,← map_mul,← Units.val_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,
    one_mul]

lemma mellin_add (χ : MulChar K ℂ) (f g : Kˣ → ℂ) :
    mellin χ (fun x => f x + g x) = mellin χ f + mellin χ g := by
  simp only [mellin,mul_add,sum_add_distrib]

lemma mellin_sum (χ : MulChar K ℂ) (F : Kˣ → Kˣ → ℂ) :
    mellin χ (fun u => ∑ t, F t u) = ∑ t, mellin χ (F t) := by
  simp only [mellin,mul_sum]
  rw [sum_comm]

end DSWBlock.Lin

end

end zPairMellin

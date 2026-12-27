import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup025Pencil
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup019HyperBound
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup024Tip

section zDirection

/-! Rays over the ground field and the two omitted values. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

variable (K) in
def ray (z a : E) := ∑ k : Kˣ, ind (a=(algebraMap K E) (k:K)*z)

lemma ray_eq (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E] {z a : E}
    (hz : z ≠ 0) (ha : a ≠ 0) : ray K z a=ind (bar K E (a/z)=a/z) := by
  by_cases h : bar K E (a/z)=a/z
  · rw [ind_of h]
    obtain ⟨t,ht⟩ := (fixed_iff _).mp h
    have hn : t ≠ 0 := fun e => div_ne_zero ha hz (ht.symm.trans (by rw [e,map_zero]))
    have he (k : Kˣ) : a=algebraMap K E (k:K)*z ↔ k=Units.mk0 t hn := by
      rw [← div_eq_iff hz,← ht,(algebraMap K E).injective.eq_iff,eq_comm]
      rw [Units.ext_iff]; rfl
    simp only [ray,he,ind_sum]
  have he (k : Kˣ) : a ≠ algebraMap K E (k:K)*z :=
    fun e => h ((fixed_iff _).mpr ⟨k,((div_eq_iff hz).mpr e).symm⟩)
  simp only [ray,ind_not (he _),sum_const_zero,ind_not h]

omit [Fintype E] [Module.Finite K E] in
lemma ray_zero (K : Type) [Field K] [Fintype K] [Algebra K E] {z : E} (hz : z ≠ 0) :
    ray K z 0 = 0 := by
  have he (k : Kˣ) := (mul_ne_zero ((map_ne_zero_iff _ (algebraMap K E).injective).mpr k.ne_zero) hz).symm
  simp only [ray,ind_not (he _),sum_const_zero]

variable (K) in
def lineVal (b l : E) := (l+(bar K E) l+(bar K E) b)*(l+b)/l

namespace Params
variable (A : Params K E)

lemma trace_shift_ne (l : E) : l+(bar K E) l+(bar K E) A.b ≠ 0 := by
  intro h
  have e := congrArg (bar K E) h
  rw [map_add,map_add,map_zero,A.deg.invol,A.deg.invol,add_comm ((bar K E) l)] at e
  exact A.irrational (add_left_cancel (h.trans e.symm))

lemma ray_raw (l : E) :
    ray K A.z (lineVal K A.b l)=ind (raw A.b A.z l K=0)-ind (l=0)-ind (l= -A.b) := by
  by_cases h0 : l=0
  · subst l
    simp [lineVal,raw,ray_zero K A.z_ne,A.b_ne]
  by_cases hm : l= -A.b
  · subst l
    rw [raw,map_neg]
    simp [lineVal,ray_zero K A.z_ne,A.b_ne]
  have hb : l+A.b ≠ 0 := fun e => hm (eq_neg_of_add_eq_zero_left e)
  have hv : lineVal K A.b l ≠ 0 := div_ne_zero (mul_ne_zero (A.trace_shift_ne l) hb) h0
  rw [ray_eq K A.z_ne hv,ind_not h0,ind_not hm,sub_zero,sub_zero]
  have hl := (map_ne_zero_iff _ (bar K E).injective).mpr h0
  have hz := (map_ne_zero_iff _ (bar K E).injective).mpr A.z_ne
  apply congrArg ind
  rw [lineVal,map_div₀,map_div₀,map_mul,map_add,map_add,map_add,A.deg.invol,
    A.deg.invol,raw]
  have hz0 := A.z_ne
  apply propext
  field_simp
  constructor <;> intro e <;> linear_combination -e

end Params

end DSWBlock.Mixed

end

end zDirection

section zRayIdentity

/-! Comparison of both fibers at each nonzero direction. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

lemma ray_one {z : E} (hz : z ≠ 0) : ray K z 1=ind ((bar K E) z=z) := by
  rw [ray_eq K hz one_ne_zero,one_div,map_inv₀,inv_inj]

namespace Params
variable (A : Params K E)

lemma ray_compare :
    (∑ x : E, ray K A.z (hyper A.b x ((bar K E) A.b))) + 1 =
    (∑ l : E, ray K A.z (lineVal K A.b l)) + Fintype.card K * ray K A.z 1 := by
  simp only [A.ray_raw,sum_sub_distrib,A.raw_count,ind_sum,ray_one A.z_ne]
  simp only [ray]
  rw [sum_comm,A.hyper_count,A.d_zero]
  ring

end Params

lemma ray_compare (ho : Odd (Fintype.card K)) (hd : DegreeTwo K E) {b : E} (hb : (bar K E) b ≠ b)
    (z : Eˣ) : (∑ x : E, ray K (z:E) (hyper b x ((bar K E) b))) + 1 =
    (∑ l : E, ray K (z:E) (lineVal K b l)) + Fintype.card K * ray K (z:E) 1 := by
  obtain ⟨A,ha,hz⟩ := params_exist ho hd hb z
  rw [← ha,← hz]
  exact A.ray_compare

variable (K) in
def ScalarTrivial (χ : MulChar E ℂ) : Prop := ∀ u : Kˣ, χ ((algebraMap K E) (u:K))=1

omit [Module.Finite K E] in
lemma ray_pair {χ : MulChar E ℂ} (hs : ScalarTrivial K χ) (a : E) :
    (∑ z : Eˣ, χ (z:E)*ray K (z:E) a)=Fintype.card Kˣ*χ a := by
  have ht (u : Kˣ) :
      (∑ z : Eˣ, χ (z:E)*ind (a=(algebraMap K E) (u:K)*(z:E)))=χ a := by
    let b := (algebraMap K E) (u:K)
    have hn : b ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr u.ne_zero
    have hp := Equiv.sum_comp (Equiv.mulLeft₀ b hn) (fun z => χ z*ind (a=z))
    have hχ : χ b=1 := hs u
    simp only [Equiv.mulLeft₀_apply,map_mul,hχ,one_mul] at hp
    rw [Lin.units_sum] at hp
    simpa [ind,b,MulChar.map_zero] using hp
  simp only [ray,mul_sum]
  rw [sum_comm]
  simp only [ht,sum_const,card_univ,nsmul_eq_mul]

omit [Module.Finite K E] in
lemma ray_total {χ : MulChar E ℂ} (hs : ScalarTrivial K χ) (f : E → E) :
    (∑ z : Eˣ, χ (z:E)*∑ x, ray K (z:E) (f x))=Fintype.card Kˣ*∑ x, χ (f x) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [ray_pair hs]

end DSWBlock.Mixed

end

end zRayIdentity

section zMixedTrace

/-! A cubic character bound for the trace expression. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

variable {b : E} {χ : MulChar E ℂ}

theorem hyper_identity (ho : Odd (Fintype.card K)) (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b)
    (hn : χ ≠ 1) (hs : ScalarTrivial K χ) :
    (∑ x : E, χ (hyper b x ((bar K E) b)))=(∑ l : E, χ (lineVal K b l))+Fintype.card K := by
  have hz := MulChar.sum_eq_zero_of_ne_one hn
  rw [Lin.units_sum χ,MulChar.map_zero,add_zero] at hz
  have h := sum_congr (s₁:=univ) rfl (fun (z : Eˣ) (_ : z ∈ univ) =>
    congrArg (fun s : ℂ => χ (z:E)*s) (ray_compare ho hd hb z))
  simp only [mul_add,mul_one,sum_add_distrib,hz,add_zero,ray_total hs,
    mul_left_comm _ (Fintype.card K:ℂ),← mul_sum,ray_pair hs,map_one] at h
  apply mul_left_cancel₀ (show (Fintype.card Kˣ:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  linear_combination h

lemma hyper_norm (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b) (hn : χ ≠ 1) :
    ‖∑ x : E, χ (hyper b x ((bar K E) b))‖ ≤ 2*Fintype.card K := by
  have h : b-(bar K E) b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hb0 : b ≠ 0 := fun e => hb (by rw [e,map_zero])
  have hb1 : (1:E) ≠ b/(b-(bar K E) b) := by
    rw [Ne,eq_div_iff h,one_mul,sub_eq_self]
    exact (map_ne_zero_iff _ (bar K E).injective).mpr hb0
  have ht := Hyper.sum_bound hn (zero_ne_one : (0:E) ≠ 1) (div_ne_zero hb0 h).symm hb1
  have he (x : E) : hyper b x ((bar K E) b) =
      (b-(bar K E) b)*((x-b/(b-(bar K E) b))/((x-0)*(x-1))) := by
    rw [hyper,← mul_div_assoc,mul_sub (b-(bar K E) b),mul_div_cancel₀ _ h,sub_zero]
  simp only [he,map_mul,← mul_sum,norm_mul,char_unit_norm χ h,one_mul]
  rw [hd.card,Nat.cast_pow,Real.sqrt_sq (by positivity)] at ht
  exact ht

theorem line_norm (ho : Odd (Fintype.card K)) (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b)
    (hn : χ ≠ 1) (hs : ScalarTrivial K χ) : ‖∑ l : E, χ (lineVal K b l)‖ ≤ 3*Fintype.card K := by
  have ht := hyper_norm hd hb hn
  rw [hyper_identity ho hd hb hn hs] at ht
  have hh := norm_sub_le ((∑ l : E, χ (lineVal K b l))+Fintype.card K) (Fintype.card K : ℂ)
  rw [add_sub_cancel_right,Complex.norm_natCast] at hh
  linarith

end DSWBlock.Mixed

end

end zMixedTrace

section zMixedSum

/-! The character sum in the mixed torus trace formula. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

variable {b : E} {χ : MulChar E ℂ}

lemma ScalarTrivial.norm_one (hs : ScalarTrivial K χ) (hd : DegreeTwo K E) {z : E} (hz : z ≠ 0) :
    χ (z*(bar K E) z)=1 := by
  obtain ⟨u,hu⟩ := (fixed_iff (K:=K) (z*(bar K E) z)).mp (by rw [map_mul,hd.invol,mul_comm])
  have hn : u ≠ 0 := fun e => mul_ne_zero hz ((map_ne_zero_iff _ (bar K E).injective).mpr hz)
    (hu.symm.trans (by rw [e,map_zero]))
  rw [← hu]
  exact hs (Units.mk0 u hn)

variable (K) in
def mixedVal (b z : E) := b*(1-((bar K E) z)⁻¹)+(bar K E) b*(z-1)
 
variable (K) in
omit [Fintype E] in
lemma mixed_mul
    {z : E} (hb : b ≠ 0) (hz : z ≠ 0) (hz1 : z ≠ 1) :
    mixedVal K b z*(z*(bar K E) z)=((z-1)*(bar K E) (z-1))*lineVal K b (b/(z-1)) := by
  have h := sub_ne_zero.mpr hz1
  have hs := (map_ne_zero_iff _ (bar K E).injective).mpr hz
  have he := (map_ne_zero_iff _ (bar K E).injective).mpr h
  rw [map_sub,map_one] at he
  rw [mixedVal,lineVal,map_div₀,map_sub,map_one]
  field_simp
  ring

lemma mixed_sum (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b) (hs : ScalarTrivial K χ) :
    (∑ z : Eˣ, χ (mixedVal K b z))=∑ l : E, χ (lineVal K b l) := by
  have hn : b ≠ 0 := fun e => hb (by rw [e,map_zero])
  let e := ((Equiv.subRight (1:E)).trans (Equiv.inv E)).trans (Equiv.mulLeft₀ b hn)
  rw [← Equiv.sum_comp e (fun l => χ (lineVal K b l))]
  change _ = ∑ z : E, χ (lineVal K b (b*(z-1)⁻¹))
  rw [Lin.units_sum (K:=E),show b*((0:E)-1)⁻¹= -b by simp]
  have h0 : lineVal K b (-b)=0 := by rw [lineVal,neg_add_cancel,mul_zero,zero_div]
  rw [h0,MulChar.map_zero,add_zero]
  refine sum_congr rfl fun z _ => ?_
  by_cases h1 : (z:E)=1
  · simp [h1,mixedVal,lineVal,MulChar.map_zero]
  have he := congrArg χ (mixed_mul K hn z.ne_zero h1)
  rw [map_mul,map_mul χ (_ * (bar K E) _),hs.norm_one hd z.ne_zero,hs.norm_one hd (sub_ne_zero.mpr h1),
    mul_one,one_mul,div_eq_mul_inv] at he
  exact he

theorem mixed_bound (ho : Odd (Fintype.card K)) (hd : DegreeTwo K E) (hb : (bar K E) b ≠ b)
    (hn : χ ≠ 1) (hs : ScalarTrivial K χ) :
    ‖∑ z : Eˣ, χ (mixedVal K b z)‖ ≤ 3*Fintype.card K := by
  rw [mixed_sum hd hb hs]
  exact line_norm ho hd hb hn hs

end DSWBlock.Mixed

end

end zMixedSum

section zBinaryGauss

/-! The exact two-dimensional Gauss integral, including a translated
linear term and a possibly singular quadratic term. -/

noncomputable section
open Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ} {D c : K}

def binorm {A : Type} [CommRing A] (D x y : A) := x^2 - D*y^2

def plusMinus (h : (2:K) ≠ 0) : Equiv.Perm (K × K) where
  toFun z := (z.1+z.2,z.1-z.2)
  invFun z := ((z.1+z.2)/2,(z.1-z.2)/2)
  left_inv z := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> dsimp <;> field_simp <;> ring
  right_inv z := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> dsimp <;> field_simp <;> ring

lemma gauss_split (ho : Odd (Fintype.card K)) (hψ : Good ψ) (hc : c ≠ 0) :
    (∑ x, ψ (c*x^2)) * (∑ y, ψ (-c*y^2)) = Fintype.card K := by
  calc
    _ = ∑ z : K × K, ψ (c*z.1^2) * ψ (-c*z.2^2) := by
      rw [Fintype.sum_prod_type,sum_mul]; simp_rw [mul_sum]
    _ = ∑ z : K × K, ψ (z.2*(z.1*c)) := by
      refine Fintype.sum_equiv (plusMinus (two_ne ho)) _ _ fun z => ?_
      rw [← hψ.add]
      congr 1
      simp only [plusMinus,Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [sum_linear hψ,mul_eq_zero,hc]

def oneDim (ψ : K → ℂ) (t c a : K) := ∑ x, ψ (t*(c*x^2+2*a*x))

lemma complete_one (hψ : Good ψ) (hc : c ≠ 0) (t a : K) :
    oneDim ψ t c a = ψ (-(t*a^2)/c) * ∑ x, ψ (t*(c*x^2)) := by
  rw [oneDim,mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (a/c)) _ _ fun x => ?_
  rw [← hψ.add,show (Equiv.addRight (a/c)) x = x+a/c from rfl]
  congr 1
  field_simp
  ring

lemma zero_one (ho : Odd (Fintype.card K)) (hψ : Good ψ) (ht : D ≠ 0) (a : K) :
    oneDim ψ D 0 a = if a=0 then (Fintype.card K:ℂ) else 0 := by
  have he (x : K) : D*(0*x^2+2*a*x)=x*(D*2*a) := by ring
  simp only [oneDim,he,sum_linear hψ,mul_eq_zero,ht,two_ne ho,false_or]

lemma complete_pair (ho : Odd (Fintype.card K)) (hψ : Good ψ) (hc : c ≠ 0)
    (hd : D ≠ 0) (a b : K) :
    oneDim ψ 1 c a * oneDim ψ (-D) c b =
      (qSign K D * (Fintype.card K:ℂ)) * ψ (-(binorm D a b)/c) := by
  have h (x : K) : (-D)*(c*x^2) = (-c)*(D*x^2) := by ring
  rw [complete_one hψ hc,complete_one hψ hc]
  simp only [one_mul,h]
  rw [gaussian_scale ho hψ hd (neg_ne_zero.mpr hc)]
  have he : ψ (-(binorm D a b)/c) = ψ (-(a^2)/c) * ψ (-(-D*b^2)/c) := by
    rw [← hψ.add,binorm]
    congr 1
    ring
  rw [he,← gauss_split ho hψ hc]
  ring

end DSWBlock.Transfer

end

end zBinaryGauss

section zHankel

/-! The symmetric Hankel form on the polynomial coefficients strictly
between the two endpoints. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
open Module
variable {K : Type} [Field K] {m : ℕ}

abbrev U (K : Type) [Field K] (m : ℕ) := ↥(degreeLT K m)
abbrev Dual (K : Type) [Field K] := K[X] →ₗ[K] K
abbrev Frame (K : Type) [Field K] (m : ℕ) := Basis (Fin m) K (U K m)

def inside (K : Type) [Field K] (m : ℕ) : U K m →ₗ[K] K[X] where
  toFun p := X*p.val
  map_add' _ _ := mul_add _ _ _
  map_smul' a p := by
    change X*(a • p.val)=a • (X*p.val)
    rw [smul_eq_C_mul,smul_eq_C_mul,mul_left_comm]

def hankel (L : Dual K) (m : ℕ) : LinearMap.BilinForm K (U K m) :=
  LinearMap.mk₂ K (fun p q => L (inside K m p * inside K m q))
    (by intros; rw [map_add,add_mul,map_add])
    (by intros; rw [map_smul,smul_mul_assoc,map_smul])
    (by intros; rw [map_add,mul_add,map_add])
    (by intros; rw [map_smul,mul_smul_comm,map_smul])

def Orth (L : Dual K) (E : Frame K m) := (hankel L m).IsOrthoᵢ E

lemma inside_apply (p : U K m) : inside K m p = X*p.val := rfl

lemma hankel_apply (L : Dual K) (p q : U K m) :
    hankel L m p q = L ((X*p.val)*(X*q.val)) := rfl

lemma has_frame [Fintype K] (ho : Odd (Fintype.card K)) (L : Dual K) (m : ℕ) :
    ∃ E : Frame K m, Orth L E := by
  let : Invertible (2:K) := invertibleOfNonzero (two_ne ho)
  have hr : finrank K (U K m) = m := by
    rw [(degreeLTEquiv K m).finrank_eq,finrank_pi,Fintype.card_fin]
  have h : LinearMap.IsSymm (hankel L m) := by
    rw [LinearMap.isSymm_def]
    intro p q
    rw [hankel_apply,hankel_apply,mul_comm]
    rfl
  obtain ⟨E,hE⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := hankel L m) h
  let e := finCongr hr
  refine ⟨E.reindex e,?_⟩
  intro i j h
  change hankel L m ((E.reindex e) i) ((E.reindex e) j) = 0
  simp only [Basis.reindex_apply]
  exact hE (fun x => h (e.symm.injective x))

variable (L : Dual K) (E : Frame K m)

def diag (i : Fin m) := hankel L m (E i) (E i)
def leftEnd (p : U K m) := L (X*p.val)
def rightEnd (p : U K m) := L (X^(m+1)*(X*p.val))
def nulls (L : Dual K) (E : Frame K m) := univ.filter (fun i => diag L E i = 0)
def Null (L : Dual K) (p : U K m) : Prop := ∀ q, hankel L m p q = 0

variable {L E}

lemma Orth.entry (h : Orth L E) (p : U K m) (i : Fin m) :
    hankel L m p (E i) = (E.repr p i) * diag L E i := by
  conv_lhs => rw [← E.sum_repr p,map_sum,LinearMap.sum_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  intro j _ hj
  rw [map_smul,LinearMap.smul_apply,h hj,smul_zero]

lemma Orth.kernel (h : Orth L E) {p : U K m} :
    Null L p ↔ ∀ i, E.repr p i * diag L E i = 0 := by
  constructor
  · exact fun hp i => (h.entry p i).symm.trans (hp _)
  intro hp q
  rw [← E.sum_repr q,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul,h.entry,hp i,smul_zero]

lemma Orth.vector (h : Orth L E) {i : Fin m} (hi : i ∈ nulls L E) : Null L (E i) := by
  intro q
  rw [← E.sum_repr q,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_smul]
  by_cases he : i=j
  · subst j
    have hv := (mem_filter.mp hi).2
    change diag L E i = 0 at hv
    rw [show hankel L m (E i) (E i)=0 from hv,smul_zero]
  rw [h he,smul_zero]

end DSWBlock.Transfer

end

end zHankel

section zHankelShift

/-! Multiplication by X on the radical of a finite Hankel matrix. -/

noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {m : ℕ} {L : Dual K} {p q : U K m}

def high (p : U K m) : K := (X*p.val).coeff m

def advance (p : U K m) : U K m :=
  ⟨X*p.val - C (high p) * X^m,by
    rw [mem_degreeLT,degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub,coeff_C_mul_X_pow]
    by_cases he : j=m
    · simp [he,high]
    have hv := p.property
    rw [mem_degreeLT,degree_lt_iff_coeff_zero] at hv
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [coeff_X_mul,hv i (by omega),ite_eq_right he,sub_zero]⟩

lemma advance_val (p : U K m) : (advance p).val = X*p.val-C (high p)*X^m := rfl

lemma advance_full (h : high p=0) : (advance p).val=X*p.val := by simp [advance_val,h]

lemma u_degree (hp : p ≠ 0) : p.val.natDegree < m := by
  have h₀ : p.val ≠ 0 := fun h => hp (Subtype.ext h)
  exact natDegree_lt_iff_degree_lt h₀ |>.mpr (mem_degreeLT.mp p.property)

lemma high_zero_step (hp : p ≠ 0) (h : high p=0) :
    advance p ≠ 0 ∧ (advance p).val.natDegree=p.val.natDegree+1 := by
  have h₀ : p.val ≠ 0 := fun h => hp (Subtype.ext h)
  have hn : (advance p).val ≠ 0 := by rw [advance_full h]; exact mul_ne_zero X_ne_zero h₀
  exact ⟨fun e => hn (congrArg Subtype.val e),by rw [advance_full h,natDegree_X_mul h₀]⟩

lemma Null.entry (hp : Null L p) (q : U K m) :
    L (X^3*p.val*q.val) = high q * rightEnd L p := by
  have he := hp (advance q)
  rw [hankel_apply,advance_val,show X*p.val*(X*(X*q.val-C (high q)*X^m)) =
      X^3*p.val*q.val - high q • (X^(m+1)*(X*p.val)) by
        rw [smul_eq_C_mul,pow_succ]; ring,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  exact he

lemma Null.symm (hp : Null L p) (hq : Null L q) :
    high p * rightEnd L q = high q * rightEnd L p := by
  rw [← hp.entry,← hq.entry,mul_right_comm]

lemma Null.step (hp : Null L p) (hr : rightEnd L p=0) (q : U K m) :
    hankel L m (advance p) q = -high p * rightEnd L q := by
  rw [hankel_apply,advance_val,show X*(X*p.val-C (high p)*X^m)*(X*q.val) =
      X^3*p.val*q.val - high p • (X^(m+1)*(X*q.val)) by
        rw [smul_eq_C_mul,pow_succ]; ring,map_sub,map_smul,smul_eq_mul,hp.entry,hr,mul_zero,
      zero_sub,neg_mul]
  rfl

lemma Null.left (hp : Null L p) (hm : 0 < m) :
    leftEnd L (advance p) = -high p * L (X^(m+1)) := by
  let u : U K m := ⟨1,mem_degreeLT.mpr (by simpa using hm)⟩
  have h := hp u
  rw [hankel_apply,show u.val = 1 from rfl,mul_one] at h
  rw [leftEnd,advance_val,show X*(X*p.val-C (high p)*X^m) =
    X*p.val*X - high p • (X^(m+1)) by rw [smul_eq_C_mul,pow_succ]; ring,
    map_sub,map_smul,smul_eq_mul,h,zero_sub,neg_mul]

end DSWBlock.Transfer

end

end zHankelShift

section zKernelRank

/-! In the presence of a nonzero scalar endpoint constraint, a nonempty
radical has dimension one. -/

noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {m : ℕ} {L : Dual K} {E : Frame K m}

lemma reach_high (P : U K m → Prop)
    (hs : ∀ p : U K m, P p → p ≠ 0 → high p=0 → P (advance p))
    (p : U K m) (hp : P p) (hn : p ≠ 0) : ∃ q, P q ∧ high q ≠ 0 := by
  by_cases h : high p = 0
  · have h' := high_zero_step hn h
    exact reach_high P hs (advance p) (hs p hp hn h) h'.1
  exact ⟨p,hp,h⟩
termination_by m-p.val.natDegree
decreasing_by
  have := u_degree hn
  omega

def rightMap (L : Dual K) (m : ℕ) : U K m →ₗ[K] K where
  toFun := rightEnd L
  map_add' p q := by
    change L (X^(m+1)*(X*(p.val+q.val))) = _
    rw [mul_add,mul_add,map_add]
    rfl
  map_smul' a p := by
    change L (X^(m+1)*(X*(a • p.val))) = _
    rw [mul_smul_comm,mul_smul_comm,map_smul]
    rfl

def leftMap (L : Dual K) (m : ℕ) : U K m →ₗ[K] K := L.comp (inside K m)

lemma Orth.extend_zero (h : Orth L E) (f : U K m →ₗ[K] K)
    (hf : ∀ i ∈ nulls L E, f (E i)=0) {p : U K m} (hp : Null L p) : f p=0 := by
  rw [← E.sum_repr p,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul]
  rcases mul_eq_zero.mp (h.kernel.mp hp i) with h₀|h₀
  · rw [h₀,zero_smul]
  rw [hf i (mem_filter.mpr ⟨mem_univ _,h₀⟩),smul_zero]

lemma Null.no_free {p q : U K m} (hp : Null L p) (hq : Null L q)
    (hr : rightEnd L q ≠ 0) (hf : ∀ z : U K m, Null L z → leftEnd L z=0 → rightEnd L z=0)
    (he : rightEnd L p=0) : p=0 := by
  by_contra hn
  have hm : 0 < m := Nat.zero_lt_of_lt (u_degree hn)
  obtain ⟨r,⟨h₁,h₂⟩,h₃⟩ := reach_high (fun z => Null L z ∧ rightEnd L z=0)
    (fun z hz _ h => by
      have ht : Null L (advance z) := fun w => by rw [hz.1.step hz.2,h,neg_zero,zero_mul]
      exact ⟨ht,hf _ ht (by rw [hz.1.left hm,h,neg_zero,zero_mul])⟩)
    p ⟨hp,he⟩ hn
  exact mul_ne_zero h₃ hr (by rw [h₁.symm hq,h₂,mul_zero])

lemma Orth.one_null (h : Orth L E) (hr : ∃ i ∈ nulls L E, rightEnd L (E i) ≠ 0)
    (hf : ∀ z : U K m, Null L z → leftEnd L z=0 → rightEnd L z=0) :
    (nulls L E).card=1 := by
  obtain ⟨i,hi,hn⟩ := hr
  rw [card_eq_one]
  refine ⟨i,?_⟩
  ext j
  rw [mem_singleton]
  refine ⟨fun hj => ?_,fun hji => hji.symm ▸ hi⟩
  let a := rightEnd L (E i)
  let b := rightEnd L (E j)
  have ht : Null L (a • E j - b • E i) := by
    intro p
    rw [map_sub,LinearMap.sub_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,h.vector hj p,h.vector hi p,smul_zero,smul_zero,sub_zero]
  have he := ht.no_free (h.vector hi) hn hf (by
    change rightMap L m _ = 0
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm a b))
  exact E.linearIndependent.eq_of_smul_apply_eq_smul_apply a b j i hn (sub_eq_zero.mp he)

end DSWBlock.Transfer

end

end zKernelRank

section zTraceCoupling

/-! If no linear constraint remains on the two endpoints, a nonzero
radical forces the effective trace coefficient to vanish. -/

noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {m : ℕ} {L : Dual K} {E : Frame K m}

def coupling (L : Dual K) (E : Frame K m) :=
  L (X^(m+1)) - ∑ i, leftEnd L (E i)*rightEnd L (E i)/diag L E i

def Inactive (L : Dual K) (E : Frame K m) : Prop :=
  ∀ i ∈ nulls L E, leftEnd L (E i)=0 ∧ rightEnd L (E i)=0

def FreeAt (L : Dual K) (E : Frame K m) (x y : K) : Prop :=
  ∀ i ∈ nulls L E, leftEnd L (E i)*x + rightEnd L (E i)*y = 0

lemma Inactive.free (h : Inactive L E) (x y : K) : FreeAt L E x y := by
  intro i hi
  rw [(h i hi).1,(h i hi).2,zero_mul,zero_mul,add_zero]

lemma FreeAt.rank {x : K} (h : FreeAt L E x 1) (hx : x ≠ 0) (he : Orth L E) (hn : ¬Inactive L E) :
    (nulls L E).card=1 := by
  apply he.one_null
  · by_contra! hh
    apply hn
    intro i hi
    have hg := h i hi
    rw [hh i hi,zero_mul,add_zero] at hg
    exact ⟨(mul_eq_zero.mp hg).resolve_right hx,hh i hi⟩
  intro z hz hl
  have hv := he.extend_zero (x • leftMap L m + rightMap L m)
    (fun i hi => by
      rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]
      change leftEnd L (E i)*x + rightEnd L (E i) = 0
      simpa only [mul_one] using h i hi) hz
  rw [LinearMap.add_apply,LinearMap.smul_apply] at hv
  change x • leftEnd L z + rightEnd L z=0 at hv
  rwa [hl,smul_zero,zero_add] at hv

lemma coupled_entry (he : Orth L E) (h : Inactive L E)
    {p : U K m} (hp : Null L p) (hr : rightEnd L p=0) (i : Fin m) :
    E.repr (advance p) i * leftEnd L (E i) =
      -high p * (leftEnd L (E i)*rightEnd L (E i)/diag L E i) := by
  by_cases hd : diag L E i = 0
  · have hl := (h i (mem_filter.mpr ⟨mem_univ _,hd⟩)).1
    simp [hl]
  have hv := he.entry (advance p) i
  rw [hp.step hr] at hv
  field_simp
  linear_combination -(leftEnd L (E i)) * hv

lemma coupling_zero (he : Orth L E) (h : Inactive L E) (hn : (nulls L E).Nonempty) :
    coupling L E = 0 := by
  have hr (p : U K m) (hp : Null L p) : rightEnd L p = 0 :=
    he.extend_zero (rightMap L m) (fun i hi => (h i hi).2) hp
  obtain ⟨i,hi⟩ := hn
  obtain ⟨p,hp,ht⟩ := reach_high (Null L)
    (fun z hz _ h₀ w => by rw [hz.step (hr z hz),h₀,neg_zero,zero_mul])
    (E i) (he.vector hi) (E.ne_zero i)
  have hv : leftMap L m (advance p) = -high p * L (X^(m+1)) := hp.left (Fin.pos i)
  rw [← E.sum_repr (advance p),map_sum] at hv
  have hu : (∑ j, E.repr (advance p) j * leftEnd L (E j)) =
      -high p * L (X^(m+1)) := by
    simp only [map_smul,smul_eq_mul] at hv
    exact hv
  simp_rw [coupled_entry he h hp (hr p hp)] at hu
  rw [← mul_sum] at hu
  exact sub_eq_zero.mpr (mul_left_cancel₀ (neg_ne_zero.mpr ht) hu.symm)

end DSWBlock.Transfer

end

end zTraceCoupling

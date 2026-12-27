import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup024Tip

section zPencil

/-! Reduction of one quartic character sum to a cubic by taking the
pencil of two quadratics. The zero member needs a separate correction. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer
variable {K : Type} [Field K] [Fintype K]

structure Data (K : Type) [Field K] [Fintype K] where
  odd : Odd (Fintype.card K)
  T : K
  N : K
  U : K
  D : K
  n : N ≠ 0
  h : D ≠ 0

namespace Data
variable (A : Data K)

def R := A.T^2-4*A.N
def d := A.U^2-4*A.D
def F (w : K) := w^2-4*A.R*A.D
def G (w : K) := (w-A.T*A.U)^2-4*A.N*A.d
def J := A.T=0 ∧ A.U=0
def cubic := ∑ v : K, qSign K (v*((A.R+4*A.N*v)*(4*A.D+A.d*v)))

def lin (v : K) := 2*v*A.T*A.U
def con (v : K) := -4*A.R*A.D - v*((A.T*A.U)^2-4*A.N*A.d)

lemma zero_case (v : K) :
    1-v=0 ∧ A.lin v=0 ∧ A.con v=0 ↔ v=1 ∧ A.J := by
  have hn := two_ne A.odd
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ hn
  constructor
  · rintro ⟨hv,hl,hc⟩
    obtain rfl := (sub_eq_zero.mp hv).symm
    refine ⟨rfl,?_⟩
    rw [lin,mul_one] at hl
    rw [con,one_mul,R,d] at hc
    rcases (mul_eq_zero.mp (show A.T*A.U=0 from
      (mul_eq_zero.mp ((mul_assoc (2:K) A.T A.U) ▸ hl : (2:K)*(A.T*A.U)=0)).resolve_left hn)) with ht|hu
    · refine ⟨ht,?_⟩
      by_contra hu
      rw [ht] at hc
      exact mul_ne_zero (mul_ne_zero h₄ A.n) (pow_ne_zero 2 hu)
        (by linear_combination hc)
    refine ⟨?_,hu⟩
    by_contra ht
    rw [hu] at hc
    exact mul_ne_zero (mul_ne_zero h₄ A.h) (pow_ne_zero 2 ht)
      (by linear_combination -hc)
  rintro ⟨rfl,ht,hu⟩
  simp [lin,con,R,d,ht,hu]
  ring

lemma disc (v : K) :
    (A.lin v)^2-4*(1-v)*A.con v = 2^2*((A.R+4*A.N*v)*(4*A.D+A.d*v)) := by
  unfold lin con R d
  ring

lemma fiber (v : K) :
    (∑ w, ind (A.F w=v*A.G w)) =
      1+qSign K ((A.R+4*A.N*v)*(4*A.D+A.d*v))-ind (v=1)+
        Fintype.card K*ind (v=1 ∧ A.J) := by
  have he (w : K) : A.F w=v*A.G w ↔ (1-v)*w^2+A.lin v*w+A.con v=0 := by
    rw [← sub_eq_zero]
    unfold F G lin con
    ring_nf
  simp only [he]
  rw [ind_quad A.odd,A.disc,qSign_mul,sign_square (two_ne A.odd),one_mul,
    A.zero_case,sub_eq_zero,eq_comm (a:=(1:K))]

lemma product_sum : (∑ w, qSign K (A.F w*A.G w)) =
    A.cubic-1+Fintype.card K*ind A.J := by
  rw [sum_ratio A.odd A.F A.G]
  have he (v : K) : ind (v=1 ∧ A.J)=ind (v=1)*ind A.J := by by_cases h : v=1 <;> simp [ind,h]
  have hi : ∑ v : K, qSign K v*ind (v=1)=1 := by simp [ind]
  have hh (v : K) : qSign K v*(Fintype.card K*(ind (v=1)*ind A.J)) =
      qSign K v*ind (v=1)*(Fintype.card K*ind A.J) := by ring
  simp only [A.fiber,he,mul_add,mul_sub,mul_one,hh,sum_add_distrib,sum_sub_distrib,
    qSign_sum A.odd,zero_add,← sum_mul,hi,one_mul]
  simp only [cubic,← mul_add,← qSign_mul]

end Data
end DSWBlock.Mixed

end

end zPencil

section zSharedCubic

/-! The second discriminant sum has the same cubic contribution.
The remaining terms count the vanishing leading coefficients. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer
variable {K : Type} [Field K] [Fintype K]
namespace Data
variable (A : Data K)

def Lnorm (s : K) := s^2+A.T*s+A.N
def delta (s : K) := A.Lnorm s*(A.d*A.Lnorm s+4*A.N*A.D)

lemma square_param (f : K → ℂ) :
    (∑ s, f (A.Lnorm s/A.N)) = ∑ v, (1+qSign K (A.R+4*A.N*v))*f v := by
  have hx (v : K) : (∑ s, ind (A.Lnorm s/A.N=v))=1+qSign K (A.R+4*A.N*v) := by
    have he (s : K) : A.Lnorm s/A.N=v ↔ 1*s^2+A.T*s+(A.N-v*A.N)=0 := by
      rw [div_eq_iff A.n,← sub_eq_zero,Lnorm]
      ring_nf
    simp only [he]
    rw [ind_quad A.odd,ind_not one_ne_zero,ind_not (fun h => one_ne_zero h.1),
      sub_zero,mul_zero,add_zero]
    rw [show A.T^2-4*1*(A.N-v*A.N)=A.R+4*A.N*v by unfold R;ring]
  rw [← sum_fiberwise univ (fun s => A.Lnorm s/A.N)]
  refine sum_congr rfl fun v _ => ?_
  rw [← hx]
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← nsmul_eq_mul]
  exact (sum_congr rfl fun s hs => congrArg f (mem_filter.mp hs).2).trans (sum_const _)

lemma delta_eq (s : K) :
    qSign K (A.delta s) = qSign K ((A.d*(A.Lnorm s/A.N)+4*A.D)*(A.Lnorm s/A.N)) := by
  have he : A.delta s=A.N^2*((A.d*(A.Lnorm s/A.N)+4*A.D)*(A.Lnorm s/A.N)) := by
    have hn := A.n
    unfold delta
    field_simp
  rw [he,qSign_mul,sign_square A.n,one_mul]

lemma delta_sum :
    (∑ s, qSign K (A.delta s)) = -qSign K A.d+A.cubic := by
  have hv : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ (two_ne A.odd)
  have hx := A.square_param (fun v => qSign K ((A.d*v+4*A.D)*v))
  simp only [A.delta_eq]
  rw [hx]
  simp only [add_mul (1:ℂ),one_mul,sum_add_distrib]
  rw [sign_product A.odd _ (mul_ne_zero hv A.h),cubic]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← qSign_mul]
  congr 1
  ring

lemma G_sum :
    (∑ w, qSign K (A.G w)) = -1+Fintype.card K*ind (A.d=0) := by
  have hv : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ (two_ne A.odd)
  have he : 4*A.N*A.d=0 ↔ A.d=0 := by simp [hv,A.n]
  rw [show (∑ w, qSign K (A.G w)) = _ from
    sign_shift_sq A.odd (A.T*A.U) (4*A.N*A.d),he]

end Data
end DSWBlock.Mixed

end

end zSharedCubic

section zReciprocalParam

/-! The second quadratic on the hypergeometric side is obtained by
collecting k with the same value of D k + R/k. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer
variable {K : Type} [Field K] [Fintype K]

lemma ind_quad_ne (ho : Odd (Fintype.card K)) {a : K} (ha : a ≠ 0) (b c : K) :
    (∑ x, ind (a*x^2+b*x+c=0))=1+qSign K (b^2-4*a*c) := by
  rw [ind_quad ho,ind_not ha,ind_not (fun h => ha h.1),sub_zero,mul_zero,add_zero]

lemma collect {I J : Type} [Fintype I] [Fintype J] (f : I → J) (g : J → ℂ) :
    (∑ x, g (f x))=∑ y, (∑ x, ind (f x=y)) * g y := by
  simp only [sum_mul]
  rw [sum_comm (f:=fun y x => ind (f x=y)*g y)]
  refine sum_congr rfl fun x _ => ?_
  simp [ind]

namespace Data
variable (A : Data K)

def arg (k : Kˣ) := A.D*k+A.R/(k:K)

lemma arg_fiber (hr : A.R ≠ 0) (w : K) :
    (∑ k, ind (A.arg k=w))=1+qSign K (A.F w) := by
  have he (k : Kˣ) : A.arg k=w ↔ A.D*(k:K)^2+(-w)*k+A.R=0 := by
    rw [arg,← sub_eq_zero]
    field_simp
    ring_nf
  have hx := ind_quad_ne A.odd A.h (-w) A.R
  rw [Lin.units_sum,neg_sq,mul_right_comm 4 A.D] at hx
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,ind_not hr,add_zero] at hx
  simp only [he]
  exact hx

lemma arg_sum (hr : A.R ≠ 0) :
    (∑ k, (1+qSign K (A.G (A.arg k)))) =
      Fintype.card K-3+A.cubic+Fintype.card K*ind A.J+Fintype.card K*ind (A.d=0) := by
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Lin.units_cast,
    collect A.arg (fun w => qSign K (A.G w))]
  simp only [A.arg_fiber hr,add_mul,one_mul,sum_add_distrib,← qSign_mul]
  rw [A.G_sum,A.product_sum]
  ring

end Data
end DSWBlock.Mixed

end

end zReciprocalParam

section zTraceDataPair

/-! Ground-field parameters of two elements of a quadratic extension. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

structure Params (K E : Type) [Field K] [Fintype K] [Field E] [Algebra K E] [Module.Finite K E]
    extends Data K where
  deg : DegreeTwo K E
  b : E
  z : E
  irrational : bar K E b ≠ b
  tr_b : algebraMap K E T=b+bar K E b
  nm_b : algebraMap K E N=b*bar K E b
  tr_z : algebraMap K E U=z+bar K E z
  nm_z : algebraMap K E D=z*bar K E z

lemma params_exist (ho : Odd (Fintype.card K)) (hd : DegreeTwo K E) {b : E}
    (hb : (bar K E) b ≠ b) (z : Eˣ) : ∃ A : Params K E, A.b=b ∧ A.z=z := by
  let B : Lin.Basis K E := ⟨hd,b,hb⟩
  have hn : b ≠ 0 := fun e => hb (by rw [e,map_zero])
  let u := Units.mk0 b hn
  let A : Data K := ⟨ho,(B.key u).2,(B.key u).1,(B.key z).2,(B.key z).1,
    (B.key u).1.ne_zero,(B.key z).1.ne_zero⟩
  exact ⟨⟨A,hd,b,z,hb,B.tor_tr u,B.tor_det u,B.tor_tr z,B.tor_det z⟩,rfl,rfl⟩

lemma sign_norm (hd : DegreeTwo K E) (ho : Odd (Fintype.card K)) {x : E} {n : K}
    (hn : (algebraMap K E) n=x*(bar K E) x) : qSign E x=qSign K n := by
  by_cases hx : x=0
  · have he : n=0 := (algebraMap K E).injective (by rw [hn,hx,zero_mul,map_zero])
    rw [he,hx,qSign_zero,qSign_zero]
  have ha : n ≠ 0 := by
    intro he
    rw [he,map_zero] at hn
    exact mul_ne_zero hx ((map_ne_zero_iff _ (bar K E).injective).mpr hx) hn.symm
  have ho' : Odd (Fintype.card E) := by rw [hd.card]; exact ho.pow
  have hp : (Fintype.card K+1)*(Fintype.card K/2)=Fintype.card E/2 := by
    rw [hd.card]
    obtain ⟨s,hs⟩ := ho
    rw [hs,show (2*s+1)/2=s by omega,
      show (2*s+1)^2=2*((2*s+1+1)*s)+1 by ring]
    omega
  have he : n^(Fintype.card K/2)=1 ↔ x^(Fintype.card E/2)=1 := by
    rw [← (algebraMap K E).injective.eq_iff,map_one,map_pow,hn]
    change (x*x^(Fintype.card K))^_=1 ↔ _
    rw [← pow_succ',← pow_mul,hp]
  rw [qSign,qSign,quadraticChar_eq_pow_of_char_ne_two (char_ne_two ho') hx,
    quadraticChar_eq_pow_of_char_ne_two (char_ne_two ho) ha]
  simp only [he]

namespace Params
variable (A : Params K E)

omit [Fintype E] in
lemma b_ne : A.b ≠ 0 := fun e => A.irrational (by rw [e,map_zero])

omit [Fintype E] in
lemma z_ne : A.z ≠ 0 := left_ne_zero_of_mul (A.nm_z ▸
  (map_ne_zero_iff _ (algebraMap K E).injective).mpr A.h)

omit [Fintype E] in
lemma map_R : (algebraMap K E) A.R=(A.b-(bar K E) A.b)^2 := by
  rw [Data.R,map_sub,map_pow,map_mul,map_ofNat,A.tr_b,A.nm_b]
  ring

omit [Fintype E] in
lemma map_d : (algebraMap K E) A.d=(A.z-(bar K E) A.z)^2 := by
  rw [Data.d,map_sub,map_pow,map_mul,map_ofNat,A.tr_z,A.nm_z]
  ring

omit [Fintype E] in
lemma R_ne : A.R ≠ 0 := by
  intro he
  exact pow_ne_zero 2 (sub_ne_zero.mpr A.irrational.symm) (A.map_R.symm.trans (by rw [he,map_zero]))

omit [Fintype E] in
lemma d_zero : A.d=0 ↔ (bar K E) A.z=A.z := by
  rw [← (algebraMap K E).injective.eq_iff,A.map_d,map_zero,sq_eq_zero_iff,sub_eq_zero,eq_comm]

end Params
end DSWBlock.Mixed

end

end zTraceDataPair

section zTraceArgument

/-! Fiber counts of a rational function over a quadratic field. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

def hyper (b x : E) (c : E) := ((b-c)*x-b)/(x*(x-1))

namespace Params
variable (A : Params K E)

lemma norm_argument (k : Kˣ) :
    let a := (algebraMap K E) (k:K)*A.z
    let B := (-(a+A.b-(bar K E) A.b))^2-4*a*A.b
    (algebraMap K E) ((k:K)^2*A.G (A.arg k))=B*(bar K E) B := by
  have hk : (k:K)^2*A.G (A.arg k)=
      (A.D*(k:K)^2+A.R-A.T*A.U*(k:K))^2-4*A.N*A.d*(k:K)^2 := by
    rw [Data.G,Data.arg]
    field_simp
  dsimp only
  rw [hk]
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_neg,A.nm_z,A.tr_b,A.tr_z,
    A.nm_b,A.map_R,A.map_d,bar_scalar,A.deg.invol]
  ring

omit [Fintype E] in
lemma hyper_iff {a : E} (ha : a ≠ 0) (x : E) :
    hyper A.b x ((bar K E) A.b)=a ↔ a*x^2+(-(a+A.b-(bar K E) A.b))*x+A.b=0 := by
  by_cases hx : x=0
  · simp [hyper,hx,ha.symm,A.b_ne]
  by_cases hy : x=1
  · rw [hy,show a*1^2+(-(a+A.b-(bar K E) A.b))*1+A.b=(bar K E) A.b by ring]
    simp [hyper,A.b_ne,ha.symm]
  rw [hyper,div_eq_iff (mul_ne_zero hx (sub_ne_zero.mpr hy)),← sub_eq_zero,← neg_eq_zero]
  ring

lemma hyper_count :
    (∑ k : Kˣ, ∑ x : E, ind (hyper A.b x ((bar K E) A.b)=(algebraMap K E) (k:K)*A.z)) =
      Fintype.card K-3+A.cubic+Fintype.card K*ind A.J+Fintype.card K*ind (A.d=0) := by
  rw [← A.arg_sum A.R_ne]
  refine sum_congr rfl fun k _ => ?_
  have ho' : Odd (Fintype.card E) := by rw [A.deg.card]; exact A.odd.pow
  have ha := mul_ne_zero ((map_ne_zero_iff _ (algebraMap K E).injective).mpr k.ne_zero) A.z_ne
  simp only [A.hyper_iff ha]
  rw [ind_quad_ne ho' ha,Mixed.sign_norm A.deg A.odd (A.norm_argument k),qSign_mul,
    sign_square k.ne_zero,one_mul]

end Params

end DSWBlock.Mixed

end

end zTraceArgument

section zTraceLines

/-! Coordinates along lines of constant trace. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

namespace Params
variable (A : Params K E)

def θ := A.b-(bar K E) A.b

omit [Fintype E] in
lemma θ_ne : A.θ ≠ 0 := sub_ne_zero.mpr A.irrational.symm

lemma θ_bar : (bar K E) A.θ = -A.θ := by rw [θ,map_sub,A.deg.invol,neg_sub]

omit [Fintype E] in
include A in
lemma two : (2:E) ≠ 0 := by
  rw [← map_ofNat (algebraMap K E) 2]
  exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr (two_ne A.odd)

def line (s y : K) := (algebraMap K E) s/2+A.θ*(algebraMap K E) y

lemma line_bar (s y : K) : (bar K E) (A.line s y)=(algebraMap K E) s-A.line s y := by
  rw [line,map_add,map_div₀,bar_scalar,map_ofNat,map_mul,bar_scalar,A.θ_bar]
  have := A.two
  field_simp
  ring

lemma line_sum (f : E → ℂ) :
    (∑ l : E, f l) = ∑ s : K, ∑ y : K, f (A.line s y) := by
  let g (v : K × K) := A.line v.1 v.2
  have hi : Function.Injective g := by
    rintro ⟨s,y⟩ ⟨t,w⟩ h
    change A.line s y=A.line t w at h
    have e := congrArg (bar K E) h
    rw [A.line_bar,A.line_bar,h] at e
    have st := (algebraMap K E).injective (sub_left_inj.mp e)
    subst t
    exact Prod.ext rfl ((algebraMap K E).injective (mul_left_cancel₀ A.θ_ne (add_left_cancel h)))
  let he := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by rw [Fintype.card_prod,A.deg.card,sq]⟩)
  rw [← Equiv.sum_comp he f,Fintype.sum_prod_type]
  rfl

omit [Fintype E] in
lemma shift_ne (s : K) : (algebraMap K E) s+A.b ≠ 0 := by
  intro h
  have e := congrArg (bar K E) h
  rw [map_add,bar_scalar,map_zero] at e
  exact A.irrational (add_left_cancel (e.trans h.symm))

def u (s : K) := A.z*((algebraMap K E) s+A.b)

omit [Fintype E] in
lemma u_ne (s : K) : A.u s ≠ 0 := mul_ne_zero A.z_ne (A.shift_ne s)

omit [Fintype E] in
lemma u_bar (s : K) : (bar K E) (A.u s)=(bar K E) A.z*((algebraMap K E) s+(bar K E) A.b) := by
  rw [u,map_mul,map_add,bar_scalar]

def c₂ (s : K) := (A.u s-(bar K E) (A.u s))*A.θ
def c₁ (s : K) := -((bar K E) (A.u s)*A.b+A.u s*(bar K E) A.b)
def c₀ (s : K) := (((bar K E) (A.u s)-A.u s)*(algebraMap K E) s+
    2*((bar K E) (A.u s)*A.b-A.u s*(bar K E) A.b))*(algebraMap K E) s/(4*A.θ)

lemma c₂_map (s : K) : ∃ x : K, (algebraMap K E) x=A.c₂ s := by
  rw [← fixed_iff,c₂,map_mul,map_sub,A.θ_bar,A.deg.invol,← neg_sub,neg_mul_neg]

lemma c₁_map (s : K) : ∃ x : K, (algebraMap K E) x=A.c₁ s := by
  rw [← fixed_iff,c₁,map_neg,map_add,map_mul,map_mul,A.deg.invol,A.deg.invol,add_comm]

lemma c₀_map (s : K) : ∃ x : K, (algebraMap K E) x=A.c₀ s := by
  rw [← fixed_iff,c₀]
  simp only [map_div₀,map_ofNat,map_sub,map_add,map_mul,bar_scalar,A.θ_bar,A.deg.invol]
  rw [mul_neg,div_neg,← neg_div]
  congr 1
  ring

end Params

end DSWBlock.Mixed

end

end zTraceLines

section zLineEquation

/-! Expansion of the equation along trace lines and its discriminant. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

def raw (b z l : E) (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E] :=
  bar K E z*(l+b)*(l+bar K E l+bar K E b)*bar K E l -
    z*(bar K E l+bar K E b)*(l+bar K E l+b)*l

namespace Params
variable (A : Params K E)

omit [Fintype E] in
private lemma expansion (s t b c L x w : E) (hw : w ≠ 0) (h : (2:E) ≠ 0) :
    let y := L/2+w*x
    s*(y+b)*(L-y) - t*(L-y+c)*y =
    w*((t-s)*w*x^2+(-(s*b+t*c))*x+((s-t)*L+2*(s*b-t*c))*L/(4*w)) := by
  dsimp only
  have h4 : (4:E) ≠ 0 := by rw [show (4:E)=2^2 by ring]; exact pow_ne_zero _ h
  field_simp
  ring

lemma raw_eq (s y : K) : raw A.b A.z (A.line s y) K =
    A.θ*(A.c₂ s*(algebraMap K E) y^2+A.c₁ s*(algebraMap K E) y+A.c₀ s) := by
  rw [raw,A.line_bar,add_sub_cancel]
  rw [c₂,c₁,c₀,← expansion _ _ _ _ _ _ _ A.θ_ne A.two,A.u_bar,u,line]
  ring

omit [Fintype E] in
private lemma discriminant (s t b c L w : E) (hw : w ≠ 0) (h : (2:E) ≠ 0) :
    (-(s*b+t*c))^2-4*((t-s)*w)*(((s-t)*L+2*(s*b-t*c))*L/(4*w)) =
      (s*(L+b)-t*(L+c))^2+4*s*t*b*c := by
  have h4 : (4:E) ≠ 0 := by rw [show (4:E)=2^2 by ring]; exact pow_ne_zero _ h
  field_simp
  ring

omit [Fintype E] in
lemma disc_eq (s : K) : A.c₁ s^2-4*A.c₂ s*A.c₀ s=(algebraMap K E) (A.delta s) := by
  rw [c₁,c₂,c₀,discriminant _ _ _ _ _ _ A.θ_ne A.two,A.u_bar,u,Data.delta,Data.Lnorm]
  simp only [map_mul,map_ofNat,map_add,map_pow,A.tr_b,A.nm_b,A.nm_z,A.map_d]
  ring

end Params

end DSWBlock.Mixed

end

end zLineEquation

section zLineCases

/-! The degeneracy terms in the trace-line count. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

namespace Params
variable (A : Params K E)

omit [Fintype E] in
lemma c₂_zero (s : K) : A.c₂ s=0 ↔ (bar K E) (A.u s)=A.u s := by
  rw [c₂,mul_eq_zero,or_iff_left A.θ_ne,sub_eq_zero,eq_comm]

omit [Fintype E] in
lemma zero_cases (s : K) : (A.c₂ s=0 ∧ A.c₁ s=0 ∧ A.c₀ s=0) ↔ s=0 ∧ A.J := by
  rw [A.c₂_zero]
  constructor
  · rintro ⟨hu,hg,hc⟩
    rw [c₁,hu,← mul_add,← A.tr_b,neg_eq_zero,mul_eq_zero,or_iff_right (A.u_ne s),
      map_eq_zero_iff _ (algebraMap K E).injective] at hg
    rw [c₀,hu,sub_self,zero_mul,zero_add,← mul_sub,← θ] at hc
    have h4 : (4:E) ≠ 0 := by rw [show (4:E)=2^2 by ring]; exact pow_ne_zero _ A.two
    have sn : s=0 := by
      rw [div_eq_zero_iff,or_iff_left (mul_ne_zero h4 A.θ_ne),mul_eq_zero,
        or_iff_right (mul_ne_zero A.two (mul_ne_zero (A.u_ne s) A.θ_ne)),
        map_eq_zero_iff _ (algebraMap K E).injective] at hc
      exact hc
    refine ⟨sn,hg,(algebraMap K E).injective ?_⟩
    have hb : (bar K E) A.b = -A.b := by
      apply eq_neg_of_add_eq_zero_right
      rw [← A.tr_b,hg,map_zero]
    rw [sn,A.u_bar,u,hb,map_zero,zero_add,zero_add,mul_neg] at hu
    rw [A.tr_z,map_zero]
    apply mul_right_cancel₀ A.b_ne
    rw [add_mul,← hu,neg_add_cancel,zero_mul]
  rintro ⟨rfl,ht,hz⟩
  have hb : (bar K E) A.b = -A.b := by
    apply eq_neg_of_add_eq_zero_right
    rw [← A.tr_b,ht,map_zero]
  have he : (bar K E) A.z = -A.z := by
    apply eq_neg_of_add_eq_zero_right
    rw [← A.tr_z,hz,map_zero]
  simp only [c₁,c₀,map_mul,u,hb,he,map_zero,zero_add,neg_mul,neg_neg,mul_neg,mul_zero,zero_div,add_neg_cancel,neg_zero,and_self]

lemma d_sign (h : (bar K E) A.z ≠ A.z) : qSign K A.d = -1 := by
  have hn (x : K) : x^2 ≠ A.d := by
    intro hx
    have he := congrArg (algebraMap K E) hx
    rw [map_pow,A.map_d] at he
    have hc : (bar K E) (A.z-(bar K E) A.z)=-(A.z-(bar K E) A.z) := by rw [map_sub,A.deg.invol,neg_sub]
    have nz := sub_ne_zero.mpr h.symm
    have bad : ∀ t : K, (algebraMap K E) t ≠ A.z-(bar K E) A.z := by
      intro t ht
      rw [← ht,bar_scalar] at hc
      exact nz (ht ▸ (mul_eq_zero.mp (show (2:E)*(algebraMap K E) t=0 by linear_combination hc)).resolve_left A.two)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact bad x e
    · exact bad (-x) (by rw [map_neg,e,neg_neg])
  have hx := square_ind A.odd A.d
  simp only [ind_not (hn _),sum_const_zero] at hx
  exact eq_neg_of_add_eq_zero_right hx.symm

lemma c₂_count : (∑ s, ind (A.c₂ s=0)) = -qSign K A.d := by
  by_cases h : (bar K E) A.z = A.z
  · have he (s : K) : A.c₂ s ≠ 0 := by
      rw [Ne,A.c₂_zero,A.u_bar,u,h]
      exact fun e => A.irrational (add_left_cancel (mul_left_cancel₀ A.z_ne e))
    simp only [ind_not (he _),sum_const_zero,A.d_zero.mpr h,qSign_zero,neg_zero]
  let l := ((bar K E) (A.z*A.b)-A.z*A.b)/(A.z-(bar K E) A.z)
  have hl : (bar K E) l=l := by
    unfold l
    rw [map_div₀,map_sub,map_sub,A.deg.invol,A.deg.invol,← neg_sub,← neg_sub A.z,neg_div_neg_eq]
  obtain ⟨t,ht⟩ := (fixed_iff _).mp hl
  have he (s : K) : A.c₂ s=0 ↔ s=t := by
    rw [A.c₂_zero,A.u_bar,u,← (algebraMap K E).injective.eq_iff,ht]
    unfold l
    rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h)), map_mul]
    constructor <;> intro he <;> linear_combination -he
  simp only [he,ind_sum,A.d_sign h,neg_neg]

end Params

end DSWBlock.Mixed

end

end zLineCases

section zLineCount

/-! Summation of the trace-line counts with both degeneracy corrections. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

namespace Params
variable (A : Params K E)

lemma line_count (s : K) :
    (∑ y, ind (raw A.b A.z (A.line s y) K=0))=
      1+qSign K (A.delta s)-ind (A.c₂ s=0)+Fintype.card K*(ind (s=0)*ind A.J) := by
  obtain ⟨a,ha⟩ := A.c₂_map s
  obtain ⟨b,hb⟩ := A.c₁_map s
  obtain ⟨c,hc⟩ := A.c₀_map s
  have h0 (y : K) : raw A.b A.z (A.line s y) K=0 ↔ a*y^2+b*y+c=0 := by
    rw [A.raw_eq,mul_eq_zero,or_iff_right A.θ_ne,
      ← (algebraMap K E).injective.eq_iff,map_add,map_add,map_mul,map_mul,map_pow,
      ha,hb,hc,map_zero]
  have hd : b^2-4*a*c=A.delta s := by
    apply (algebraMap K E).injective
    rw [map_sub,map_pow,map_mul,map_mul,map_ofNat,ha,hb,hc,A.disc_eq]
  have he (t : K) : t=0 ↔ (algebraMap K E) t=0 := (map_eq_zero_iff _ (algebraMap K E).injective).symm
  simp only [h0]
  rw [ind_quad A.odd,hd,he a,he b,he c,ha,hb,hc,A.zero_cases]
  by_cases hs : s=0 <;> simp [hs]

lemma raw_count :
    (∑ l, ind (raw A.b A.z l K=0)) =
      Fintype.card K+A.cubic+Fintype.card K*ind A.J := by
  rw [A.line_sum]
  simp only [A.line_count,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,mul_one,A.delta_sum,A.c₂_count,← mul_sum,← sum_mul,ind_sum]
  ring

end Params

end DSWBlock.Mixed

end

end zLineCount

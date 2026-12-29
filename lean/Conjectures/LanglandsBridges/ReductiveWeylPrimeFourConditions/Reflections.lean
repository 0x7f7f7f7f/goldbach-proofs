import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Ring.Parity
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.OpenCell
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Polarization

/- 根方向、秩一子群的反射以及坏特征下的不变型障碍。 -/

namespace LiuWeyl

noncomputable section
namespace WY

variable {k : Type} [Field k] {n : ℕ}

def Ray (G : Set (M k n)) (w : Fin n → ℤ) (i j : Fin n) (u : M k n) :=
  u ∈ G ∧ WG.fixed {v | co G v ∧ v i = v j} u ∧ WN.High w 1 (u-1)

def RankOne (G : Set (M k n)) :=
  ∀ w, co G w → (∀ a b, w a = w b → ∀ v, co G v → v a = v b) →
    ∀ i j, w j < w i → (∃ u, Ray G w i j u ∧ u ≠ 1) →
      ∃ z, normal G z ∧
        (∀ v, co G v → ((∀ c : kˣ, Commute z (pt v c)) ↔ v i = v j)) ∧
        ∀ u, Ray G w i j u → u ≠ 1 → WN.OpenCell w (z⁻¹ * u)

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {B : Type} [CommRing B] [Algebra k B] {a : B}

def tiny (a : B) (x : M k n) : M B n := 1 + a • x.map (algebraMap k B)

theorem tiny_coord (a : B) (x : M k n) (i : IX n) :
    coords (tiny a x) i = algebraMap k B (coords (1 : M k n) i) +
      a * algebraMap k B (coords x i) := by
  simp only [coords,tiny,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,Matrix.one_apply,apply_ite,map_one,map_zero]

theorem tiny_eval (ha : a*a = 0) (x : M k n) (f : P k n) :
    ev (tiny a x) f = algebraMap k B (MvPolynomial.eval (coords (1 : M k n)) f) +
      a * algebraMap k B (WN.first (coords (1 : M k n)) (coords x) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [WN.first,ev]
  | add f g hf hg =>
    have he (u v : IX n → k) : WN.first u v (f+g) = WN.first u v f + WN.first u v g := by
      rw [WN.first,WN.first,WN.first,MvPolynomial.eval₂_add, Polynomial.coeff_add]
    rw [map_add, hf, hg, he, map_add, map_add, map_add, mul_add, add_add_add_comm]
  | mul_X f i hf =>
    have hmul (u v r s : B) :
        (u+a*v)*(r+a*s) = u*r + a*(v*r+u*s) := by
      calc
        _ = u*r + a*(v*r+u*s) + (a*a)*(v*s) := by ring
        _ = _ := by rw [ha, zero_mul, add_zero]
    have hi : ev (k:=k) (tiny a x) (MvPolynomial.X i) = coords (tiny a x) i :=
      MvPolynomial.aeval_X _ _
    rw [map_mul, hf, hi, tiny_coord, hmul, WN.first_mul_X, map_mul, MvPolynomial.eval_X,
      map_mul, map_add, map_mul, map_mul]

theorem tiny_point (h : GroupData G) (ha : a*a = 0) {x : M k n} (hx : lie G x) :
    point G (tiny a x) := by
  intro f hf
  have he : WN.first (coords (1 : M k n)) (coords x) f = 0 := hx f hf
  rw [tiny_eval ha, hf _ h.one, he, map_zero, mul_zero, add_zero]

theorem tiny_lie (h : GroupData G) (ha : a*a = 0) (hne : a ≠ 0)
    {x : M k n} (hx : point G (tiny a x)) : lie G x := by
  intro f hf
  have he := hx f hf
  rw [tiny_eval ha, hf _ h.one, map_zero, zero_add] at he
  by_contra hne'
  have hu := (isUnit_iff_ne_zero.mpr hne').map (algebraMap k B)
  exact hne (hu.mul_left_eq_zero.mp he)

theorem infinitesimals (k : Type) [Field k] :
    ∃ a b : DualNumber (DualNumber k), a*a=0 ∧ b*b=0 ∧ a*b ≠ 0 := by
  let a : DualNumber (DualNumber k) := TrivSqZeroExt.inl DualNumber.eps
  let b : DualNumber (DualNumber k) := TrivSqZeroExt.inr 1
  refine ⟨a,b,?_,?_,?_⟩
  · apply TrivSqZeroExt.ext
    · exact DualNumber.eps_mul_eps
    · rw [DualNumber.snd_mul]
      change (DualNumber.eps : DualNumber k) * 0 + 0 * DualNumber.eps = 0
      rw [mul_zero, zero_mul, add_zero]
  · exact DualNumber.eps_mul_eps
  · intro he
    unfold a b at he
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one] at he
    exact one_ne_zero (α:=k) (congrArg (fun t : DualNumber (DualNumber k) => t.snd.snd) he)

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x y : M k n}
variable {B : Type} [CommRing B] [Algebra k B] {a b : B}

theorem tiny_product (a b : B) (x y : M k n) :
    tiny a x * tiny b y = 1 + a • x.map (algebraMap k B) + b • y.map (algebraMap k B) +
      (a*b) • (x*y).map (algebraMap k B) := by
  rw [tiny,tiny,mul_add,mul_one,add_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.map_mul]
  abel

theorem tiny_cancel (ha : a*a=0) (x : M k n) : tiny a (-x) * tiny a x = 1 := by
  rw [tiny_product, ha, zero_smul, Matrix.map_neg _ (map_neg _), smul_neg]
  abel

theorem tiny_kill (he : a*b=0) (x : M k n) (Y : M B n) :
    tiny a x * (b • Y) = b • Y := by
  rw [tiny,add_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,zero_smul,add_zero]

theorem tiny_comm (ha : a*a=0) (hb : b*b=0) (x y : M k n) :
    tiny a x * tiny b y = tiny b y * tiny a x * tiny (a*b) (x*y-y*x) := by
  have ha' : a*(a*b)=0 := by rw [← mul_assoc,ha,zero_mul]
  have hb' : b*(a*b)=0 := by rw [mul_comm a b,← mul_assoc,hb,zero_mul]
  rw [show tiny (a*b) (x*y-y*x) = 1 + (a*b) • (x*y-y*x).map (algebraMap k B) from rfl,
    mul_add, mul_one, Matrix.mul_assoc (tiny b y) (tiny a x), tiny_kill ha', tiny_kill hb',
    tiny_product,tiny_product,mul_comm b a, Matrix.map_sub _ (map_sub _), smul_sub]
  abel

theorem tiny_square (ha : a*a=0) (hb : b*b=0) (x : M k n) :
    tiny a x * tiny b x = tiny (a+b) x * tiny (a*b) (x*x) := by
  have he : (a+b)*(a*b) = 0 := by
    rw [add_mul, ← mul_assoc, ha, zero_mul, mul_comm a b, ← mul_assoc, hb, zero_mul, add_zero]
  rw [show tiny (a*b) (x*x) = 1 + (a*b) • (x*x).map (algebraMap k B) from rfl,
      mul_add,mul_one,tiny_kill he,tiny_product,tiny,add_smul]
  abel

theorem bracket_lie_aux (h : GroupData G) (hx : lie G x) (hy : lie G y)
    (a b : B) (ha : a*a=0) (hb : b*b=0) (hab : a*b≠0) :
    lie G (x*y-y*x) := by
  have hxy := point_mul h (tiny_point h ha hx) (tiny_point h hb hy)
  have hnx : lie G (-x) := (tangentSpace h).neg_mem hx
  have hny : lie G (-y) := (tangentSpace h).neg_mem hy
  have h' := point_mul h (tiny_point h ha hnx) (point_mul h (tiny_point h hb hny) hxy)
  rw [tiny_comm ha hb, ← Matrix.mul_assoc (tiny b (-y)),
    ← Matrix.mul_assoc (tiny b (-y)), tiny_cancel hb, one_mul, ← Matrix.mul_assoc,
    tiny_cancel ha, one_mul] at h'
  exact tiny_lie h (by rw [mul_mul_mul_comm,ha,zero_mul]) hab h'

theorem square_lie_aux [CharP k 2] (h : GroupData G) (hx : lie G x)
    (a b : B) (ha : a*a=0) (hb : b*b=0) (hab : a*b≠0) :
    lie G (x*x) := by
  have h2 : (2 : B) = 0 := by
    have he : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k B) he
  have hs : (a+b)*(a+b) = 0 := by
    rw [add_mul,mul_add,mul_add,ha,hb,zero_add,add_zero,mul_comm b a,← two_mul,h2,zero_mul]
  have hxx := point_mul h (tiny_point h ha hx) (tiny_point h hb hx)
  have hnx : lie G (-x) := (tangentSpace h).neg_mem hx
  have h' := point_mul h (tiny_point h hs hnx) hxx
  rw [tiny_square ha hb, ← Matrix.mul_assoc, tiny_cancel hs, one_mul] at h'
  exact tiny_lie h (by rw [mul_mul_mul_comm,ha,zero_mul]) hab h'

theorem bracket_lie (h : GroupData G) (hx : lie G x) (hy : lie G y) :
    lie G (x*y-y*x) := by
  obtain ⟨a,b,ha,hb,hab⟩ := infinitesimals k
  exact bracket_lie_aux h hx hy a b ha hb hab

theorem square_lie [CharP k 2] (h : GroupData G) (hx : lie G x) :
    lie G (x*x) := by
  obtain ⟨a,b,ha,hb,hab⟩ := infinitesimals k
  exact square_lie_aux h hx a b ha hb hab

end WY
end

noncomputable section
namespace WY.Cycle
open Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

abbrev Space (G : Set (M k n)) := ↥(coSpace G)

def liftVec (h : GroupData G) : coSubmodule h →ₗ[ℤ] Space G where
  toFun w := ⟨coVec w, Submodule.subset_span (Set.mem_range_self (f:=coVec) w)⟩
  map_add' u v := by
    apply Subtype.ext
    ext i
    change ((u.val i + v.val i : ℤ) : k) = (u.val i : k) + (v.val i : k)
    rw [Int.cast_add]
  map_smul' a u := by
    apply Subtype.ext
    ext i
    change ((a • u.val i : ℤ) : k) = a • (u.val i : k)
    simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]

theorem liftVec_val (h : GroupData G) (w : coSubmodule h) :
    (liftVec h w).val = coVec w := rfl

theorem liftVec_induction (h : GroupData G) {P : Space G → Prop}
    (hm : ∀ w : coSubmodule h, P (liftVec h w))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : k) x, P x → P (c • x)) (x : Space G) : P x := by
  obtain ⟨x,hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨w,rfl⟩ := hv
    exact hm w
  | zero => exact hz
  | add a b ha' hb' ha'' hb'' => exact ha ⟨a,ha'⟩ ⟨b,hb'⟩ ha'' hb''
  | smul c a ha' ha'' => exact hs c ⟨a,ha'⟩ ha''

def wtAct (σ : ↥(WY.WG h)) : Module.End k (Space G) where
  toFun x := ⟨fieldAct σ x.val, fieldAct_mem σ x.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem wtAct_lift (σ : ↥(WY.WG h)) (w : coSubmodule h) :
    wtAct σ (liftVec h w) = liftVec h (actLinear σ w) := rfl

theorem pow_lift (σ : ↥(WY.WG h)) (w : coSubmodule h) (m : ℕ) :
    ((wtAct σ-1)^m) (liftVec h w) = liftVec h (((actLinear σ-1)^m) w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ' _ m, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self,
      map_sub, wtAct_lift]

theorem divisible_vec [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (w : coSubmodule h) (hw : liftVec h w = 0) :
    ∃ v : coSubmodule h, w = p • v := by
  have hd (i : Fin n) : (p : ℤ) ∣ w.val i :=
    (CharP.intCast_eq_zero_iff k p _).mp (congrArg (fun z : Space G => z.val i) hw)
  choose v hv using hd
  have he : (p : ℤ) • v = w.val := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, ← hv]
  have hu : co G v := WG.co_sat h (Int.ofNat_ne_zero.mpr hp.ne_zero)
    (by rw [he]; exact w.property)
  refine ⟨⟨v,hu⟩,Subtype.ext ?_⟩
  change w.val = p • v
  rw [← he, natCast_zsmul]

variable {d : ℕ}

def reducedKer (D : coSubmodule h →ₗ[ℤ] (Fin d → ℤ)) : Submodule k (Space G) :=
  Submodule.span k ((liftVec h) '' {w | D w = 0})

theorem reducedKer_mem {D : coSubmodule h →ₗ[ℤ] (Fin d → ℤ)}
    {w : coSubmodule h} (hw : D w = 0) : liftVec h w ∈ reducedKer D :=
  Submodule.subset_span ⟨w,hw,rfl⟩

theorem linear_projection [IsAlgClosed k] (R : Module.End ℤ (coSubmodule h)) :
    ∃ A : M k n, ∀ w : coSubmodule h, A *ᵥ (liftVec h w).val = (liftVec h (R w)).val := by
  obtain ⟨P,hP⟩ := co_retract h
  refine ⟨linearCast k ((coSubmodule h).subtype.comp (R.comp P)), fun w => ?_⟩
  change _ *ᵥ vecCast k w.val = _
  rw [linearCast_apply, LinearMap.comp_apply, LinearMap.comp_apply, hP]
  rfl

theorem lift_reducedKer [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {D : coSubmodule h →ₗ[ℤ] (Fin d → ℤ)} {w : coSubmodule h}
    (hw : liftVec h w ∈ reducedKer D) : ∃ v, D w = p • D v := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property D.rangeRestrict
    LinearMap.id D.surjective_rangeRestrict
  let R := s.comp D.rangeRestrict
  obtain ⟨A,hA⟩ := linear_projection R
  have hz (u : Space G) (hu : u ∈ reducedKer D) : A *ᵥ u.val = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t,ht,rfl⟩ := hu
      have he : D.rangeRestrict t = 0 := Subtype.ext ht
      have he' : R t = 0 := by rw [show R = s.comp D.rangeRestrict from rfl,
        LinearMap.comp_apply, he, map_zero]
      rw [hA, he', map_zero, Submodule.coe_zero]
    | zero => rw [Submodule.coe_zero, mulVec_zero]
    | add a b _ _ ha hb => rw [Submodule.coe_add, mulVec_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Submodule.coe_smul_of_tower, mulVec_smul, ha, smul_zero]
  have ht : liftVec h (R w) = 0 := Subtype.ext ((hA w).symm.trans (hz _ hw))
  obtain ⟨v,hv⟩ := divisible_vec hp _ ht
  have hs' : D.rangeRestrict (R w) = D.rangeRestrict w :=
    DFunLike.congr_fun hs (D.rangeRestrict w)
  have he : D (R w) = D w := congrArg Subtype.val hs'
  exact ⟨v, by rw [← he, hv, map_nsmul]⟩

end WY.Cycle
end

noncomputable section
namespace WY
namespace Cycle
open Polynomial Finset

variable {A : Type} [AddCommGroup A]

theorem shifted_sum (σ : Module.End ℤ A) (p : ℕ) :
    ∑ i ∈ range p, σ ^ i =
      ∑ i ∈ range p, p.choose (i+1) • (σ-1) ^ i := by
  have e := congrArg (Polynomial.aeval (σ-1))
    (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R:=ℤ) p)
  simpa only [Polynomial.sum_comp, Polynomial.X_pow_comp,
    map_sum, map_pow, map_add, map_mul, map_natCast, aeval_X, map_one, sub_add_cancel,
    nsmul_eq_mul] using e

theorem correction (σ : Module.End ℤ A) {p : ℕ} (hp : p.Prime) :
    ∃ R : Module.End ℤ A, (∑ i ∈ range p, σ ^ i) =
      (σ-1) ^ (p-1) + p • (1 + (σ-1)*R) := by
  let D := σ - 1
  let q := fun i : ℕ => p.choose (i+1+1) / p
  let R := ∑ i ∈ range (p-2), q i • D ^ i
  have h : p • (D * R) =
      ∑ i ∈ range (p-2), p.choose (i+1+1) • D ^ (i+1) := by
    unfold R
    rw [Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hd : p ∣ p.choose (i+1+1) := hp.dvd_choose_self (by omega) (by omega)
    rw [mul_smul_comm, ← pow_succ', smul_smul, show p * q i = _ from Nat.mul_div_cancel' hd]
  refine ⟨R,?_⟩
  rw [shifted_sum]
  have h1 := hp.one_lt
  have hlast : (∑ i ∈ range p, p.choose (i+1) • D ^ i) =
      (∑ i ∈ range (p-1), p.choose (i+1) • D ^ i) + D ^ (p-1) := by
    conv => lhs; arg 1; rw [show p = p-1+1 by omega]
    rw [Finset.sum_range_succ, show p-1+1=p by omega, Nat.choose_self, one_smul]
  have hfst : (∑ i ∈ range (p-1), p.choose (i+1) • D ^ i) =
      p • (1 + D*R) := by
    rw [show p-1=p-2+1 by omega, Finset.sum_range_succ', smul_add, h,
      pow_zero, zero_add, Nat.choose_one_right, add_comm]
  exact hlast.trans ((congrArg (fun y => y + D ^ (p-1)) hfst).trans (add_comm _ _))

end Cycle
end WY
end

noncomputable section
namespace WY.Cycle
open Finset

variable {A : Type} [AddCommGroup A] {p : ℕ}

def profile (p : ℕ) (σ : Module.End ℤ A) (α : A →ₗ[ℤ] ℤ) : A →ₗ[ℤ] (Fin (p-1) → ℤ) :=
  LinearMap.pi fun i => α.comp (σ ^ i.val)

theorem profile_apply (σ : Module.End ℤ A) (α : A →ₗ[ℤ] ℤ) (x : A) (i : Fin (p-1)) :
    profile p σ α x i = α ((σ ^ i.val) x) := rfl

variable {σ : Module.End ℤ A} {α : A →ₗ[ℤ] ℤ}

theorem profile_zero (hp : p.Prime) {x : A} (hx : profile p σ α x = 0) : α x = 0 := by
  have hh := hp.one_lt
  have e := congrFun hx ⟨0,by omega⟩
  simpa only [profile_apply, pow_zero, one_apply_eq_self, Pi.zero_apply] using e

theorem fixed_sum (hσ : σ ^ p = 1) (x : A) :
    σ ((∑ i ∈ range p, σ ^ i) x) = (∑ i ∈ range p, σ ^ i) x := by
  have e := mul_geom_sum σ p
  rw [hσ, sub_self, sub_mul, one_mul] at e
  exact DFunLike.congr_fun (sub_eq_zero.mp e) x

theorem profile_fixed (ha : ∀ x, σ x = x → α x = 0) {x : A} (hx : σ x = x) :
    profile p σ α x = 0 := by
  have he (i : ℕ) : (σ^i) x = x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hx]
  funext i
  rw [profile_apply, he, ha x hx, Pi.zero_apply]

theorem profile_stable (hp : p.Prime) (hσ : σ ^ p = 1) (ha : ∀ x, σ x = x → α x = 0)
    {x : A} (hx : profile p σ α x = 0) : profile p σ α (σ x) = 0 := by
  have he := ha _ (fixed_sum hσ x)
  rw [LinearMap.sum_apply, map_sum] at he
  have hz (i : ℕ) (hi : i < p-1) : α ((σ ^ i) x) = 0 := congrFun hx ⟨i,hi⟩
  have hzero : (∑ i ∈ range (p-1), α ((σ ^ i) x)) = 0 :=
    sum_eq_zero fun i hi => hz i (mem_range.mp hi)
  have hh := hp.one_lt
  conv at he => lhs; arg 1; rw [show p=p-1+1 by omega]
  rw [sum_range_succ, hzero, zero_add] at he
  funext i
  rw [profile_apply, ← mul_apply_eq_comp, ← pow_succ, Pi.zero_apply]
  by_cases hi : i.val+1 < p-1
  · exact hz _ hi
  rw [show i.val+1=p-1 by omega, he]

theorem profile_shift (hp : p.Prime) (hσ : σ ^ p = 1) (ha : ∀ x, σ x = x → α x = 0)
    {x y : A} (hx : profile p σ α x = profile p σ α y) :
    profile p σ α ((σ-1) x) = profile p σ α ((σ-1) y) := by
  have hh := profile_stable hp hσ ha (x:=x-y) (by rw [map_sub,hx,sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at hh
  rw [LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self,
    map_sub, map_sub, hx, hh]

theorem profile_top (hp : p.Prime) (hσ : σ ^ p = 1) (ha : ∀ x, σ x = x → α x = 0)
    (x : A) : ∃ z : A, profile p σ α (((σ-1)^(p-1)) x) =
      -(p • profile p σ α (x + (σ-1) z)) := by
  obtain ⟨R,hR⟩ := correction σ hp
  have he := profile_fixed (p:=p) ha (fixed_sum hσ x)
  rw [hR, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
    one_apply_eq_self, mul_apply_eq_comp, map_add, map_nsmul] at he
  exact ⟨R x, eq_neg_of_add_eq_zero_left he⟩

theorem profile_nsmul_cancel {x y : Fin (p-1) → ℤ} (hp : p.Prime)
    (h : p • x = p • y) : x = y := by
  funext i
  have hi := congrFun h i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hp.ne_zero) hi

theorem profile_high (hp : p.Prime) (hσ : σ ^ p = 1) (ha : ∀ x, σ x = x → α x = 0)
    (hne : ∃ x : A, ¬ (p : ℤ) ∣ α x) :
    ∃ x : A, ∀ y : A, profile p σ α (((σ-1)^(p-2)) x) ≠ p • profile p σ α y := by
  by_contra! he
  have hh := hp.one_lt
  let D := σ-1
  let F := profile p σ α
  have hstep (x : A) : ∃ t : A, F x = F (D t) := by
    obtain ⟨y, hy⟩ := he x
    obtain ⟨z,hz⟩ := profile_top hp hσ ha x
    have hs : F ((D^(p-2)) x) = F (p • y) := by rw [map_nsmul]; exact hy
    have hq := profile_shift hp hσ ha hs
    rw [← mul_apply_eq_comp, ← pow_succ', show p-2+1=p-1 by omega, hz,
      map_nsmul, map_nsmul] at hq
    have hc : F (-(x + D z)) = F (D y) := by
      apply profile_nsmul_cancel hp
      rw [map_neg, smul_neg]
      exact hq
    refine ⟨-(z+y),?_⟩
    rw [map_neg, map_add, map_neg, map_add, ← hc, map_neg, map_add]
    abel
  have hpow (m : ℕ) (x : A) : ∃ z : A, F x = F ((D^m) z) := by
    induction m generalizing x with
    | zero => exact ⟨x,rfl⟩
    | succ m ih =>
      obtain ⟨y,hy⟩ := hstep x
      obtain ⟨z,hz⟩ := ih y
      refine ⟨z,hy.trans ?_⟩
      rw [pow_succ', mul_apply_eq_comp]
      exact profile_shift hp hσ ha hz
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,hz⟩ := hpow (p-1) x
  obtain ⟨t,ht⟩ := profile_top hp hσ ha z
  have eq : F x = F (-(p • (z + D t))) := by rw [hz,map_neg,map_nsmul]; exact ht
  have e := profile_zero hp (σ:=σ) (α:=α) (x:=x - -(p • (z + D t)))
    (by rw [map_sub]; exact sub_eq_zero.mpr eq)
  rw [map_sub, map_neg, map_nsmul, nsmul_eq_mul, sub_eq_zero] at e
  exact hx ⟨-α (z + D t), by rw [e, mul_neg]⟩

end WY.Cycle
end

noncomputable section
namespace WY.Cycle
open Module

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G} {d : ℕ}

theorem reduced_dim (D : coSubmodule h →ₗ[ℤ] (Fin d → ℤ)) :
    finrank k (Space G ⧸ reducedKer D) ≤ d := by
  classical
  obtain ⟨s,hs⟩ := Module.projective_lifting_property D.rangeRestrict
    LinearMap.id D.surjective_rangeRestrict
  let Y := reducedKer D
  let b := Module.finBasis ℤ ↥D.range
  let v := fun i => Y.mkQ (liftVec h (s (b i)))
  let U := Submodule.span k (Set.range v)
  have hsU (u : D.range) : Y.mkQ (liftVec h (s u)) ∈ U := by
    rw [← b.sum_repr u, map_sum, map_sum, map_sum]
    apply U.sum_mem
    intro i _
    rw [map_smul, map_smul, map_zsmul, ← Int.cast_smul_eq_zsmul k]
    exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f:=v) i))
  have hwU (w : coSubmodule h) : Y.mkQ (liftVec h w) ∈ U := by
    have he : D.rangeRestrict (s (D.rangeRestrict w)) = D.rangeRestrict w :=
      DFunLike.congr_fun hs (D.rangeRestrict w)
    have hd : D (w - s (D.rangeRestrict w)) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val he.symm))
    have hzero := reducedKer_mem hd
    rw [map_sub, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_sub, sub_eq_zero] at hzero
    exact hzero.symm ▸ hsU _
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := Y.mkQ_surjective y
    refine liftVec_induction h (P:=fun a => Y.mkQ a ∈ U) hwU ?_ ?_ ?_ x
    · rw [map_zero]; exact U.zero_mem
    · intro a b ha hb
      rw [map_add]; exact U.add_mem ha hb
    · intro c a ha
      rw [map_smul]; exact U.smul_mem _ ha
  have he : finrank k U ≤ Fintype.card (Fin (finrank ℤ ↥D.range)) :=
    finrank_range_le_card (R:=k) v
  rw [hU, finrank_top, Fintype.card_fin] at he
  have hm := D.range.finrank_le
  rw [finrank_pi, Fintype.card_fin] at hm
  exact he.trans hm

variable {p : ℕ} [CharP k p]

omit [CharP k p] in
theorem profile_reduced_stable (σ : ↥(WY.WG h)) (α : coSubmodule h →ₗ[ℤ] ℤ)
    (hp : p.Prime) (hσ : actLinear σ ^ p = 1)
    (ha : ∀ w, actLinear σ w = w → α w = 0) :
    ∀ x ∈ reducedKer (profile p (actLinear σ) α),
      (wtAct σ - 1) x ∈ reducedKer (profile p (actLinear σ) α) := by
  let Y := reducedKer (profile p (actLinear σ) α)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    rw [LinearMap.sub_apply, one_apply_eq_self, wtAct_lift]
    exact Y.sub_mem (reducedKer_mem (profile_stable hp hσ ha hw)) (reducedKer_mem hw)
  | zero => rw [map_zero]; exact Y.zero_mem
  | add _ _ _ _ hu hv => rw [map_add]; exact Y.add_mem hu hv
  | smul c _ _ hu => rw [map_smul]; exact Y.smul_mem c hu

theorem profile_reduced_top (σ : ↥(WY.WG h)) (α : coSubmodule h →ₗ[ℤ] ℤ)
    (hp : p.Prime) (hσ : actLinear σ ^ p = 1)
    (ha : ∀ w, actLinear σ w = w → α w = 0) (x : Space G) :
    ((wtAct σ - 1)^(p-1)) x ∈ reducedKer (profile p (actLinear σ) α) := by
  let Y := reducedKer (profile p (actLinear σ) α)
  refine liftVec_induction h (P:=fun a => ((wtAct σ - 1)^(p-1)) a ∈ Y) ?_ ?_ ?_ ?_ x
  · intro w
    obtain ⟨z,hz⟩ := profile_top hp hσ ha w
    have he : profile p (actLinear σ) α
        (((actLinear σ - 1)^(p-1)) w + p • (w + (actLinear σ - 1) z)) = 0 := by
      rw [map_add, map_nsmul, hz, neg_add_cancel]
    have hzero := reducedKer_mem he
    rw [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p,
      zero_smul, add_zero] at hzero
    rw [pow_lift]
    exact hzero
  · rw [map_zero]; exact Y.zero_mem
  · intro a b ha hb
    rw [map_add]; exact Y.add_mem ha hb
  · intro c a ha
    rw [map_smul]; exact Y.smul_mem c ha

theorem profile_reduced_high [IsAlgClosed k]
    (σ : ↥(WY.WG h)) (α : coSubmodule h →ₗ[ℤ] ℤ)
    (hp : p.Prime) (hσ : actLinear σ ^ p = 1)
    (ha : ∀ w, actLinear σ w = w → α w = 0)
    (hne : ∃ w, ¬ (p : ℤ) ∣ α w) :
    ∃ x, ((wtAct σ - 1)^(p-2)) x ∉ reducedKer (profile p (actLinear σ) α) := by
  obtain ⟨w,hw⟩ := profile_high hp hσ ha hne
  refine ⟨liftVec h w,?_⟩
  rw [pow_lift]
  intro hm
  obtain ⟨z,hz⟩ := lift_reducedKer hp hm
  exact hw z hz

end WY.Cycle
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

def RegularCentral (G : Set (M k n)) :=
  ∀ w, co G w → (∀ y, leviLie G w y → diag y) →
    ∀ g, normal G g → block w g → diag g

namespace Cycle

theorem choose_separator (U : Submodule ℤ (coSubmodule h)) :
    ∃ w ∈ U, ∀ i j, w.val i = w.val j → ∀ u ∈ U, u.val i = u.val j := by
  have aux (s : Finset (Fin n × Fin n)) :
      ∃ w ∈ U, ∀ p ∈ s, w.val p.1 = w.val p.2 → ∀ u ∈ U, u.val p.1 = u.val p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,U.zero_mem,by simp⟩
    | @insert p s _ ih =>
      obtain ⟨w,hw,hs⟩ := ih
      by_cases hp : ∀ u ∈ U, u.val p.1 = u.val p.2
      · refine ⟨w,hw,fun q hq he => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp
        · exact hs q hq he
      push Not at hp
      obtain ⟨u,hu,hne⟩ := hp
      obtain ⟨t,ht⟩ := combine_avoids w.val u.val
      refine ⟨w + t • u,U.add_mem hw (U.smul_mem t hu),fun q hq he => ?_⟩
      obtain ⟨he₁,he₂⟩ := ht q.1 q.2 he
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (hne he₂).elim
      · exact hs q hq he₁
  obtain ⟨w,hw,hs⟩ := aux Finset.univ
  exact ⟨w,hw,fun i j => hs (i,j) (Finset.mem_univ _)⟩

theorem block_pt [Infinite k] {w : Fin n → ℤ} {x : M k n} :
    block w x ↔ ∀ c : kˣ, Commute x (pt w c) := by
  constructor
  · intro hx c
    apply (diag_comm (pt_diag w c)).mpr
    intro i j hne
    have he : w i = w j := Classical.byContradiction fun hn => hne (hx i j hn)
    simp only [pt,Matrix.diagonal_apply_eq,he]
  · intro hx i j hne
    by_contra hn
    apply hne
    apply zpow_eq_ext (k:=k)
    intro c
    have he := (diag_comm (pt_diag w c)).mp (hx c) i j hn
    simpa only [pt,Matrix.diagonal_apply_eq] using he

theorem weyl_eq_one (g : Norm G) (hg : diag g.val) : weyl h g = 1 := by
  apply Subtype.ext
  ext t : 1
  apply Subtype.ext
  exact (commute_iff_conj h g t.val).mp (diagonal_commute hg t.property.2)

def coordL (h : GroupData G) (i : Fin n) : coSubmodule h →ₗ[ℤ] ℤ where
  toFun w := w.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff (h : GroupData G) (i j : Fin n) : coSubmodule h →ₗ[ℤ] ℤ :=
  coordL h i - coordL h j

theorem diff_apply (h : GroupData G) (i j : Fin n) (w : coSubmodule h) :
    diff h i j w = w.val i - w.val j := rfl

theorem detect_root [Infinite k] (hreg : RegularCentral G)
    (σ : ↥(WY.WG h)) (hs : σ ≠ 1) :
    ∃ (i j : Fin n) (y : M k n), i ≠ j ∧ lie G y ∧ y i j ≠ 0 ∧
      ∀ u, actLinear σ u = u → diff h i j u = 0 := by
  obtain ⟨g,hg⟩ := σ.property
  have hσ : weyl h g = σ := Subtype.ext hg
  let U := LinearMap.ker (actLinear σ - 1)
  obtain ⟨w,hw,he⟩ := choose_separator U
  have haw : act (weyl h g) w = w := by
    rw [hσ]
    change actLinear σ w = w
    exact sub_eq_zero.mp hw
  have hb : block w.val g.val := block_pt.mpr ((act_fixed_iff h g w).mp haw)
  have hne : ¬ ∀ y, leviLie G w.val y → diag y :=
    fun e => hs (hσ.symm.trans (weyl_eq_one g (hreg w.val w.property e _ g.property hb)))
  unfold diag at hne
  push Not at hne
  obtain ⟨y,hy,i,j,hij,hny⟩ := hne
  have hw' : w.val i = w.val j := Classical.byContradiction fun hn => hny (hy.2 i j hn)
  refine ⟨i,j,y,hij,hy.1,hny,fun u hu => ?_⟩
  exact sub_eq_zero.mpr (he _ _ hw' u (sub_eq_zero.mpr hu))

theorem order_prime (h : GroupData G) {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card ↥(W G)) :
    ∃ σ : ↥(WY.WG h), σ ≠ 1 ∧ σ ^ p = 1 := by
  have := wg_finite h
  rw [← wg_card h] at hp
  obtain ⟨σ,hs⟩ := exists_prime_orderOf_dvd_card' p hp
  refine ⟨σ,fun he => ?_,hs ▸ pow_orderOf_eq_one σ⟩
  rw [he,orderOf_one] at hs
  exact (Fact.out : p.Prime).ne_one hs.symm

theorem pow_period [Infinite k] (σ : ↥(WY.WG h)) {p : ℕ} (hs : σ ^ p = 1) :
    actLinear σ ^ p = 1 ∧ wtAct σ ^ p = 1 := by
  have hp (m : ℕ) (w : coSubmodule h) :
      (actLinear σ ^ m) w = act (σ^m) w := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact (act_one w).symm
    | succ m ih =>
      rw [pow_succ', pow_succ' σ, mul_apply_eq_comp, ih]
      exact (act_mul σ (σ^m) w).symm
  have he : actLinear σ ^ p = 1 := by
    apply LinearMap.ext
    intro w
    rw [hp, hs]
    exact act_one w
  refine ⟨he,?_⟩
  have hv (m : ℕ) (w : coSubmodule h) :
      (wtAct σ ^ m) (liftVec h w) = liftVec h ((actLinear σ ^ m) w) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' (actLinear σ), mul_apply_eq_comp, mul_apply_eq_comp, ih,
        wtAct_lift]
  apply LinearMap.ext
  intro x
  rw [one_apply_eq_self]
  refine liftVec_induction h (P:=fun v => (wtAct σ ^ p) v = v) ?_ ?_ ?_ ?_ x
  · intro w; rw [hv,he,one_apply_eq_self]
  · rw [map_zero]
  · intro a b ha hb; rw [map_add,ha,hb]
  · intro c a ha; rw [map_smul,ha]

end Cycle
end WY
end

noncomputable section
namespace WY.Cycle
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem tor_conj_entry (w : Fin n → ℤ) (t : kˣ) (x : M k n) (i j : Fin n) :
    (pt w t * x * (pt w t)⁻¹) i j = ((t ^ (w i - w j) : kˣ) : k) * x i j := by
  have hinv : (pt w t)⁻¹ = pt (-w) t := by
    apply Matrix.inv_eq_right_inv
    rw [← pt_add, add_neg_cancel, pt_zero]
  rw [hinv]
  simp only [pt, Pi.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub,
    zpow_neg, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

theorem block_coordinate [Infinite k] (h : GroupData G)
    {w : Fin n → ℤ} (hw : co G w) {x : M k n} (hx : lie G x)
    {i j : Fin n} (he : w i = w j) (hn : x i j ≠ 0) :
    ∃ y, leviLie G w y ∧ y i j ≠ 0 := by
  have aux (s : Finset (Fin n × Fin n)) : ∃ y, lie G y ∧ y i j ≠ 0 ∧
      ∀ a ∈ s, w a.1 ≠ w a.2 → y a.1 a.2 = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,hn,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨y,hy,hny,hs⟩ := ih
      by_cases ha : w a.1 = w a.2
      · refine ⟨y,hy,hny,fun b hb hne => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact (hne ha).elim
        · exact hs b hbs hne
      have hsep : ∃ t : kˣ, ((t^(w a.1 - w a.2) : kˣ) : k) ≠ 1 := by
        by_contra! hf
        exact (sub_ne_zero.mpr ha) (zpow_eq_ext (k:=k) (fun t => by simp [hf t]))
      obtain ⟨t,ht⟩ := hsep
      let c := ((t^(w a.1 - w a.2) : kˣ) : k)
      let z := pt w t * y * (pt w t)⁻¹ - c • y
      have hz : lie G z := (tangentSpace h).sub_mem (lie_conj h hy (hw t)) (lie_scale h hy c)
      have hz' (r q) : z r q = (((t^(w r - w q) : kˣ) : k) - c) * y r q := by
        unfold z
        rw [Matrix.sub_apply, tor_conj_entry, Matrix.smul_apply,
          smul_eq_mul, sub_mul]
      refine ⟨z,hz,?_,fun b hb hne => ?_⟩
      · rw [hz', he, sub_self, zpow_zero, Units.val_one]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hny
      · rw [hz']
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact (congrArg (fun v : k => v * y b.1 b.2) (sub_self c)).trans (zero_mul _)
        · rw [hs b hbs hne, mul_zero]
  obtain ⟨y,hy,hny,hs⟩ := aux Finset.univ
  exact ⟨y,⟨hy,fun r q => hs (r,q) (Finset.mem_univ _)⟩,hny⟩

theorem commute_back (h : GroupData G) {g x y : M k n} (hg : g ∈ G)
    (hc : Commute y (g * x * g⁻¹)) : Commute (g⁻¹ * y * g) x := by
  have he := congrArg (fun z : M k n => g⁻¹ * z * g) hc.eq
  simp only [Matrix.mul_assoc] at he
  rw [Matrix.nonsing_inv_mul _ (h.det hg), Matrix.mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hg)] at he
  change g⁻¹ * y * g * x = x * (g⁻¹ * y * g)
  simpa only [Matrix.mul_assoc] using he

end WY.Cycle
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {A B : Weight n} {x y : M k n} {i j : Fin n}

def OnWeight (G : Set (M k n)) (A : Weight n) (x : M k n) : Prop :=
  ∀ r q, x r q ≠ 0 → ∀ w, co G w → w r - w q = A w

theorem onWeight_pick [Infinite k] (h : GroupData G) (hx : lie G x) (hne : x i j ≠ 0) :
    ∃ u, lie G u ∧ OnWeight G (WG.wt i j) u ∧ u i j ≠ 0 := by
  obtain ⟨F,hf,ha,h0,he⟩ := project_line h hx (WG.wt i j)
  refine ⟨_,of_jet2 h hf h0,fun r q hu => ?_,?_⟩
  · have hfit : fits G (WG.wt i j) 1 r q :=
      Classical.byContradiction fun hnf => hu (ha 1 (by decide) r q hnf)
    simpa only [fits, Nat.cast_one, mul_one] using hfit
  · change (F i j).coeff 1 ≠ 0
    rw [he i j (fun _ _ => by simp [WG.wt])]
    exact hne

theorem OnWeight.mul (hx : OnWeight G A x) (hy : OnWeight G B y) :
    OnWeight G (A+B) (x*y) := by
  intro i j hne w hw
  have hm : ∃ l, x i l * y l j ≠ 0 := by
    by_contra! hm
    exact hne ((Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ => hm l))
  obtain ⟨l,hl⟩ := hm
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp hl
  rw [Pi.add_apply,← hx _ _ hx' w hw,← hy _ _ hy' w hw]
  abel

theorem OnWeight.conj (hx : OnWeight G A x) {w : Fin n → ℤ} (hw : co G w) (t : kˣ) :
    pt w t * x * (pt w t)⁻¹ = ((t ^ A w : kˣ) : k) • x := by
  ext r q
  rw [Cycle.tor_conj_entry,Matrix.smul_apply,smul_eq_mul]
  by_cases hzero : x r q = 0
  · rw [hzero,mul_zero,mul_zero]
  rw [hx r q hzero w hw]

theorem OnWeight.block (hx : OnWeight G A x) {w : Fin n → ℤ} (hw : co G w)
    (he : A w = 0) : WG.block w x := by
  intro r q hne
  by_contra hn
  exact hne (sub_eq_zero.mp ((hx _ _ hn _ hw).trans he))

theorem OnWeight.opposite_block (hx : OnWeight G A x) (hy : OnWeight G (-A) y)
    (w : Fin n → ℤ) (hw : co G w) : WG.block w (x*y-y*x) := by
  have hf := (hx.mul hy).block hw (by rw [add_neg_cancel]; rfl)
  have hg := (hy.mul hx).block hw (by rw [neg_add_cancel]; rfl)
  exact fun r q he => by rw [Matrix.sub_apply,hf r q he,hg r q he,sub_zero]

theorem OnWeight.diag_action (hx : OnWeight G A x)
    {w : Fin n → ℤ} (hw : co G w) (v : Fin n → k) (hv : ∀ i, v i = w i) :
    Matrix.diagonal v * x - x * Matrix.diagonal v = (A w : k) • x := by
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, mul_comm (x i j), ← sub_mul, hv, hv, ← Int.cast_sub]
  by_cases hne : x i j = 0
  · rw [hne,mul_zero,mul_zero]
  rw [hx i j hne _ hw]

theorem OnWeight.square_zero [CharP k 2] (h : GroupData G)
    (hn : RootNonzero G) (hx : lie G x) (hw : OnWeight G A x)
    (ha : ∃ v, co G v ∧ A v ≠ 0) : x*x = 0 := by
  have hs := square_lie h hx
  have hsq := hw.mul hw
  ext i j
  by_contra he
  by_cases hij : i = j
  · subst j
    obtain ⟨v,hv,hav⟩ := ha
    have he' := hsq i i he v hv
    rw [Pi.add_apply] at he'
    omega
  obtain ⟨w,hc,hne⟩ := hn (x*x) hs i j hij he
  have he' := hsq i j he _ hc
  apply hne
  rw [← sub_eq_zero,← Int.cast_sub,he',Pi.add_apply,Int.cast_add,← two_mul]
  have ht : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rw [ht,zero_mul]

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

theorem shear_zero {A : Module.End ℤ (coSubmodule h)} {m : ℕ}
    (hm : 0 < m) (hA : A^m=1) (v : coSubmodule h) (hv : A (A v-v) = A v-v) :
    A v = v := by
  have he (r : ℕ) : (A^r) v = v + r • (A v - v) := by
    induction r with
    | zero => rw [pow_zero,one_apply_eq_self,zero_smul,add_zero]
    | succ r ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,hv,succ_nsmul]
      abel
  have hzero : m • (A v - v) = 0 := by
    have e := he m
    rw [hA,one_apply_eq_self] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext i
  have e : m • ((A v-v).val i) = (0:ℤ) :=
    congrArg (fun w : coSubmodule h => w.val i) hzero
  rw [nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Int.ofNat_ne_zero.mpr hm.ne')

theorem linear_reflection [Infinite k] (σ : ↥(WY.WG h)) (f : coSubmodule h →ₗ[ℤ] ℤ)
    (hfix : ∀ u, actLinear σ u = u ↔ f u = 0) (u : coSubmodule h) :
    f (actLinear σ u) = -f u := by
  by_cases hzero : f u = 0
  · rw [(hfix u).mpr hzero,hzero,neg_zero]
  let A := actLinear σ
  have hratio (v : coSubmodule h) : f (A u) * f v = f u * f (A v) := by
    have hz : f (f v • u - f u • v) = 0 := by
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    have he : A (f v • u - f u • v) = f v • u - f u • v := (hfix _).mpr hz
    have he' : f (A (f v • u - f u • v)) = 0 := by rw [he,hz]
    rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      sub_eq_zero] at he'
    exact (mul_comm _ _).trans he'
  have hpow (m : ℕ) : (f (A u))^m * f u = (f u)^m * f ((A^m) u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' (f (A u)), mul_assoc,ih, mul_left_comm, hratio,
        ← mul_assoc, ← pow_succ, pow_succ' A, mul_apply_eq_comp]
  have := wg_finite h
  have hm := orderOf_pos σ
  have hA : A^(orderOf σ) = 1 := (Cycle.pow_period σ (pow_orderOf_eq_one σ)).1
  have he := hpow (orderOf σ)
  rw [hA,one_apply_eq_self] at he
  have hp := congrArg abs (mul_right_cancel₀ hzero he)
  rw [abs_pow,abs_pow,pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hm.ne'] at hp
  have hne : f (A u) ≠ f u := by
    intro heq
    have hu : A (A u-u)=A u-u :=
      (hfix _).mpr (by rw [map_sub,heq,sub_self])
    exact hzero ((hfix _).mp (shear_zero hm hA u hu))
  exact (abs_eq_abs.mp hp).resolve_left hne

theorem weyl_trivial [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (σ : ↥(WY.WG h)) (hs : ∀ w : Co G, act σ w = w) : σ = 1 := by
  obtain ⟨g,hg⟩ := σ.property
  have he : weyl h g = σ := Subtype.ext hg
  rw [← he] at hs ⊢
  apply Cycle.weyl_eq_one
  apply (fixed_co_iff_diag ht hm g.property.1).mp
  intro w hw
  apply Cycle.block_pt.mpr
  exact (act_fixed_iff h g ⟨w,hw⟩).mp (hs _)

theorem reflection_order [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (g : Norm G) {i j : Fin n} (hsep : ∃ v, co G v ∧ v i ≠ v j)
    (hr : ∀ w, co G w → ((∀ c : kˣ, Commute g.val (pt w c)) ↔ w i = w j)) :
    orderOf (weyl h g) = 2 := by
  let σ := weyl h g
  let f := Cycle.diff h i j
  have hfix (u : coSubmodule h) : actLinear σ u = u ↔ f u = 0 := by
    exact (act_fixed_iff h g u).trans ((hr _ u.property).trans sub_eq_zero.symm)
  apply orderOf_eq_prime
  · apply weyl_trivial h ht hm
    intro w
    let u : coSubmodule h := w
    have he := (hfix (actLinear σ u + u)).mpr (by
      rw [map_add,linear_reflection σ f hfix u,neg_add_cancel])
    rw [map_add,add_comm (actLinear σ u) u,add_left_inj] at he
    rw [pow_two,act_mul]
    exact he
  · intro he
    obtain ⟨v,hv,hne⟩ := hsep
    exact hne ((hr _ hv).mp ((act_fixed_iff h g ⟨v,hv⟩).mp
      (by rw [he]; exact act_one _)))

end WY
end

noncomputable section
namespace WY
open WG Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x : M k n} {i j : Fin n}

structure RootLine (G : Set (M k n)) (x : M k n) (i j : Fin n) where
  group : GroupData G
  cls : closed G
  lx : lie G x
  pureX : OnWeight G (WG.wt i j) x
  nz : x i j ≠ 0
  w : Fin n → ℤ
  cw : co G w
  sep : ∀ a b, w a = w b → ∀ v, co G v → v a = v b
  pos : w j < w i
  F : M k[X] n
  pointF : point G F
  start : F.map (evalRingHom 0) = 1
  detF : F.det = 1
  lin : ∀ a b, (F a b).coeff 1 = x a b
  alignedF : ∀ r a b, ¬ fits G (WG.wt i j) r a b → (F a b).coeff r = 0

namespace RootLine

theorem exists_line [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hx : lie G x) (hp : OnWeight G (WG.wt i j) x)
    (hij : i ≠ j) (hn : x i j ≠ 0) : Nonempty (RootLine G x i j) := by
  obtain ⟨v,hv,hnv⟩ := wt_nonzero h hi hc ht hm hx hij hn
  obtain ⟨u,_,hu⟩ := Cycle.choose_separator (⊤ : Submodule ℤ (coSubmodule h))
  have hsep (a b) (hab : u.val a = u.val b) (w) (hw : co G w) : w a = w b :=
    hu a b hab ⟨w,hw⟩ (Submodule.mem_top)
  have hne : u.val i ≠ u.val j := fun e => hnv (sub_eq_zero.mpr (hsep i j e v hv))
  obtain ⟨w,hw,hs,he⟩ : ∃ w, co G w ∧
      (∀ a b, w a = w b → ∀ v, co G v → v a = v b) ∧ w j < w i := by
    rcases hne.lt_or_gt with hlt|hgt
    · exact ⟨-u.val,h.co_neg u.property,fun a b e => hsep a b (neg_injective e),neg_lt_neg hlt⟩
    · exact ⟨u.val,u.property,hsep,hgt⟩
  obtain ⟨F,hf,h0,hd,he',ha⟩ := root_curve_full h hi hc ht hm hx hij hn
  refine ⟨⟨h,hc,hx,hp,hn,w,hw,hs,he,F,hf,h0,hd,fun a b => ?_,ha⟩⟩
  by_cases hfit : fits G (WG.wt i j) 1 a b
  · exact he' a b hfit
  rw [ha 1 a b hfit]
  symm
  by_contra hn'
  exact hfit (fun w hw => by simpa only [Nat.cast_one,mul_one] using hp a b hn' w hw)

variable (R : RootLine G x i j)

def u (s : k) : M k n := R.F.map (evalRingHom s)

theorem u_mem (s : k) : R.u s ∈ G := by
  apply R.cls
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hdet : (R.u s).det = 1 := by
      have e := RingHom.map_det (evalRingHom s) R.F
      rw [R.detF,map_one] at e
      exact e.symm
    rw [hdet]
    exact isUnit_one
  · have e : R.u s = R.F.map (aeval s) := by
      ext a b
      simp [u]
    rw [e]
    exact point_map R.pointF (aeval s)

theorem u_zero : R.u 0 = 1 := R.start

theorem d_pos : 0 < WG.wt i j R.w := sub_pos.mpr R.pos

theorem align {a b : Fin n} {r : ℕ} (he : (R.F a b).coeff r ≠ 0) :
    fits G (WG.wt i j) r a b := Classical.byContradiction fun hn => he (R.alignedF r a b hn)

theorem mono {a b : Fin n} {r : ℕ} (he : (R.F a b).coeff r ≠ 0) :
    R.F a b = C ((R.F a b).coeff r) * X^r := by
  ext m
  rw [coeff_C_mul_X_pow]
  by_cases hr : r = m
  · subst m
    simp
  have hm : (R.F a b).coeff m = 0 := by
    by_contra hne
    exact hr (Int.ofNat_inj.mp (mul_left_cancel₀ R.d_pos.ne'
      (((R.align he) R.w R.cw).symm.trans ((R.align hne) R.w R.cw))))
  simp [hm,Ne.symm hr]

theorem u_mono (s : k) {a b : Fin n} {r : ℕ} (he : (R.F a b).coeff r ≠ 0) :
    R.u s a b = (R.F a b).coeff r * s^r := by
  have hu : R.u s a b = eval s (R.F a b) := rfl
  rw [hu]
  exact (congrArg (eval s) (R.mono he)).trans (by simp)

theorem u_coord (s : k) : R.u s i j = x i j * s := by
  rw [R.u_mono s (show (R.F i j).coeff 1 ≠ 0 by rw [R.lin]; exact R.nz),R.lin,pow_one]

theorem u_inj : Function.Injective R.u :=
  fun s t he => mul_left_cancel₀ R.nz (by rw [← R.u_coord,← R.u_coord,he])

theorem u_nz {s : k} (hs : s ≠ 0) : R.u s ≠ 1 := fun he => hs (R.u_inj (he.trans R.u_zero.symm))

theorem u_fixed (s : k) : fixed {v | co G v ∧ v i = v j} (R.u s) := by
  intro v hv a b hab
  have hz : R.F a b = 0 := by
    ext r
    rw [coeff_zero]
    apply R.alignedF
    intro he
    specialize he v hv.1
    rw [WG.wt,hv.2,sub_self,zero_mul] at he
    exact hab (sub_eq_zero.mp he)
  simp [u,hz]

theorem u_high (s : k) : WN.High R.w (WG.wt i j R.w) (R.u s - 1) := by
  intro a b hab
  have he : R.F a b = C ((R.F a b).coeff 0) := by
    ext r
    rcases eq_or_ne r 0 with rfl|hne
    · simp
    rw [coeff_C,ite_eq_right hne]
    apply R.alignedF
    intro hv
    exact (not_le.mpr hab) ((le_mul_of_one_le_right R.d_pos.le (by omega : 1 ≤ (r:ℤ))).trans
      (hv R.w R.cw).symm.le)
  rw [Matrix.sub_apply,sub_eq_zero,← R.u_zero]
  unfold u
  rw [Matrix.map_apply,Matrix.map_apply,he]
  simp

theorem ray (s : k) : Ray G R.w i j (R.u s) :=
  ⟨R.u_mem s,R.u_fixed s,fun a b hab => R.u_high s a b
    (hab.trans_le (Int.add_one_le_of_lt R.d_pos))⟩

theorem u_scale {v : Fin n → ℤ} (hv : co G v) (c : kˣ) (s : k) :
    pt v c * R.u s * (pt v c)⁻¹ = R.u (((c ^ WG.wt i j v : kˣ) : k) * s) := by
  ext a b
  rw [Cycle.tor_conj_entry]
  by_cases he : ∃ r : ℕ, (R.F a b).coeff r ≠ 0
  · obtain ⟨r,hr⟩ := he
    rw [R.u_mono s hr,R.u_mono _ hr,R.align hr v hv,zpow_mul,zpow_natCast,
      Units.val_pow_eq_pow_val,mul_pow,mul_left_comm]
  push Not at he
  have hz : R.F a b = 0 := by ext r; rw [he,coeff_zero]
  simp [u,hz]

end RootLine

structure RankLine (G : Set (M k n)) (x : M k n) (i j : Fin n) extends RootLine G x i j where
  z : M k n
  norm : normal G z
  refl : ∀ v, co G v → ((∀ c : kˣ, Commute z (pt v c)) ↔ v i = v j)
  cell : ∀ u, Ray G w i j u → u ≠ 1 → WN.OpenCell w (z⁻¹ * u)

theorem rank_line [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G)
    (hx : lie G x) (hp : OnWeight G (WG.wt i j) x)
    (hij : i ≠ j) (hn : x i j ≠ 0) : Nonempty (RankLine G x i j) := by
  obtain ⟨R⟩ := RootLine.exists_line h hi hc ht hm hx hp hij hn
  obtain ⟨z,hz,hf,hu⟩ := hr R.w R.cw R.sep i j R.pos ⟨_,R.ray 1,R.u_nz one_ne_zero⟩
  exact ⟨⟨R,z,hz,hf,hu⟩⟩

theorem rank_reflection [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) : RootReflection G := by
  intro y hy i j hij hn
  obtain ⟨x,hx,hp,hx'⟩ := onWeight_pick h hy hn
  obtain ⟨R⟩ := rank_line h hi hc ht hm hr hx hp hij hx'
  exact ⟨R.z,R.norm,R.refl⟩

end WY
end

noncomputable section
namespace WY
open WG WN

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x y : M k n}
    {i j : Fin n} {w : Fin n → ℤ} {D : Set (Fin n → ℤ)}

theorem negLower : Lower (-w) x ↔ High w 1 (x-1) := by
  constructor
  · intro hl a b he
    rw [Matrix.sub_apply,sub_eq_zero]
    exact hl a b (by simp only [Pi.neg_apply]; omega)
  · intro hh a b he
    simp only [Pi.neg_apply] at he
    exact sub_eq_zero.mp (hh a b (by omega))

theorem fix_mul [Infinite k] (hx : fixed D x) (hy : fixed D y) : fixed D (x*y) := by
  intro v hv
  exact Cycle.block_pt.mpr fun c =>
    (Cycle.block_pt.mp (hx _ hv) c).mul_left (Cycle.block_pt.mp (hy _ hv) c)

theorem fix_inv [Infinite k] (hx : fixed D x) (hu : IsUnit x.det) : fixed D x⁻¹ := by
  intro v hv
  apply Cycle.block_pt.mpr
  intro c
  change x⁻¹ * pt v c = pt v c * x⁻¹
  calc
    _ = x⁻¹ * (pt v c * x) * x⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    _ = _ := by rw [← (Cycle.block_pt.mp (hx _ hv) c).eq,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]

theorem Ray.lower (hx : Ray G w i j x) : Lower (-w) x := negLower.mpr hx.2.2

theorem Ray.mul [Infinite k] (h : GroupData G) (hx : Ray G w i j x) (hy : Ray G w i j y) :
    Ray G w i j (x*y) :=
  ⟨(h.group _ hx.1).2.2 _ hy.1,fix_mul hx.2.1 hy.2.1,negLower.mp (hx.lower.mul hy.lower)⟩

theorem Ray.inv [Infinite k] (h : GroupData G) (hx : Ray G w i j x) : Ray G w i j x⁻¹ :=
  ⟨(h.group _ hx.1).2.1,fix_inv hx.2.1 (h.det hx.1),negLower.mp hx.lower.inv⟩

theorem Ray.scale [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    (hx : Ray G w i j x) (t : k) : Ray G w i j (scaled (-w) x t) := by
  have hl := scaled_lower hx.lower t
  refine ⟨hc _ hl.unit (scaled_point h (h.co_neg hw) hx.lower (rational_point hx.1) t),
    ?_,negLower.mp hl⟩
  intro v hv a b he
  simp [scaled,hx.2.1 _ hv a b he]

theorem Ray.conj (hx : Ray G w i j x) (c : kˣ) :
    scaled (-w) x (c:k) = pt w c * x * (pt w c)⁻¹ := by
  ext a b
  rw [Cycle.tor_conj_entry,scaled,Matrix.of_apply,Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
  by_cases he : w b ≤ w a
  · rw [← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr he),mul_comm]
  have hn : a ≠ b := fun e => he (congrArg w e.symm).le
  rw [hx.lower a b (neg_le_neg (not_le.mp he).le),Matrix.one_apply_ne hn,zero_mul,mul_zero]

theorem normal_hi_block [Infinite k] (h : GroupData G) (hw : co G w) (hn : normal G x)
    (he : minor w x ≠ 0) : block w x := by
  have hh := normal_high h hw hn he
  have hi := hh.inv (h.group _ hn.1).1
  intro a b hab
  by_contra hnz
  have hz : (x*x⁻¹) a a = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : x a l = 0
    · rw [hl,zero_mul]
    have eq := normal_row h hw hn hnz hl
    have hwab : w b ≤ w a := le_of_not_gt fun ht => hnz (hh a b (sub_neg.mpr ht))
    rw [hi l a (by omega),mul_zero]
  rw [Matrix.mul_nonsing_inv _ (h.det hn.1),Matrix.one_apply_eq] at hz
  exact one_ne_zero hz

namespace RankLine

variable (R : RankLine G x i j)

theorem detZ : IsUnit R.z.det := R.group.det R.norm.1

theorem minor_zero [Infinite k] : minor R.w R.z⁻¹ = 0 := by
  by_contra he
  have hb := normal_hi_block R.group R.cw (R.group.norm_inv R.norm) he
  have hf : fixed {R.w} R.z⁻¹ := fun _ hh => (Set.mem_singleton_iff.mp hh).symm ▸ hb
  have hfi := fix_inv hf (R.group.det (R.group.norm_inv R.norm).1)
  rw [Matrix.nonsing_inv_nonsing_inv _ R.detZ] at hfi
  exact R.pos.ne' ((R.refl _ R.cw).mp (Cycle.block_pt.mp (hfi R.w rfl)))

theorem minor_iff [Infinite k] (hy : Ray G R.w i j y) :
    minor R.w (R.z⁻¹*y) = 0 ↔ y = 1 := by
  constructor
  · intro hm
    by_contra hn
    exact minor_ne.mpr (R.cell _ hy hn) hm
  · rintro rfl
    rw [Matrix.mul_one,R.minor_zero]

end RankLine
end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {b : Coeff k n}

def SingularBracket (G : Set (M k n)) :=
  ∀ y, lie G y → ∀ i j, i ≠ j → y i j ≠ 0 →
    (∀ w, co G w → (w i : k) = (w j : k)) →
    ∃ x z, lie G x ∧ lie G z ∧ OnWeight G (WG.wt i j) x ∧ diag (x*z-z*x) ∧ x*z-z*x ≠ 0

theorem pair_zero_right (b : Coeff k n) (x : M k n) : pair b x 0 = 0 := by
  simp [pair]

theorem OnWeight.commutes {A : Weight n} {x t : M k n}
    (hx : OnWeight G A x) (ht : diag t) (hv : vec t ∈ coSpace G)
    (he : ∀ w, co G w → (A w : k) = 0) : Commute x t := by
  apply (diag_comm ht).mpr
  intro i j hn
  have hv' (v : Fin n → k) (hmem : v ∈ coSpace G) : v i = v j := by
    induction hmem using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨w,rfl⟩ := hw
      rw [coVec, coVec, ← sub_eq_zero, ← Int.cast_sub, hx _ _ hn _ w.property, he _ w.property]
    | zero => rfl
    | add _ _ _ _ ha hb => rw [Pi.add_apply,Pi.add_apply,ha,hb]
    | smul _ _ _ ha => rw [Pi.smul_apply,Pi.smul_apply,ha]
  exact hv' _ hv

variable [IsAlgClosed k]

theorem tor_perfect_all (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G)
    (hz : ∀ w, co G w → Perfect b (centerLie G w)) :
    Perfect b (torLie G) := by
  obtain ⟨v,_,he⟩ := Cycle.choose_separator (⊤ : Submodule ℤ (coSubmodule h))
  have hd (y : M k n) (hy : leviLie G v.val y) : diag y := by
    intro i j hij
    by_contra hne
    obtain ⟨u,hu,hij'⟩ := wt_nonzero h hi hc ht hm hy.1 hij hne
    have eq : u i = u j := he i j
      (Classical.byContradiction fun hneq => hne (hy.2 i j hneq)) ⟨u,hu⟩ trivial
    exact hij' (sub_eq_zero.mpr eq)
  intro x hx hy
  have hcx : centerLie G v.val x :=
    ⟨⟨hx.1,diag_block hx.2 _⟩,fun y h => diagonal_commute hx.2 (hd y h)⟩
  exact hz _ v.property x hcx (fun y hcy => hy y ⟨hcy.1.1,hd y hcy.1⟩)

theorem root_nonzero_of_bracket (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G)
    (hb : InvPair G b) (hz : ∀ w, co G w → Perfect b (centerLie G w))
    (hbr : SingularBracket G) : RootNonzero G := by
  intro y hy i j hij hn
  by_contra! he
  obtain ⟨x,z,hx,hz',hw,hd,hne⟩ := hbr y hy i j hij hn he
  apply hne
  apply tor_perfect_all h hi hc ht hm hz _ ⟨bracket_lie h hx hz',hd⟩
  intro t ht'
  have heq : Commute x t := hw.commutes ht'.2 (tor_mem h hi hc ht hm ht') (by
    intro w hw'
    rw [WG.wt,Int.cast_sub,he _ hw',sub_self])
  rw [pair_bracket h hb hx hz' ht'.1,heq.eq,sub_self,pair_zero_right]

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {x y : M k n} {i j : Fin n}

theorem diff_transfer (h : GroupData G) {r q : Fin n}
    (hk : ∀ w : coSubmodule h, w.val i = w.val j → w.val r = w.val q)
    (u : Co G) (hu : coVec u i ≠ coVec u j)
    {x : Fin n → k} (hx : x ∈ coSpace G) (he : x i = x j) : x r = x q := by
  let R := projectDiff (coVec u) i j
  have hp (v : Co G) : R (coVec v) r = R (coVec v) q := by
    let a := u.val i - u.val j
    let b := v.val i - v.val j
    let w : coSubmodule h := ⟨a • v.val + (-b) • u.val,
      h.co_add (h.co_zsmul a v.property) (h.co_zsmul (-b) u.property)⟩
    have hw : w.val i = w.val j := by
      simp only [w,a,b,Pi.add_apply,Pi.smul_apply]
      simp only [zsmul_eq_mul,Int.cast_id]
      ring
    have heq : R (coVec v) = coVec w := by
      ext t
      change ((_ - _) • coVec v - (_ - _) • coVec u) t = _
      simp only [coVec,w,a,b,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
      simp only [smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_sub]
      ring
    rw [heq]
    exact congrArg (fun t : ℤ => (t : k)) (hk _ hw)
  have hr (v : Fin n → k) (hv : v ∈ coSpace G) : R v r = R v q := by
    induction hv using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨v,rfl⟩ := ha
      exact hp v
    | zero => rw [map_zero]; rfl
    | add a b _ _ ha hb => rw [map_add,Pi.add_apply,Pi.add_apply,ha,hb]
    | smul c a _ ha => rw [map_smul,Pi.smul_apply,Pi.smul_apply,ha]
  have hR : R x = (coVec u i - coVec u j) • x := by
    change _ - (x i - x j) • coVec u = _
    rw [he,sub_self,zero_smul,sub_zero]
  have ht := hr x hx
  rw [hR, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,smul_eq_mul] at ht
  exact mul_left_cancel₀ (sub_ne_zero.mpr hu) ht

theorem kernel_center (h : GroupData G) (hw : OnWeight G (WG.wt i j) x)
    (hx : lie G x) (hu : torLie G y) (hm : vec y ∈ coSpace G)
    (u : Co G) (hne : coVec u i ≠ coVec u j)
    (he : y i i = y j j) :
    ∃ w, co G w ∧ leviLie G w x ∧ centerLie G w y := by
  obtain ⟨w,hker,hsep⟩ := Cycle.choose_separator (LinearMap.ker (Cycle.diff h i j))
  have hwx : leviLie G w.val x := ⟨hx,hw.block w.property hker⟩
  refine ⟨w.val,w.property,hwx,⟨hu.1,diag_block hu.2 _⟩,fun z hz => Commute.symm ?_⟩
  apply (diag_comm hu.2).mpr
  intro r q hny
  have hw' : w.val r = w.val q := Classical.byContradiction fun hn => hny (hz.2 r q hn)
  have hk (v : coSubmodule h) (hv : v.val i = v.val j) : v.val r = v.val q :=
    hsep _ _ hw' v (sub_eq_zero.mpr hv)
  exact diff_transfer h hk u hne hm he

theorem square_bracket_comm [CharP k 2] (hx : x*x = 0) (y : M k n) :
    Commute x (x*y-y*x) := by
  have htwo : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have he (z : M k n) : -z = z := by
    symm
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← two_smul k,htwo,zero_smul]
  change x*(x*y-y*x)=(x*y-y*x)*x
  rw [mul_sub, sub_mul, ← mul_assoc x x, mul_assoc y x, hx, zero_mul,
    mul_zero, zero_sub, sub_zero, he, mul_assoc]

end WY
end

noncomputable section
namespace WY.Cycle
open WG Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G} {w : Fin n → ℤ}

def zSpace (G : Set (M k n)) (w : Fin n → ℤ) : Submodule k (Space G) :=
  Submodule.ofLinearComb {u | ∀ y, leviLie G w y → ∀ i j, y i j ≠ 0 → u.val i = u.val j}
    ⟨0,fun _ _ _ _ _ => rfl⟩ (by
      intro u hu v hv c d y hy i j he
      change c • u.val i + d • v.val i = c • u.val j + d • v.val j
      rw [hu y hy i j he, hv y hy i j he])

theorem zSpace_mem {u : Space G} :
    u ∈ zSpace G w ↔ ∀ y, leviLie G w y → ∀ i j, y i j ≠ 0 → u.val i = u.val j :=
  Iff.rfl

theorem zSpace_comm {u : Space G} :
    u ∈ zSpace G w ↔ ∀ y, leviLie G w y → Commute (diagonal u.val) y := by
  constructor
  · intro hu y hy
    apply Commute.symm
    apply (diag_comm (diagonal_diag u.val)).mpr
    intro i j he
    rw [diagonal_apply_eq,diagonal_apply_eq]
    exact zSpace_mem.mp hu y hy i j he
  · intro hu
    apply zSpace_mem.mpr
    intro y hy i j he
    have e := (diag_comm (diagonal_diag u.val)).mp (hu _ hy).symm i j he
    rwa [diagonal_apply_eq,diagonal_apply_eq] at e

theorem zSpace_le {d : ℕ} (D : coSubmodule h →ₗ[ℤ] (Fin d → ℤ))
    (hs : ∀ i j, w i = w j → ∀ v ∈ LinearMap.ker D, v.val i = v.val j) :
    reducedKer D ≤ zSpace G w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  apply zSpace_mem.mpr
  intro y hy i j he
  have hwij : w i = w j := Classical.byContradiction fun hn => he (hy.2 i j hn)
  exact congrArg (fun t : ℤ => (t : k)) (hs i j hwij v hv)

theorem zSpace_proper [Infinite k] (h : GroupData G) (hn : RootNonzero G)
    (hw : co G w) {i j : Fin n} {y : M k n} (hy : lie G y)
    (hij : i ≠ j) (he : w i = w j) (hnz : y i j ≠ 0) :
    zSpace G w ≠ ⊤ := by
  intro htop
  obtain ⟨z,hz,hneq⟩ := block_coordinate h hw hy he hnz
  obtain ⟨v,hv,hne⟩ := hn y hy i j hij hnz
  have hm : liftVec h ⟨v,hv⟩ ∈ zSpace G w := by rw [htop]; exact trivial
  exact hne (zSpace_mem.mp hm z hz i j hneq)

theorem zSpace_stable [Infinite k] (h : GroupData G) (σ : ↥(WY.WG h))
    (v : coSubmodule h) (hs : ∀ i j, v.val i = v.val j →
      (actLinear σ v).val i = (actLinear σ v).val j) :
    ∀ u ∈ zSpace G v.val, wtAct σ u ∈ zSpace G v.val := by
  obtain ⟨g,hg⟩ := σ.property
  have he : weyl h g = σ := Subtype.ext hg
  have hinv := h.group _ g.property.1
  have hg' := h.det g.property.1
  have hpt (c : kˣ) : g.val * pt v.val c * g.val⁻¹ = pt (actLinear σ v).val c := by
    rw [← he]
    exact congrArg Subtype.val (act_coPt (weyl h g) v c)
  intro u hu
  apply zSpace_comm.mpr
  intro y hy
  have ha : block (actLinear σ v).val y := by
    intro i j hne
    exact hy.2 i j (fun e => hne (hs i j e))
  have hb : block v.val (g.val⁻¹ * y * g.val) := by
    apply block_pt.mpr
    intro c
    apply commute_back h g.property.1
    rw [hpt]
    exact block_pt.mp ha c
  have hl : lie G (g.val⁻¹ * y * g.val) := by
    have hu' := lie_conj h hy.1 hinv.2.1
    rwa [Matrix.nonsing_inv_nonsing_inv _ hg'] at hu'
  have hcomm : Commute (diagonal u.val) (g.val⁻¹ * y * (g.val⁻¹)⁻¹) := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hg']
    exact zSpace_comm.mp hu _ ⟨hl,hb⟩
  have hconj := commute_back h hinv.2.1 hcomm
  rw [Matrix.nonsing_inv_nonsing_inv _ hg', coSpace_normal h g u.property, he] at hconj
  exact hconj

theorem tor_perfect_of_centers [Infinite k] (h : GroupData G) (hn : RootNonzero G)
    {b : Coeff k n} (hb : ∀ w, co G w → Perfect b (centerLie G w)) :
    Perfect b (torLie G) := by
  obtain ⟨v,_,he⟩ := choose_separator (⊤ : Submodule ℤ (coSubmodule h))
  have hd (y : M k n) (hy : leviLie G v.val y) : WY.diag y := by
    intro i j hij
    by_contra hne
    obtain ⟨u,hu,hij'⟩ := hn y hy.1 i j hij hne
    have eq : u i = u j := he i j
      (Classical.byContradiction fun hneq => hne (hy.2 i j hneq)) ⟨u,hu⟩ trivial
    exact hij' (congrArg (fun t : ℤ => (t : k)) eq)
  intro x hx hy
  have hc : centerLie G v.val x :=
    ⟨⟨hx.1,diag_block hx.2 _⟩,fun y h => diagonal_commute hx.2 (hd y h)⟩
  exact hb _ v.property x hc (fun y hcy => hy y (center_tor h hn hcy))

end WY.Cycle
end

noncomputable section
namespace WY.Cycle

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X]
variable {Y : Submodule k X} {N : Module.End k X} {d : ℕ} {x : X}

theorem stable_pow (hY : ∀ a ∈ Y, N a ∈ Y) (hx : x ∈ Y) (r : ℕ) :
    (N^r) x ∈ Y := by
  induction r with
  | zero => exact hx
  | succ r ih => rw [pow_succ', mul_apply_eq_comp]; exact hY _ ih

theorem chain_independent (hY : ∀ a ∈ Y, N a ∈ Y)
    (hN : ∀ a, (N^(d+1)) a ∈ Y) (hx : (N^d) x ∉ Y) :
    LinearIndependent k (fun i : Fin (d+1) => Y.mkQ ((N^i.val) x)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter fun j : Fin (d+1) => c j ≠ 0
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let r := s.min' hs
  have hr : c r ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hq : Y.mkQ (∑ j : Fin (d+1), c j • (N^j.val) x) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using hc
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  have hm := stable_pow hY hq (d-r.val)
  rw [map_sum] at hm
  have ht : ∀ j : Fin (d+1), j ≠ r → (N ^ (d-r.val)) (c j • (N^j.val) x) ∈ Y := by
    intro j hj
    by_cases he : c j = 0
    · rw [he, zero_smul, map_zero]; exact Y.zero_mem
    have hle : r ≤ j := Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hlt : r.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne hle (Ne.symm hj))
    rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
      show d-r.val+j.val=(d+1)+(j.val-r.val-1) by omega, pow_add, mul_apply_eq_comp]
    exact Y.smul_mem _ (hN _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hm
  have hlast : (∑ j ∈ Finset.univ.erase r, (N ^ (d-r.val)) (c j • (N^j.val) x)) ∈ Y :=
    Y.sum_mem fun j hj => ht j (Finset.mem_erase.mp hj).1
  have hfirst := (Y.add_mem_iff_left hlast).mp hm
  rw [map_smul, ← mul_apply_eq_comp, ← pow_add, show d-r.val+r.val=d by omega] at hfirst
  exact hx ((Y.smul_mem_iff hr).mp hfirst)

theorem chain_span [FiniteDimensional k X] (hY : ∀ a ∈ Y, N a ∈ Y)
    (hN : ∀ a, (N^(d+1)) a ∈ Y) (hx : (N^d) x ∉ Y)
    (hd : Module.finrank k (X ⧸ Y) ≤ d+1) (Z : Submodule k X) (hYZ : Y ≤ Z)
    (hZ : ∀ i : Fin (d+1), (N^i.val) x ∈ Z) : Z = ⊤ := by
  have hi := chain_independent hY hN hx
  have he := hi.span_eq_top_of_card_eq_finrank'
    (le_antisymm hi.fintype_card_le_finrank (by simpa using hd))
  have htop : ⊤ ≤ Z.map Y.mkQ := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hZ i,rfl⟩
  apply top_unique
  intro v _
  obtain ⟨u,hu,e⟩ := htop (show Y.mkQ v ∈ ⊤ from trivial)
  have hsub : u-v ∈ Y := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, e, sub_self]
  simpa only [sub_sub_cancel] using Z.sub_mem hu (hYZ hsub)

end WY.Cycle
end

noncomputable section
namespace WY.Cycle
open LinearMap (BilinForm)

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X]
variable {B : BilinForm k X} {σ : Module.End k X}

theorem shift_form (hB : ∀ x y, B (σ x) (σ y) = B x y)
    (x y : X) : B ((σ-1) x) (σ y) = -B x ((σ-1) y) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self,
    map_sub, LinearMap.sub_apply, map_sub, hB, neg_sub]

theorem shift_pow_form (hB : ∀ x y, B (σ x) (σ y) = B x y)
    (x y : X) (d : ℕ) : B (((σ-1)^d) x) ((σ^d) y) =
      (-1:k)^d * B x (((σ-1)^d) y) := by
  induction d generalizing y with
  | zero => simp
  | succ d ih =>
    have he : (σ-1) ((σ^d) y) = (σ^d) ((σ-1) y) := by
      rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.sub_apply, one_apply_eq_self,
        map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ]
    rw [pow_succ' (σ-1), mul_apply_eq_comp, pow_succ' σ, mul_apply_eq_comp,
      shift_form hB, he, ih, ← pow_succ' (σ-1), pow_succ (σ-1), mul_apply_eq_comp,
      pow_succ (-1:k), mul_neg_one, neg_mul]

theorem fixed_orthogonal (hB : ∀ x y, B (σ x) (σ y) = B x y)
    {u : X} (hu : σ u = u) (x : X) : B u ((σ-1) x) = 0 := by
  have he := hB u x
  rw [hu] at he
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, he, sub_self]

theorem skew_last (hB : ∀ x y, B (σ x) (σ y) = B x y)
    (hs : ∀ x y, B x y = B y x) (h2 : (2:k) ≠ 0)
    {d : ℕ} (hd : Odd d) {x : X} (hx : ((σ-1)^(d+1)) x = 0) :
    ∀ i : ℕ, B (((σ-1)^d) x) (((σ-1)^i) x) = 0 := by
  rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    sub_eq_zero] at hx
  let u := ((σ-1)^d) x
  have hu : σ u = u := hx
  have hi (m : ℕ) : B u ((σ^m) x) = B u x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have he := hB u ((σ^m) x)
      rw [hu] at he
      rw [pow_succ', mul_apply_eq_comp, he, ih]
  intro i
  cases i with
  | zero =>
    have he : B u ((σ^d) x) = (-1:k)^d * B x u := shift_pow_form hB x x d
    rw [hi d, hd.neg_one_pow, neg_one_mul, hs x u] at he
    have hh : (2:k) * B u x = 0 := (two_mul _).trans (eq_neg_iff_add_eq_zero.mp he)
    exact (mul_eq_zero.mp hh).resolve_left h2
  | succ i =>
    rw [pow_succ' (σ-1) i, mul_apply_eq_comp]
    exact fixed_orthogonal hB hu _

end WY.Cycle
end

noncomputable section
namespace WY.Cycle
open LinearMap (BilinForm)

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X]
variable {B : BilinForm k X} {σ : Module.End k X} {Z : Submodule k X}

theorem orth_stable (hB : ∀ x y, B (σ x) (σ y) = B x y)
    {p : ℕ} (hp : 0 < p) (hσ : σ^p = 1) (hZ : ∀ x ∈ Z, σ x ∈ Z) :
    ∀ y ∈ B.orthogonal Z, (σ-1) y ∈ B.orthogonal Z := by
  intro y hy
  rw [LinearMap.sub_apply, one_apply_eq_self]
  refine (B.orthogonal Z).sub_mem ?_ hy
  intro x hx
  have h := hB ((σ^(p-1)) x) y
  rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hp, hσ, one_apply_eq_self] at h
  exact h.trans (hy _ (stable_pow hZ hx _))

variable [FiniteDimensional k X]

theorem obstruction {p d : ℕ} (hp : 0 < p) (h2 : (2:k) ≠ 0) (hd : Odd d)
    (hσ : σ^p = 1) (Y : Submodule k X)
    (hY : ∀ x ∈ Y, (σ-1) x ∈ Y) (hYZ : Y ≤ Z)
    (hZ : ∀ x ∈ Z, σ x ∈ Z) (hne : Z ≠ ⊤)
    (hdim : Module.finrank k (X ⧸ Y) ≤ d+1)
    (htop : ∀ a, ((σ-1)^(d+1)) a ∈ Y) (hhigh : ∃ a, ((σ-1)^d) a ∉ Y)
    (hs : ∀ x y, B x y = B y x)
    (hB : ∀ x y, B (σ x) (σ y) = B x y)
    (hperf : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hperfZ : ∀ x ∈ Z, (∀ y ∈ Z, B x y = 0) → x = 0) :
    False := by
  let D := σ - 1
  have hDZ (x : X) (hx : x ∈ Z) : D x ∈ Z := Z.sub_mem (hZ x hx) hx
  have hlast (z : X) (hz : z ∈ Z) : (D^d) z ∈ Y := by
    by_contra he
    exact hne (chain_span hY htop he hdim Z hYZ (fun _ => stable_pow hDZ hz _))
  have hr : B.IsRefl := fun x y he => (hs y x).trans he
  have hdj : Disjoint Z (B.orthogonal Z) := by
    rw [Submodule.disjoint_def]
    exact fun x hx he => hperfZ x hx fun y hy => (hs x y).trans (he y hy)
  have hsup := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr).mpr hdj
  obtain ⟨x,hx⟩ := hhigh
  obtain ⟨z,hz,u,hu,hzu⟩ := Submodule.mem_sup.mp
    (show x ∈ Z ⊔ B.orthogonal Z by rw [hsup.sup_eq_top]; exact trivial)
  have hh : (D^d) u ∉ Y := by
    intro he
    apply hx
    rw [← hzu, map_add]
    exact Y.add_mem (hlast z hz) he
  have hstable := orth_stable hB hp hσ hZ
  have hz0 : (D^(d+1)) u = 0 :=
    Submodule.disjoint_def.mp hdj _ (hYZ (htop u)) (stable_pow hstable hu _)
  have horth := stable_pow hstable hu d
  have hker : Y ≤ LinearMap.ker (B ((D^d) u)) :=
    fun y hy => (hs _ y).trans (horth _ (hYZ hy))
  have hall := chain_span hY htop hh hdim _ hker (fun i =>
    skew_last hB hs h2 hd hz0 i.val)
  have he : (D^d) u = 0 := hperf _ (fun y =>
    LinearMap.mem_ker.mp (show y ∈ LinearMap.ker (B ((D^d) u)) by rw [hall]; exact trivial))
  exact hh (he ▸ Y.zero_mem)

end WY.Cycle
end

noncomputable section
namespace WY.Cycle
open WG Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}
variable {b : Coeff k n}

theorem pair_smul_left (b : Coeff k n) (x y : M k n) (c : k) :
    pair b (c • x) y = c * pair b x y := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def torB (G : Set (M k n)) (b : Coeff k n) : LinearMap.BilinForm k (Space G) where
  toFun x := (pairDiag b (diagonal x.val)).comp (coSpace G).subtype
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change pair b (diagonal (fun i => x.val i + y.val i)) (diagonal z.val) =
      pair b (diagonal x.val) (diagonal z.val) + pair b (diagonal y.val) (diagonal z.val)
    rw [← Matrix.diagonal_add, pair_add_left]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change pair b (diagonal (c • x.val)) (diagonal z.val) =
      c * pair b (diagonal x.val) (diagonal z.val)
    rw [Matrix.diagonal_smul, pair_smul_left]

theorem torB_apply (G : Set (M k n)) (b : Coeff k n) (x y : Space G) :
    torB G b x y = pair b (diagonal x.val) (diagonal y.val) := rfl

theorem space_zero (x : Space G) (he : diagonal x.val = 0) : x = 0 := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun z : M k n => z i i) he
  rw [diagonal_apply_eq] at hi
  exact hi

variable [IsAlgClosed k]

theorem space_tor (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (x : Space G) : torLie G (diagonal x.val) :=
  ⟨(co_iff_lie h hi hc ht hm _).mp x.property,diagonal_diag _⟩

theorem torB_symm (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hb : InvPair G b) (x y : Space G) :
    torB G b x y = torB G b y x :=
  (hb _ _ (space_tor h hi hc ht hm x).1 (space_tor h hi hc ht hm y).1).1

theorem torB_inv (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hb : InvPair G b)
    (σ : ↥(WY.WG h)) (x y : Space G) :
    torB G b (wtAct σ x) (wtAct σ y) = torB G b x y := by
  obtain ⟨g,hg⟩ := σ.property
  have he : weyl h g = σ := Subtype.ext hg
  have hxy := (hb _ _ (space_tor h hi hc ht hm x).1
    (space_tor h hi hc ht hm y).1).2 _ g.property.1
  rw [coSpace_normal h g x.property, coSpace_normal h g y.property, he] at hxy
  exact hxy

theorem torB_perfect (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hb : Perfect b (torLie G)) :
    ∀ x : Space G, (∀ y, torB G b x y = 0) → x = 0 := by
  intro x hx
  apply space_zero
  apply hb _ (space_tor h hi hc ht hm x)
  intro y hy
  rw [tor_diag_eq hy]
  exact hx ⟨vec y,tor_mem h hi hc ht hm hy⟩

theorem torB_center (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hn : RootNonzero G)
    {w : Fin n → ℤ} (hb : Perfect b (centerLie G w)) :
    ∀ x ∈ zSpace G w, (∀ y ∈ zSpace G w, torB G b x y = 0) → x = 0 := by
  intro x hx hy
  have hv := space_tor h hi hc ht hm x
  apply space_zero
  apply hb _ ⟨⟨hv.1,diag_block hv.2 _⟩,zSpace_comm.mp hx⟩
  intro y hcy
  have hty := center_tor h hn hcy
  let v : Space G := ⟨vec y,tor_mem h hi hc ht hm hty⟩
  have he : y = diagonal v.val := tor_diag_eq hty
  have hmem : v ∈ zSpace G w := zSpace_comm.mpr fun z hz => by
    rw [← he]
    exact hcy.2 _ hz
  rw [he]
  exact hy v hmem

end WY.Cycle
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {b : Coeff k n}
variable {x y : M k n} {A : Weight n}

theorem OnWeight.pair_conj (hb : InvPair G b) (hx : lie G x) (hw : OnWeight G A x)
    (hy : lie G y) {w : Fin n → ℤ} (hv : co G w) (c : kˣ) :
    pair b x (pt w c * y * (pt w c)⁻¹) = ((c ^ (-A w) : kˣ) : k) * pair b x y := by
  have he := (hb x y hx hy).2 _ (hv c)
  rw [hw.conj hv c, Cycle.pair_smul_left] at he
  rw [← he, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_mul]

theorem weight_opposite [Infinite k] (h : GroupData G) (hb : InvPair G b)
    (hx : lie G x) (hw : OnWeight G A x) (hy : lie G y) (hne : pair b x y ≠ 0) :
    ∃ z, lie G z ∧ OnWeight G (-A) z ∧ pair b x z ≠ 0 := by
  have aux (s : Finset (Fin n × Fin n)) :
      ∃ z, lie G z ∧ pair b x z ≠ 0 ∧ ∀ a ∈ s, z a.1 a.2 ≠ 0 →
        ∀ w, co G w → w a.1 - w a.2 = -A w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨y,hy,hne,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨z,hz,hpair,hs⟩ := ih
      by_cases he : ∀ w, co G w → w a.1 - w a.2 = -A w
      · refine ⟨z,hz,hpair,fun r hr hn => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hmem
        · exact he
        · exact hs _ hmem hn
      push Not at he
      obtain ⟨w,hv,hne'⟩ := he
      have ht : ∃ t : kˣ, ((t ^ (-A w) : kˣ) : k) ≠ ((t ^ (w a.1-w a.2) : kˣ) : k) := by
        by_contra! he'
        exact hne' (zpow_eq_ext (k:=k) he').symm
      obtain ⟨t,ht⟩ := ht
      let c := ((t ^ (w a.1-w a.2) : kˣ) : k)
      let u := pt w t * z * (pt w t)⁻¹ + (-c) • z
      have hentry (i j) : u i j = (((t ^ (w i-w j) : kˣ) : k) - c) * z i j := by
        unfold u
        rw [Matrix.add_apply,Cycle.tor_conj_entry, Matrix.smul_apply,smul_eq_mul,
          neg_mul,sub_mul,← sub_eq_add_neg]
      refine ⟨u,lie_linear _ _ (lie_conj h hz (hv t)) hz _,?_,fun r hr hn => ?_⟩
      · unfold u
        rw [pair_add_right,pair_smul_right,hw.pair_conj hb hx hz hv t,
          ← add_mul,← sub_eq_add_neg]
        exact mul_ne_zero (sub_ne_zero.mpr ht) hpair
      · rw [hentry] at hn
        rcases Finset.mem_insert.mp hr with rfl | hmem
        · exact (hn ((congrArg (fun v : k => v * z r.1 r.2) (sub_self c)).trans (zero_mul _))).elim
        · exact hs _ hmem (mul_ne_zero_iff.mp hn).2
  obtain ⟨z,hz,hp,hs⟩ := aux Finset.univ
  exact ⟨z,hz,fun i j => hs (i,j) (Finset.mem_univ _),hp⟩

end WY
end

noncomputable section
namespace WY
open WG WY.Cycle

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Set (M k n)}

theorem odd_not_dvd {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hodd : p ≠ 2) (hn : RootNonzero G) (hreg : RegularCentral G)
    {b : Coeff k n} (hb : InvPair G b) (hz : ∀ w, co G w → Perfect b (centerLie G w)) :
    ¬ p ∣ Nat.card ↥(W G) := by
  intro hd
  have hp := (Fact.out : p.Prime)
  have hp1 := hp.one_lt
  have h2 : (2:k) ≠ 0 := by
    intro he
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using he)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  have hd' : Odd (p-2) := by
    obtain ⟨m,hm⟩ := hp.odd_of_ne_two hodd
    exact ⟨m-1,by omega⟩
  obtain ⟨σ,hne,hσ⟩ := order_prime h hd
  obtain ⟨hiσ,hkσ⟩ := pow_period σ hσ
  obtain ⟨i,j,y,hij,hy,hny,ha⟩ := detect_root hreg σ hne
  let α := diff h i j
  let D := profile p (actLinear σ) α
  obtain ⟨v,hv,hv'⟩ := hn y hy i j hij hny
  have hα : ∃ w, ¬ (p : ℤ) ∣ α w := by
    refine ⟨⟨v,hv⟩,?_⟩
    change ¬ (p : ℤ) ∣ v i - v j
    rwa [← CharP.intCast_eq_zero_iff k p, Int.cast_sub, sub_eq_zero]
  obtain ⟨w,hw,hsep⟩ := choose_separator (LinearMap.ker D)
  have he : w.val i = w.val j := sub_eq_zero.mp (profile_zero hp (σ:=actLinear σ) (α:=α) hw)
  have hprop := zSpace_proper h hn w.property hy hij he hny
  have hws : actLinear σ w ∈ LinearMap.ker D := profile_stable hp hiσ ha hw
  have hstab := zSpace_stable h σ w (fun i j e => hsep i j e _ hws)
  have hY : reducedKer D ≤ zSpace G w.val := zSpace_le D hsep
  have heq : p-2+1 = p-1 := by omega
  have hdim : Module.finrank k (Space G ⧸ reducedKer D) ≤ p-2+1 := by
    rw [heq]
    exact reduced_dim D
  have htop : ∀ a, ((wtAct σ-1)^(p-2+1)) a ∈ reducedKer D := by
    rw [heq]
    exact profile_reduced_top σ α hp hiσ ha
  exact obstruction hp.pos h2 hd' hkσ (reducedKer D)
    (profile_reduced_stable σ α hp hiσ ha) hY hstab hprop hdim htop
    (profile_reduced_high σ α hp hiσ ha hα)
    (torB_symm h hi hc ht hm hb) (torB_inv h hi hc ht hm hb σ)
    (torB_perfect h hi hc ht hm (tor_perfect_of_centers h hn hz))
    (torB_center h hi hc ht hm hn (hz _ w.property))

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {b : Coeff k n}

theorem opposite_bracket_ne [Infinite k] (h : GroupData G) (hb : InvPair G b)
    {x y : M k n} (hx : lie G x) {A : Weight n} (hwt : OnWeight G A x)
    (hy : lie G y) (hxy : pair b x y ≠ 0) (u : Co G) (hu : (A u.val : k) ≠ 0) :
    x*y-y*x ≠ 0 := by
  intro he
  have hv := co_lie h u
  have e := pair_bracket h hb hx hy hv
  rw [hwt.diag_action u.property (coVec u) (fun _ => rfl), pair_smul_right, (hb _ _ hy hx).1,
    he] at e
  have hz : pair b 0 (Matrix.diagonal (coVec u)) = 0 := by simp [pair]
  exact mul_ne_zero hu hxy (e.symm.trans hz)

variable [IsAlgClosed k]

theorem diag_lie_of_two [CharP k 2] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hn : RootNonzero G) (hb : InvPair G b) (hp : Perfect b (lie G))
    (hz : ∀ w, co G w → Perfect b (centerLie G w)) :
    ∀ v, lie G v → diag v := by
  intro a ha i j hij
  by_contra hne
  obtain ⟨v,hv,hne'⟩ := hn a ha i j hij hne
  let u : Co G := ⟨v,hv⟩
  have hu : (WG.wt i j u.val : k) ≠ 0 := by
    change ((v i - v j : ℤ) : k) ≠ 0
    rw [Int.cast_sub]
    exact sub_ne_zero.mpr hne'
  obtain ⟨x,hx,hw,hnx⟩ := onWeight_pick h ha hne
  have hpx : ∃ y, lie G y ∧ pair b x y ≠ 0 := by
    by_contra! hnone
    exact hnx (by rw [hp _ hx hnone];rfl)
  obtain ⟨y,hy,hny⟩ := hpx
  obtain ⟨z,hz',hwz,hxz⟩ := weight_opposite h hb hx hw hy hny
  have hsq := hw.square_zero h hn hx (wt_nonzero h hi hc ht hm ha hij hne)
  have hli := bracket_lie h hx hz'
  have hd : diag (x*z-z*x) := central_lie_diag h hi hc ht hm hli
    (fun _ h => hw.opposite_block hwz _ h)
  have he := (diag_comm hd).mp (square_bracket_comm hsq z) i j hnx
  have ht' : torLie G (x*z-z*x) := ⟨hli,hd⟩
  obtain ⟨w,hw',hl,hz''⟩ := kernel_center h hw hx ht' (tor_mem h hi hc ht hm ht') u hne' he
  apply opposite_bracket_ne h hb hx hw hz' hxz u hu
  apply hz w hw' _ hz''
  intro t ht''
  rw [pair_bracket h hb hx hz' ht''.1.1,(ht''.2 _ hl).eq,sub_self,pair_zero_right]

theorem not_dvd_of_form {p : ℕ} [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hbr : SingularBracket G) (hreg : RegularCentral G)
    (hb : InvPair G b) (hp : Perfect b (lie G))
    (hz : ∀ w, co G w → Perfect b (centerLie G w)) :
    ¬ p ∣ Nat.card ↥(W G) := by
  have hn := root_nonzero_of_bracket h hi hc ht hm hb hz hbr
  by_cases h2 : p = 2
  · subst p
    intro hd
    obtain ⟨σ,hne,_⟩ := Cycle.order_prime h hd
    obtain ⟨i,j,y,hij,hy,hny,_⟩ := Cycle.detect_root hreg σ hne
    exact hny (diag_lie_of_two h hi hc ht hm hn hb hp hz _ hy i j hij)
  · exact odd_not_dvd h hi hc ht hm h2 hn hreg hb hz

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem lieCentral_of_diag (h : GroupData G) (hi : irred G)
    (hd : ∀ x, lie G x → diag x) {x : M k n} (hx : lie G x)
    {g : M k n} (hg : g ∈ G) : g*x*g⁻¹ = x := by
  have hor (y : M k n) (hy : y ∈ G) (i j : Fin n) (hne : y i j ≠ 0) :
      x j j = (y*x*y⁻¹) i i := by
    have he : y*x = (y*x*y⁻¹)*y :=
      (Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hy)).symm
    let t := y*x*y⁻¹
    have hd' : diag t := hd _ (lie_conj h hx hy)
    change y*x = t*y at he
    have eq := congrArg (fun a : M k n => a i j) he
    rw [diag_eq (hd _ hx),diag_eq hd',Matrix.mul_diagonal,Matrix.diagonal_mul,
      mul_comm (y i j)] at eq
    exact mul_right_cancel₀ hne eq
  have he : Commute g x := by
    apply (diag_comm (hd _ hx)).mpr
    intro i j hne
    by_contra hneq
    let f : P k n := MvPolynomial.X (i,i)
    let q : P k n := MvPolynomial.X (i,j)
    have hzero : zero G (f*q) := by
      intro y hy
      unfold f q
      rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]
      by_cases hi : y i i = 0
      · exact mul_eq_zero_of_left hi _
      by_cases hj : y i j = 0
      · exact mul_eq_zero_of_right _ hj
      exact (hneq ((hor y hy i i hi).trans (hor y hy i j hj).symm)).elim
    rcases hi f q hzero with hfi | hq
    · have e := hfi _ h.one
      unfold f at e
      rw [MvPolynomial.eval_X] at e
      exact one_ne_zero ((Matrix.one_apply_eq i).symm.trans e)
    · have e := hq _ hg
      unfold q at e
      rw [MvPolynomial.eval_X] at e
      exact hne e
  rw [he.eq,Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hg)]

variable [IsAlgClosed k]

theorem lie_diag_two [CharP k 2] (h : GroupData G) (hi : irred G)
    (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hp : ¬ 2 ∣ Nat.card ↥(W G)) (hr : RootReflection G) :
    ∀ x, lie G x → diag x := by
  intro x hx i j hij
  by_contra hne
  obtain ⟨z,hz,he⟩ := hr x hx i j hij hne
  obtain ⟨v,hv,hsep⟩ := WG.wt_nonzero h hi hc ht hm hx hij hne
  let a : Norm G := ⟨z,hz⟩
  have ho := reflection_order h ht hm a (i:=i) (j:=j)
    ⟨v,hv,fun e => hsep (sub_eq_zero.mpr e)⟩ he
  apply hp
  rw [← wg_card h, ← ho]
  exact orderOf_dvd_natCard _

theorem lie_form_of_reflection {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) (hrr : RootReflection G) (hr : Restrict G) :
    ∃ b : Coeff k n, InvPair G b ∧ Perfect b (torLie G) := by
  by_cases h2 : p = 2
  · subst p
    have hd := lie_diag_two h hi hc ht hm hp hrr
    obtain ⟨A,hs,hA,_⟩ := tor_form h hp
    refine ⟨diagCoeff A,fun x y hx hy => ⟨?_,fun g hg => ?_⟩,?_⟩
    · rw [diagCoeff_apply, diagCoeff_apply, d_symm A hs]
    · rw [lieCentral_of_diag h hi hd hx hg,lieCentral_of_diag h hi hd hy hg]
    · exact tor_perfect h hi hc ht hm A hA _ 1 one_ne_zero
        (fun x y _ _ => by rw [one_mul,diagCoeff_apply])
  · exact lie_form h hi hc ht hm hp (fun e => (h2 e).elim) hr

end WY
end

end LiuWeyl

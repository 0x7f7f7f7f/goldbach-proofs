import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.DualNumber
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Flags
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.ClassFunctions

/- 不变型的无穷小信息与中心化子切向量的提升。 -/

namespace LiuWeyl

noncomputable section
namespace WN.Diff
open WY WG MvPolynomial

variable {k R S : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] {n : ℕ}

def D (f : P k n) (x y : M R n) : R :=
  ∑ i, ev x (pderiv i f) * coords y i

def DD (f : P k n) (x y z : M R n) : R :=
  ∑ i, D (pderiv i f) x y * coords z i

def mixed (f : P k n) (x y z w : M R n) : R :=
  DD f x y z + D f x w

def H (f : P k n) (y z : M R n) : R :=
  mixed f 1 y z (y*z)

def pair (f : P k n) (y z : M R n) : R :=
  H f y z + H f z y

theorem D_const (c : k) (x y : M R n) : D (C c) x y = 0 := by
  simp [D]

theorem D_X (i : IX n) (x y : M R n) : D (k:=k) (X i) x y = coords y i := by
  rw [D, Finset.sum_eq_single i]
  · rw [pderiv_X_self,map_one,one_mul]
  · intro j _ he
    rw [pderiv_X_of_ne he.symm,map_zero,zero_mul]
  · simp

theorem D_plus (f g : P k n) (x y : M R n) : D (f+g) x y = D f x y + D g x y := by
  simp only [D,map_add,add_mul,Finset.sum_add_distrib]

theorem D_mul (f g : P k n) (x y : M R n) :
    D (f*g) x y = D f x y * ev x g + ev x f * D g x y := by
  simp only [D,pderiv_mul,map_add,map_mul,add_mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem D_add (f : P k n) (x y z : M R n) : D f x (y+z) = D f x y + D f x z := by
  simp only [D,coords,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem D_smul (f : P k n) (x y : M R n) (s : R) :
    D f x (s • y) = s * D f x y := by
  simp only [D,coords,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem DD_symm (f : P k n) (x y z : M R n) : DD f x y z = DD f x z y := by
  simp only [DD,D,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm]
  ring

theorem pair_symm (f : P k n) (y z : M R n) : pair f y z = pair f z y := by
  rw [pair,pair,add_comm]

theorem pair_add (f : P k n) (y z w : M R n) :
    pair f (y+z) w = pair f y w + pair f z w := by
  simp only [pair,H,mixed,DD,D_add,coords,
    Matrix.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem pair_smul (f : P k n) (y z : M R n) (s : R) :
    pair f (s • y) z = s * pair f y z := by
  simp only [pair,H,mixed,DD,Matrix.mul_smul,Matrix.smul_mul,D_smul,coords,
    Matrix.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 2 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem D_map (f : P k n) (x y : M R n) (e : R →ₐ[k] S) :
    e (D f x y) = D f (x.map e) (y.map e) := by
  simp only [D,map_sum,map_mul,ev_map,coords,Matrix.map_apply]

theorem mixed_map (f : P k n) (x y z w : M R n) (e : R →ₐ[k] S) :
    e (mixed f x y z w) = mixed f (x.map e) (y.map e) (z.map e) (w.map e) := by
  simp only [mixed,DD,map_add,map_sum,map_mul,D_map,coords,Matrix.map_apply]

theorem ev_step (f : P k n) (x y : M R n) {a : R} (ha : a*a = 0) :
    ev (x + a • y) f = ev x f + a * D f x y := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [D_const,ev]
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg,D_plus]
    ring
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,D_mul,D_X]
    have hX (v : M R n) : ev (k:=k) v (X i) = coords v i := aeval_X _ _
    have he : a * D f x y * (a * coords y i) = 0 := by
      rw [mul_mul_mul_comm,ha,zero_mul]
    rw [hX,hX,show coords (x+a • y) i = coords x i + a*coords y i from rfl,add_mul,
      mul_add (a*_),he]
    ring

theorem D_step (f : P k n) (x y z w : M R n) {a : R} (ha : a*a = 0) :
    D f (x+a • y) (z+a • w) = D f x z + a * mixed f x y z w := by
  change (∑ i, ev (x+a • y) (pderiv i f) * coords (z+a • w) i) =
    (∑ i, ev x (pderiv i f) * coords z i) + a * ((∑ i, D (pderiv i f) x y * coords z i) +
      ∑ i, ev x (pderiv i f) * coords w i)
  rw [← Finset.sum_add_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : a * D (pderiv i f) x y * (a * coords w i) = 0 := by
    rw [mul_mul_mul_comm,ha,zero_mul]
  rw [ev_step _ _ _ ha,show coords (z+a • w) i = coords z i + a*coords w i from rfl,add_mul,
      mul_add (a*_),he]
  ring

end WN.Diff
end

noncomputable section
namespace WN.Diff
open WY WG DualNumber TrivSqZeroExt

variable {k R S : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] {n : ℕ} {G : Set (M k n)}

def bump (x y : M R n) : M (DualNumber R) n :=
  x.map (algebraMap R (DualNumber R)) + (DualNumber.eps : DualNumber R) •
    y.map (algebraMap R (DualNumber R))

theorem bump_mul (x y z w : M R n) :
    bump x y * bump z w = bump (x*z) (x*w + y*z) := by
  apply Matrix.ext
  intro i j
  rw [bump,bump,bump,Matrix.mul_apply,Matrix.add_apply,Matrix.map_apply,Matrix.mul_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib,map_sum,map_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,map_add]
  generalize algebraMap R (DualNumber R) (x i l) = a
  generalize algebraMap R (DualNumber R) (y i l) = b
  generalize algebraMap R (DualNumber R) (z l j) = c
  generalize algebraMap R (DualNumber R) (w l j) = d
  have he : DualNumber.eps * b * (DualNumber.eps * d) = 0 := by
    rw [mul_mul_mul_comm,DualNumber.eps_mul_eps,zero_mul]
  rw [add_mul,mul_add (DualNumber.eps * b),he]
  ring

theorem bump_sub (x y z w : M R n) :
    bump x y - bump z w = bump (x-z) (y-w) := by
  apply Matrix.ext
  intro i j
  simp only [bump,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    Matrix.sub_apply,map_sub]
  ring

theorem bump_const (x : M R n) : bump x 0 = x.map (algebraMap R _) := by
  rw [bump,Matrix.map_zero _ (map_zero _),smul_zero,add_zero]

theorem bump_one : bump (1 : M R n) 0 = 1 := by
  rw [bump_const,Matrix.map_one _ (map_zero _) (map_one _)]

theorem bump_inv (x : M R n) : (bump 1 x)⁻¹ = bump 1 (-x) := by
  apply Matrix.inv_eq_right_inv
  rw [bump_mul,one_mul,one_mul,mul_one,neg_add_cancel,bump_one]

theorem bump_unit (x : M R n) : IsUnit (bump 1 x).det := by
  have he : (bump 1 x).det * (bump 1 (-x)).det = 1 := by
    rw [← Matrix.det_mul,bump_mul,one_mul,one_mul,mul_one,neg_add_cancel,bump_one,Matrix.det_one]
  exact ⟨⟨_,_,he,(mul_comm _ _).trans he⟩,rfl⟩

theorem ev_bump (f : P k n) (x y : M R n) :
    ev (bump x y) f = algebraMap R _ (ev x f) + DualNumber.eps * algebraMap R _ (D f x y) := by
  let e : R →ₐ[k] DualNumber R := IsScalarTower.toAlgHom k R _
  rw [bump,ev_step _ _ _ DualNumber.eps_mul_eps]
  exact congrArg₂ (· + ·) (ev_map x e f).symm
    (congrArg (DualNumber.eps * ·) (D_map f x y e).symm)

theorem snd_eps (a b : R) :
    (algebraMap R (DualNumber R) a + DualNumber.eps * algebraMap R _ b).snd = b := by
  rw [snd_add, DualNumber.snd_mul]
  change 0 + (0 * 0 + 1 * b) = b
  ring

theorem ev_bump_snd (f : P k n) (x y : M R n) :
    (ev (bump x y) f).snd = D f x y := by
  rw [ev_bump,snd_eps]

theorem D_bump_snd (f : P k n) (x y z w : M R n) :
    (D f (bump x y) (bump z w)).snd = mixed f x y z w := by
  let e : R →ₐ[k] DualNumber R := IsScalarTower.toAlgHom k R _
  rw [bump,bump,D_step _ _ _ _ _ DualNumber.eps_mul_eps]
  change (D f (x.map e) (z.map e) +
    DualNumber.eps * mixed f (x.map e) (y.map e) (z.map e) (w.map e)).snd = _
  rw [← D_map,← mixed_map]
  exact snd_eps _ _

def TV (G : Set (M k n)) (x : M R n) : Prop :=
  ∀ f : P k n, WG.zero G f → D f 1 x = 0

theorem TV.map {x : M R n} (hx : TV G x) (e : R →ₐ[k] S) : TV G (x.map e) := by
  intro f hf
  have h := D_map f 1 x e
  rw [hx f hf,map_zero,Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h.symm

theorem TV.point (h : GroupData G) {x : M R n} (hx : TV G x) : WG.point G (bump 1 x) := by
  intro f hf
  have hq : ev (1 : M R n) f = 0 := by
    let e : k →ₐ[k] R := Algebra.ofId k R
    have he := ev_map (1 : M k n) e f
    rw [rational_point h.one _ hf,map_zero,Matrix.map_one _ (map_zero _) (map_one _)] at he
    exact he.symm
  rw [ev_bump,hq,hx f hf,map_zero,mul_zero,add_zero]

theorem point_const {x : M R n} (hx : WG.point G x) : WG.point G (bump x 0) := by
  rw [bump_const]
  exact point_map hx (IsScalarTower.toAlgHom k R _)

end WN.Diff
end
noncomputable section
namespace WN.Diff
open WY WG MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {n : ℕ} {G : Set (M k n)}

theorem D_first (f : P k n) (x y : M E n) :
    D f x y = first (coords x) (coords y) (MvPolynomial.map (algebraMap k E) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [D_const,map_C]; simp [first]
  | add f g hf hg =>
    rw [D_plus,map_add,hf,hg,first,first,first,eval₂_add,Polynomial.coeff_add]
  | mul_X f i hf =>
    rw [D_mul,map_mul,map_X,first_mul_X,hf,D_X,ev,aeval_X,MvPolynomial.eval_map]
    rfl

theorem tv_iff {x : M E n} : TV G x ↔ TangentAt G (algebraMap k E) 1 x := by
  have h (f : P k n) : D f 1 x =
      (eval₂ (Polynomial.C.comp (algebraMap k E)) (coords (line 1 x)) f).coeff 1 := by
    rw [D_first,first,eval₂_map]
    rfl
  simp only [TV,TangentAt,h]

theorem tv_lie {x : M k n} : TV G x ↔ WG.lie G x := by
  have h (f : P k n) : D f 1 x = first (coords (1 : M k n)) (coords x) f := by
    rw [D_first,Algebra.algebraMap_self,map_id]
  simp only [TV,h]
  rfl

theorem ev_base (f : P k n) :
    ev (1 : M E n) f = algebraMap k E (ev (1 : M k n) f) := by
  let e := Algebra.ofId k E
  have he := ev_map (1 : M k n) e f
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at he
  exact he.symm

theorem D_proj (f : P k n) (y : M E n) (L : E →ₗ[k] k) :
    L (D f 1 y) = D f 1 (y.map L) := by
  rw [D,D,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ev_base,← Algebra.smul_def,map_smul,smul_eq_mul]
    rfl

theorem TV.proj {y : M E n} (hy : TV G y) (L : E →ₗ[k] k) : TV G (y.map L) := by
  intro f hf
  rw [← D_proj,hy f hf,map_zero]

theorem projected_mul (x : M E n) (y : M k n) (L : E →ₗ[k] k) :
    (x*y.map (algebraMap k E)).map L = x.map L * y ∧
    (y.map (algebraMap k E)*x).map L = y * x.map L := by
  constructor
  · ext i j
    rw [Matrix.map_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Matrix.map_apply,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
      rfl
  · ext i j
    rw [Matrix.map_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Matrix.map_apply,← Algebra.smul_def,map_smul,smul_eq_mul]
      rfl

theorem DD_proj (f : P k n) (x : M E n) (y : M k n) (L : E →ₗ[k] k) :
    L (DD f 1 x (y.map (algebraMap k E))) = DD f 1 (x.map L) y := by
  rw [DD,DD,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show coords (y.map (algebraMap k E)) i = algebraMap k E (coords y i) from rfl,
      mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,D_proj,mul_comm]

theorem pair_proj (f : P k n) (x : M E n) (y : M k n) (L : E →ₗ[k] k) :
    L (pair f x (y.map (algebraMap k E))) = pair f (x.map L) y := by
  simp only [pair,H,mixed,map_add,D_proj,(projected_mul x y L).1,(projected_mul x y L).2]
  rw [DD_symm _ _ (y.map _),DD_symm _ _ y,DD_proj]

def Perfect (G : Set (M k n)) (f : P k n) (E : Type) [Field E] [Algebra k E] : Prop :=
  ∀ x : M E n, TV G x → (∀ y : M E n, TV G y → pair f x y = 0) → x = 0

theorem Perfect.base {f : P k n} (h : Perfect G f k) : Perfect G f E := by
  intro x hx hy
  have he (L : E →ₗ[k] k) : x.map L = 0 := by
    apply h _ (hx.proj L)
    intro y ht
    have hty : TV G (y.map (algebraMap k E)) := ht.map (Algebra.ofId k E)
    rw [← pair_proj,hy _ hty,map_zero]
  apply Matrix.ext
  intro i j
  apply Module.forall_dual_apply_eq_zero_iff k _ |>.mp
  intro L
  exact congrArg (fun t : M k n => t i j) (he L)

end WN.Diff
end
noncomputable section
namespace WN.Diff
open WY WG WC

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {n : ℕ} {G : Set (M k n)} {f : P k n}

def Central (G : Set (M k n)) (f : P k n) : Prop :=
  ∀ g ∈ G, ∀ x ∈ G, ev (ad g x) f = ev x f

theorem Central.at (h : GroupData G) (hf : Central G f)
    {x t : M R n} (hx : point G x) (hu : IsUnit x.det)
    (ht : point G t) : ev (ad x t) f = ev t f := by
  let Y : M (MvPolynomial (IX n) R) n := Matrix.of fun i j => MvPolynomial.X (i,j)
  let c := (MvPolynomial.C : R →+* MvPolynomial (IX n) R)
  let p := ev (x.map c * Y * x⁻¹.map c) f - ev Y f
  have e (z : M R n) : MvPolynomial.eval (coords z) p = ev (ad x z) f - ev z f := by
    let φ := (MvPolynomial.aeval (coords z) :
      MvPolynomial (IX n) R →ₐ[R] R).restrictScalars k
    have h1 : (x.map c).map φ = x := Matrix.ext fun i j =>
      MvPolynomial.aeval_C (coords z) (x i j)
    have h2 : Y.map φ = z := Matrix.ext fun i j => MvPolynomial.aeval_X (coords z) (i,j)
    have h3 : (x⁻¹.map c).map φ = x⁻¹ := Matrix.ext fun i j =>
      MvPolynomial.aeval_C (coords z) (x⁻¹ i j)
    change φ (_ - _) = _
    rw [map_sub,ev_map,ev_map,Matrix.map_mul,Matrix.map_mul,h1,h3,h2,ad]
  rw [← sub_eq_zero,← e t]
  refine WN.extend_vanishing G t ht p fun a ha => ?_
  rw [e]
  obtain ⟨d,q,hq⟩ := clear_ad a f
  have hz : WG.zero G (q-detPoly k n ^ d * MvPolynomial.C (ev a f)) := by
    intro g hg
    rw [← ev_self,map_sub,map_mul,map_pow,ev_detPoly,hq k g (h.det hg),
      show a.map (algebraMap k k) = a from rfl,hf _ hg _ ha,
      show ev g (MvPolynomial.C (ev a f)) = ev a f from MvPolynomial.aeval_C _ _]
    exact sub_self _
  have he := hx _ hz
  rw [map_sub,map_mul,map_pow,ev_detPoly,hq R x hu,sub_eq_zero] at he
  apply sub_eq_zero.mpr
  apply (hu.pow d).mul_left_cancel
  rw [he]
  rw [show ev x (MvPolynomial.C (ev a f)) = algebraMap k R (ev a f) from MvPolynomial.aeval_C _ _]
  exact congrArg (x.det^d * ·) (ev_map a (Algebra.ofId k R) f)

theorem Central.first (h : GroupData G) (hf : Central G f)
    {u z : M R n} (hu : point G u) (hz : TV G z) :
    D f u (z*u-u*z) = 0 := by
  have he := hf.at h (hz.point h) (bump_unit z) (point_const hu)
  rw [ad,bump_inv,bump_mul,bump_mul,one_mul,one_mul,mul_one,mul_one,zero_add,
    mul_neg,add_comm,← sub_eq_add_neg] at he
  have he' := congrArg TrivSqZeroExt.snd he
  rw [ev_bump_snd,ev_bump_snd] at he'
  rw [he']
  simp [D,coords]

theorem Central.left (h : GroupData G) (hf : Central G f)
    {u z v : M R n} (hu : point G u) (hz : TV G z)
    (hv : TV G v) (hc : Commute z v) :
    mixed f u (v*u) (z*u-u*z) (v*(z*u-u*z)) = 0 := by
  have hp := point_mul h (hv.point h) (point_const hu)
  rw [bump_mul,one_mul,one_mul,zero_add] at hp
  have hz' : TV G (bump z 0) := by
    rw [bump_const]
    exact hz.map (IsScalarTower.toAlgHom k R _)
  have he := hf.first h hp hz'
  have eq : z*(v*u)-(v*u)*z = v*(z*u-u*z) := by
    rw [← mul_assoc,hc.eq,mul_assoc,mul_assoc v u z,mul_sub]
  rw [bump_mul,bump_mul,bump_sub,zero_mul,mul_zero,add_zero,zero_add,eq] at he
  exact (D_bump_snd _ _ _ _ _).symm.trans
    (congrArg TrivSqZeroExt.snd he)

theorem Central.right (h : GroupData G) (hf : Central G f)
    {u z v : M R n} (hu : point G u) (hz : TV G z)
    (hv : TV G v) (hc : Commute z v) :
    mixed f u (u*v) (z*u-u*z) ((z*u-u*z)*v) = 0 := by
  have hp := point_mul h (point_const hu) (hv.point h)
  rw [bump_mul,mul_one,zero_mul,add_zero] at hp
  have hz' : TV G (bump z 0) := by
    rw [bump_const]
    exact hz.map (IsScalarTower.toAlgHom k R _)
  have he := hf.first h hp hz'
  have eq : z*(u*v)-(u*v)*z = (z*u-u*z)*v := by
    rw [mul_assoc u v z,← hc.eq,← mul_assoc,← mul_assoc,sub_mul]
  rw [bump_mul,bump_mul,bump_sub,zero_mul,mul_zero,add_zero,zero_add,eq] at he
  exact (D_bump_snd _ _ _ _ _).symm.trans
    (congrArg TrivSqZeroExt.snd he)

end WN.Diff
end

noncomputable section
namespace WN.Diff
open WY WG WC

variable {k R E : Type} [Field k] [CommRing R] [Algebra k R]
    [Field E] [Algebra k E] {n : ℕ} {G : Set (M k n)} {f : P k n}

theorem mixed_smul (f : P k n) (x y z w : M R n) (s : R) :
    mixed f x y (s • z) (s • w) = s * mixed f x y z w := by
  rw [mixed,mixed,D_smul,mul_add]
  congr 1
  rw [DD,DD,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show coords (s • z) i = s * coords z i from rfl]
    ring

theorem central_zero (h : GroupData G) (hf : WG.zero G f) : Central G f := by
  intro g hg x hx
  have ha : ad g x ∈ G := (h.group _ ((h.group _ hg).2.2 _ hx)).2.2 _ (h.group _ hg).2.1
  rw [ev_self,ev_self,hf _ ha,hf _ hx]

theorem tangent_error (h : GroupData G) (q : R →ₐ[k] E) {s : R}
    (hs : ∀ a, s * a = 0 → q a = 0) {u z a : M R n}
    (hu : point G u) (hq : u.map q = 1) (hz : TV G z)
    (he : z*u-u*z = s • a) : TV G (a.map q) := by
  intro f hf
  have hd := (central_zero h hf).first h hu hz
  rw [he,D_smul] at hd
  have heq := hs _ hd
  rw [D_map,hq] at heq
  exact heq

theorem orth_error (h : GroupData G) (hf : Central G f) (q : R →ₐ[k] E) {s : R}
    (hs : ∀ a, s * a = 0 → q a = 0) {u z a v : M R n}
    (hu : point G u) (hq : u.map q = 1) (hz : TV G z)
    (he : z*u-u*z = s • a) (hv : TV G v) (hc : Commute z v) :
    pair f (a.map q) (v.map q) = 0 := by
  have hl := hf.left h hu hz hv hc
  have hr := hf.right h hu hz hv hc
  rw [he,Matrix.mul_smul,mixed_smul] at hl
  rw [he,Matrix.smul_mul,mixed_smul] at hr
  have hl' := hs _ hl
  have hr' := hs _ hr
  rw [mixed_map, Matrix.map_mul, Matrix.map_mul, hq, mul_one] at hl'
  rw [mixed_map, Matrix.map_mul, Matrix.map_mul, hq, one_mul] at hr'
  unfold mixed at hr'
  rw [DD_symm] at hr'
  exact (congrArg₂ (· + ·) hr' hl').trans (zero_add _)

theorem bracket_error (h : GroupData G) (hf : Central G f)
    {z y : M E n} (hz : TV G z) (hy : TV G y) :
    TV G (z*y-y*z) ∧ ∀ v : M E n, TV G v → Commute z v → pair f (z*y-y*z) v = 0 := by
  let e := IsScalarTower.toAlgHom k E (DualNumber E)
  let q := TrivSqZeroExt.fstHom k E E
  let s := (DualNumber.eps : DualNumber E)
  have hs (a) (ha : s * a = 0) : q a = 0 := by
    have hh := congrArg TrivSqZeroExt.snd ha
    rw [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,one_mul,zero_add] at hh
    exact hh
  have he (x : M E n) : (x.map e).map q = x := rfl
  have hu : (bump 1 y).map q = 1 := by
    ext i j
    change (bump 1 y i j).fst = _
    rw [bump, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul,DualNumber.fst_eps,zero_mul,add_zero]
    rfl
  have hbr : z.map e * bump 1 y - bump 1 y * z.map e = s • (z*y-y*z).map e := by
    have heq : z.map e = bump z 0 := (bump_const z).symm
    rw [heq]
    simp only [bump_mul,bump_sub,one_mul,mul_one,zero_add,add_zero,mul_zero,sub_self]
    rw [bump,Matrix.map_zero _ (map_zero _),zero_add]
    rfl
  have ht := tangent_error h q hs (hy.point h) hu (hz.map e) hbr
  refine ⟨ht,fun v hv hc => ?_⟩
  have hc' : Commute (z.map e) (v.map e) := by
    change z.map e * v.map e = v.map e * z.map e
    rw [← Matrix.map_mul,← Matrix.map_mul,hc.eq]
  have hn := orth_error h hf q hs (hy.point h) hu (hz.map e) hbr (hv.map e) hc'
  rw [he,he] at hn
  exact hn

end WN.Diff
end
noncomputable section
namespace WN.Diff
open WY WG

variable {k E V : Type} [Field k] [Field E] [Algebra k E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem image_of_orth (B : V →ₗ[E] Module.Dual E V)
    (hb : ∀ x, (∀ y, B x y = 0) → x = 0)
    (L : Module.End E V) (hl : ∀ x y, L y = 0 → B (L x) y = 0)
    (z : V) (hz : ∀ y, L y = 0 → B z y = 0) : ∃ x, L x = z := by
  have hB : LinearMap.ker B = ⊥ := LinearMap.ker_eq_bot'.mpr
    (fun x hx => hb x fun y => by rw [hx];rfl)
  have hle : LinearMap.range (B.comp L) ≤ (LinearMap.ker L).dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun y hy => hl x y hy
  have heq : LinearMap.range (B.comp L) = (LinearMap.ker L).dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := (B.comp L).finrank_range_add_finrank_ker
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker L)
    rw [LinearMap.ker_comp_of_ker_eq_bot _ hB] at h1
    omega
  have hm : B z ∈ LinearMap.range (B.comp L) := by
    rw [heq]
    exact (Submodule.mem_dualAnnihilator _).mpr fun y hy => hz y hy
  obtain ⟨x,hx⟩ := hm
  exact ⟨x,LinearMap.ker_eq_bot.mp hB hx⟩

variable {n : ℕ} {G : Set (M k n)} {f : P k n}

theorem corrector (h : GroupData G) (hf : Central G f) (hp : Perfect G f E)
    {z a : M E n} (hz : TV G z) (ha : TV G a)
    (ho : ∀ v : M E n, TV G v → Commute z v → pair f a v = 0) :
    ∃ w, TV G w ∧ z*w - w*z = a := by
  let U := tangents h (algebraMap k E)
  have hu (x : M E n) : x ∈ U ↔ TV G x := tv_iff.symm
  let B : U →ₗ[E] Module.Dual E U :=
    { toFun := fun x =>
        { toFun := fun y => pair f x.val y.val
          map_add' := fun y z => by
            change pair f x.val (y.val + z.val) = _
            rw [pair_symm, pair_add,pair_symm _ y.val,pair_symm _ z.val]
          map_smul' := fun c y => by
            change pair f x.val (c • y.val) = c * pair f x.val y.val
            rw [pair_symm,pair_smul,pair_symm _ y.val] }
      map_add' := fun x y => LinearMap.ext fun z => pair_add f x.val y.val z.val
      map_smul' := fun c x => LinearMap.ext fun z => pair_smul f x.val z.val c }
  let L : Module.End E U :=
    { toFun := fun x => ⟨z*x.val-x.val*z,(hu _).mpr
        (bracket_error h hf hz ((hu _).mp x.property)).1⟩
      map_add' := fun x y => Subtype.ext (by
        change z*(x.val+y.val)-(x.val+y.val)*z = (z*x.val-x.val*z)+(z*y.val-y.val*z)
        rw [mul_add,add_mul,add_sub_add_comm])
      map_smul' := fun c x => Subtype.ext (by
        change z*(c • x.val)-(c • x.val)*z = c • (z*x.val-x.val*z)
        rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]) }
  have hB (x : U) (hx : ∀ y, B x y = 0) : x = 0 := by
    exact Subtype.ext (hp x.val ((hu _).mp x.property)
      fun y hy => hx ⟨y,(hu _).mpr hy⟩)
  have hker (x : U) (hx : L x = 0) : Commute z x.val :=
    sub_eq_zero.mp (congrArg Subtype.val hx)
  have hL (x y : U) (hy : L y = 0) : B (L x) y = 0 :=
    (bracket_error h hf hz ((hu _).mp x.property)).2 y.val
      ((hu _).mp y.property) (hker y hy)
  obtain ⟨w,hw⟩ := image_of_orth B hB L hL ⟨a,(hu _).mpr ha⟩
    fun y hy => ho y.val ((hu _).mp y.property) (hker y hy)
  exact ⟨w.val,(hu _).mp w.property,congrArg Subtype.val hw⟩

end WN.Diff
end
noncomputable section
namespace WN.Diff
open WY WG Polynomial

variable {k B C E : Type} [Field k] [CommRing B] [CommRing C] [Field E]
    [Algebra k B] [Algebra k C] [Algebra k E] {n : ℕ} {G : Set (M k n)}

theorem smooth_step [PerfectField k] (h : GroupData G) (hi : irred G)
    (q : B →ₐ[k] C) (hq : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q))
    (e : C →ₐ[k] E) (he : ∀ z : C, e z ≠ 0 → IsUnit z)
    {x : M C n} (hx : point G x) (he1 : x.map e = 1) :
    ∃ y : M B n, point G y ∧ y.map q = x := by
  have : (WG.I G).IsPrime := prime_I h hi
  obtain ⟨d,hnot,hd⟩ := smooth_principal (k:=k) (CoordRing G)
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective d
  have hf : ¬WG.zero G f :=
    fun hf => hnot (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_I.mpr hf))
  unfold WG.zero at hf
  push Not at hf
  obtain ⟨g,hg,hnz⟩ := hf
  have hu : IsUnit (ev (g.map (algebraMap k C) * x) f) := by
    apply he
    rw [ev_map,Matrix.map_mul,he1,mul_one,map_base]
    have he' : ev (g.map (algebraMap k E)) f = algebraMap k E (ev g f) :=
      (ev_map g (Algebra.ofId k E) f).symm
    rw [he',ev_self]
    exact (map_ne_zero_iff _ (algebraMap k E).injective).mpr hnz
  obtain ⟨y,hy,hqy⟩ := smooth_lift_aux f q hq hn (point_left h hg hx) hu
  refine ⟨(g⁻¹).map (algebraMap k B) * y, point_left h (h.group _ hg).2.1 hy, ?_⟩
  rw [Matrix.map_mul,map_base,hqy,← Matrix.mul_assoc,← Matrix.map_mul,
    Matrix.nonsing_inv_mul g (h.det hg),Matrix.map_one _ (map_zero _) (map_one _),one_mul]

def last (E : Type) [Field E] (d : ℕ) := jet E (d+1) (X^d)

variable {d : ℕ}

theorem last_ne : last E d ≠ 0 := by
  rw [last,Ne,jet_zero,X_pow_dvd_iff]
  intro hh
  have he := hh d (Nat.lt_succ_self _)
  simp at he

theorem last_zero : cut E d.le_succ (last E d) = 0 := by
  rw [last,cut_jet,jet_zero]

theorem last_sq (hd : 1 ≤ d) : last E d * last E d = 0 := by
  rw [last,← map_mul,← pow_add,jet_zero]
  exact pow_dvd_pow _ (by omega)

theorem last_detect (a : Jet E (d+1)) (ha : last E d * a = 0) :
    eps E (Nat.succ_pos _) a = 0 := by
  by_contra hn
  exact last_ne ((eps_unit (Nat.succ_pos _) a hn).mul_left_eq_zero.mp ha)

theorem last_factor (x : Jet E (d+1)) (hx : cut E d.le_succ x = 0) :
    ∃ r : Jet E (d+1), x = last E d * r := by
  obtain ⟨f,rfl⟩ := jet_surj x
  rw [cut_jet,jet_zero] at hx
  obtain ⟨g,rfl⟩ := hx
  exact ⟨jet E (d+1) g,map_mul _ _ _⟩

theorem last_factor_mat (x : M (Jet E (d+1)) n)
    (hx : x.map (cut E d.le_succ) = 0) :
    ∃ r : M (Jet E (d+1)) n, x = last E d • r := by
  have he (i j) : ∃ y, x i j = last E d * y :=
    last_factor _ (congrArg (fun z : M (Jet E d) n => z i j) hx)
  choose y hy using he
  exact ⟨Matrix.of y, Matrix.ext fun i j => hy i j⟩

theorem last_kill (x : Jet E (d+1)) (hx : eps E (Nat.succ_pos _) x = 0) :
    last E d * x = 0 := by
  obtain ⟨f,rfl⟩ := jet_surj x
  rw [eps_jet] at hx
  have he : X ∣ f := by rw [X_dvd_iff,coeff_zero_eq_eval_zero]; simpa using hx
  rw [last,← map_mul,jet_zero,pow_succ]
  exact mul_dvd_mul_left _ he

theorem last_match (x y : M (Jet E (d+1)) n)
    (hxy : x.map (eps E (Nat.succ_pos _)) = y.map (eps E (Nat.succ_pos _))) :
    last E d • x = last E d • y := by
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← sub_eq_zero,← mul_sub]
  apply last_kill
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun z : M E n => z i j) hxy

end WN.Diff
end

noncomputable section
namespace WN.Diff
open WY WG

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ} {d : ℕ}
    {G : Set (M k n)} {z y : M E n} {f : P k n}

theorem sub_point {R : Type} [CommRing R] [Algebra k R] (p : P k n) (u W : M R n)
    {s : R} (hs : s*s = 0) (hu : ev u p = 0) (hd : s * D p u W = 0) :
    ev (u - s • W) p = 0 := by
  have hn : (-s)*(-s)=0 := by rw [neg_mul_neg]; exact hs
  rw [sub_eq_add_neg,← neg_smul,ev_step _ _ _ hn,hu,neg_mul,hd,neg_zero,add_zero]

theorem sub_comm {R : Type} [CommRing R] (Z u W : M R n) (s : R)
    (he : Z*u-u*Z = s • (Z*W-W*Z)) : Commute Z (u-s • W) := by
  change Z * (u - s • W) = (u - s • W) * Z
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply sub_eq_zero.mp
  rw [sub_sub_sub_comm,← smul_sub,he,sub_self]

theorem comm_scaled {R : Type} [CommRing R] {Z Y : M R n} (s : R)
    (hc : Z*Y = Y*Z) : Commute Z (s • Y) := by
  change Z * (s • Y) = (s • Y) * Z
  rw [Matrix.mul_smul,Matrix.smul_mul,hc]

theorem repair (h : GroupData G) (hf : Central G f) (hp : Perfect G f E)
    (hd : 1 ≤ d) (hz : TV G z) {u : M (Jet E (d+1)) n}
    (hu : point G u) (he : u.map (eps E (Nat.succ_pos _)) = 1)
    (hc : Commute (z.map (algebraMap E (Jet E d))) (u.map (cut E d.le_succ))) :
    ∃ v : M (Jet E (d+1)) n, point G v ∧
      Commute (z.map (algebraMap E (Jet E (d+1)))) v ∧ v.map (cut E d.le_succ) =
        u.map (cut E d.le_succ) := by
  let R := Jet E (d+1)
  let i : E →ₐ[k] R := IsScalarTower.toAlgHom k E R
  let q := (eps E (Nat.succ_pos d)).restrictScalars k
  let s := last E d
  let Z := z.map (algebraMap E R)
  have hq : u.map q = 1 := he
  have hZ : TV G Z := hz.map i
  have h0 : (Z*u-u*Z).map (cut E d.le_succ) = 0 := by
    unfold Z
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_mul,map_base,hc.eq,sub_self]
  obtain ⟨b,hb⟩ := last_factor_mat _ h0
  have hs : ∀ r, s*r = 0 → q r = 0 := last_detect
  have ha := tangent_error h q hs hu hq hZ hb
  have ho (v : M E n) (hv : TV G v) (hc' : Commute z v) :
      pair f (b.map q) v = 0 := by
    have hc'' : Commute Z (v.map i) := by
      change z.map i * v.map i = v.map i * z.map i
      rw [← Matrix.map_mul,← Matrix.map_mul,hc'.eq]
    have hh := orth_error h hf q hs hu hq hZ hb (hv.map i) hc''
    have hvi : (v.map i).map q = v :=
      Matrix.ext fun l m => (eps E (Nat.succ_pos d)).commutes _
    rwa [hvi] at hh
  obtain ⟨w,hw,hw'⟩ := corrector h hf hp hz ha ho
  let W := w.map (algebraMap E R)
  refine ⟨u - s • W,?_,?_,?_⟩
  · intro p hpg
    have heq := D_map p u W q
    have hwq : W.map q = w := Matrix.ext fun l m => (eps E (Nat.succ_pos d)).commutes _
    rw [hq,hwq,hw p hpg] at heq
    exact sub_point p u W (last_sq hd) (hu p hpg) (last_kill _ heq)
  · have hs' : s • (Z * W - W * Z) = s • b := by
      apply last_match
      unfold Z W
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul,Matrix.map_mul]
      have hback (y : M E n) :
          (y.map (algebraMap E R)).map (eps E (Nat.succ_pos d)) = y :=
        Matrix.ext fun l m => (eps E (Nat.succ_pos d)).commutes _
      rw [hback,hback]
      exact hw'
    exact sub_comm Z u W s (hb.trans hs'.symm)
  · ext l m
    rw [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,
      show cut E d.le_succ s = 0 from last_zero, zero_mul,sub_zero]
    rfl

theorem next_lift [PerfectField k] (h : GroupData G) (hi : irred G)
    (hf : Central G f) (hp : Perfect G f E)
    (hd : 1 ≤ d) (hz : TV G z) {u : M (Jet E d) n}
    (hu : point G u) (he : u.map (eps E hd) = 1)
    (hc : Commute (z.map (algebraMap E (Jet E d))) u) :
    ∃ v : M (Jet E (d+1)) n, point G v ∧
      Commute (z.map (algebraMap E (Jet E (d+1)))) v ∧ v.map (cut E d.le_succ) = u := by
  let q := (cut E d.le_succ).restrictScalars k
  obtain ⟨x,hx,hxe⟩ := smooth_step h hi q (cut_surj d.le_succ) ⟨2,cut_sq hd⟩
    ((eps E hd).restrictScalars k) (eps_unit hd) hu he
  change x.map (cut E d.le_succ) = u at hxe
  have he' : x.map (eps E (Nat.succ_pos _)) = 1 := by
    rw [← he,← hxe]
    exact Matrix.ext fun l m => (eps_cut d.le_succ hd (Nat.succ_pos d) (x l m)).symm
  obtain ⟨v,hv,hv',hve⟩ := repair h hf hp hd hz hx he' (by rw [hxe];exact hc)
  exact ⟨v,hv,hv',hve.trans hxe⟩

theorem first_point (h : GroupData G) (hy : TV G y) :
    point G (firstJet y) := by
  let i : E →ₐ[k] Jet E 2 := IsScalarTower.toAlgHom k E _
  have ht : TV G (y.map (algebraMap E (Jet E 2))) := hy.map i
  have he := point_map (rational_point h.one) (Algebra.ofId k (Jet E 2))
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at he
  intro p hp
  rw [firstJet_eq,ev_step _ _ _ delta_sq, ht _ hp,he p hp,mul_zero,add_zero]

theorem first_commute (hc : Commute z y) :
    Commute (z.map (algebraMap E (Jet E 2))) (firstJet y) := by
  rw [firstJet_eq]
  apply Commute.add_right (Commute.one_right _)
  apply comm_scaled
  rw [← Matrix.map_mul,← Matrix.map_mul,hc.eq]

theorem lifts [PerfectField k] (h : GroupData G) (hi : irred G)
    (hf : Central G f) (hp : Perfect G f E)
    (hz : TV G z) (hy : TV G y) (hc : Commute z y) (a : ℕ) :
    ∃ u : M (Jet E (a+2)) n, point G u ∧
      Commute (z.map (algebraMap E (Jet E (a+2)))) u ∧
      short (show 2 ≤ a+2 by omega) u = firstJet y ∧
      u.map (eps E (show 0 < a+2 by omega)) = 1 := by
  induction a with
  | zero =>
    refine ⟨firstJet y,first_point h hy,first_commute hc,?_,eps_first y⟩
    ext i j
    exact cut_jet (show 2 ≤ 0+2 by omega) (WG.line y i j)
  | succ a ih =>
    obtain ⟨u,hu,hcu,hs,he⟩ := ih
    obtain ⟨v,hv,hcv,hq⟩ := next_lift h hi hf hp (by omega) hz hu he hcu
    refine ⟨v,hv,hcv,?_,?_⟩
    · rw [← hs,← hq]
      ext i j
      change cut E (show 2 ≤ a+2+1 by omega) (v i j) =
        cut E (show 2 ≤ a+2 by omega) (cut E (a+2).le_succ (v i j))
      obtain ⟨p,e⟩ := jet_surj (v i j)
      rw [← e]
      rfl
    · rw [← he,← hq]
      ext i j
      exact (eps_cut (a+2).le_succ (by omega) (by omega) (v i j)).symm

end WN.Diff
end

noncomputable section
namespace WN.Diff
open WY WG WC TrivSqZeroExt

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

abbrev Mix (k : Type) := DualNumber (DualNumber k)

def curve (y z : M k n) : M (Mix k) n :=
  bump (bump 1 y) (bump z (y*z))

theorem curve_H (y z : M k n) (f : P k n) :
    (ev (curve y z) f).snd.snd = H f y z := by
  rw [curve,ev_bump_snd,D_bump_snd,H]

theorem curve_point (h : GroupData G) {y z : M k n} (hy : TV G y) (hz : TV G z) :
    point G (curve y z) := by
  have hz' : TV G (bump z 0) := by
    rw [bump_const]
    exact hz.map (IsScalarTower.toAlgHom k k _)
  have he := point_mul h (point_const (hy.point h)) (hz'.point h)
  rw [bump_mul,mul_one,mul_one,add_zero,bump_mul,one_mul,mul_zero,zero_add] at he
  exact he

theorem curve_conj {g : M k n} (hg : IsUnit g.det) (y z : M k n) :
    g.map (algebraMap k (Mix k)) * curve y z * g⁻¹.map (algebraMap k (Mix k)) =
      curve (ad g y) (ad g z) := by
  have ht (x : M k n) : x.map (algebraMap k (Mix k)) = bump (bump x 0) 0 := by
    rw [bump_const,bump_const]
    rfl
  rw [ht,ht]
  simp only [curve,ad,bump_mul,mul_zero,zero_mul,add_zero,zero_add,mul_one,
    Matrix.mul_nonsing_inv _ hg]
  rw [← mul_assoc (g*y*g⁻¹) (g*z),mul_assoc (g*y) g⁻¹ (g*z),
    Matrix.nonsing_inv_mul_cancel_left _ _ hg,mul_assoc g y z]

theorem curve_conj_eval {g : M k n} (hg : IsUnit g.det) (y z : M k n) (f : P k n) :
    ev (curve y z) (WC.conj g f) = ev (curve (ad g y) (ad g z)) f := by
  rw [WC.conj,right_eval,left_eval,← Matrix.mul_assoc,curve_conj hg]

theorem Central.ad_H (h : GroupData G) {f : P k n} (hf : Central G f)
    {g y z : M k n} (hg : g ∈ G) (hy : TV G y) (hz : TV G z) :
    H f (ad g y) (ad g z) = H f y z := by
  have he := curve_point h hy hz (WC.conj g f - f) (by
    intro x hx
    rw [← ev_self,map_sub,conj_eval,hf g hg _ hx,sub_self])
  rw [map_sub,curve_conj_eval (h.det hg),sub_eq_zero] at he
  rw [← curve_H,← curve_H,he]

def tip (a : k) : Mix k := inr (inr a)

theorem tip_sum {ι : Type} (s : Finset ι) (a : ι → k) :
    (∑ i ∈ s, tip (a i)) = tip (∑ i ∈ s, a i) := by
  simp only [tip,inr_sum]

theorem mul_tip (r : Mix k) (a : k) :
    r * tip a = tip (r.fst.fst * a) := by
  apply TrivSqZeroExt.ext
  · simp [tip]
  rw [DualNumber.snd_mul,tip,fst_inr,snd_inr,mul_zero,add_zero,tip,snd_inr]
  apply TrivSqZeroExt.ext
  · simp
  simp

theorem curve_value (f : P k n) (x y : M k n) :
    (ev (curve x y) f).fst.fst = ev (1 : M k n) f := by
  have he {R : Type} [CommRing R] [Algebra k R] (x y : M R n) :
      (ev (bump x y) f).fst = ev x f := by
    rw [ev_bump,fst_add,fst_mul,DualNumber.fst_eps,zero_mul,add_zero]
    rfl
  rw [curve,he,he]

def shiftX (k : Type) [Field k] {n : ℕ} (i : IX n) : P k n :=
  MvPolynomial.X i - MvPolynomial.C (coords (1 : M k n) i)

theorem shift_value (x : M k n) (i : IX n) :
    let z := ev (curve x x) (shiftX k i)
    z.fst.fst = 0 ∧ z.fst.snd = coords x i ∧ z.snd.fst = coords x i := by
  have hb {R : Type} [CommRing R] (u v : M R n) :
      (bump u v i.1 i.2).fst = u i.1 i.2 ∧ (bump u v i.1 i.2).snd = v i.1 i.2 := by
    rw [bump, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
      Matrix.map_apply,snd_eps,fst_add,fst_mul,DualNumber.fst_eps,zero_mul,add_zero]
    exact ⟨rfl,rfl⟩
  dsimp only [shiftX]
  rw [map_sub,ev,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  simp only [coords,curve,fst_sub,snd_sub,(hb _ _).1,(hb _ _).2]
  exact ⟨sub_self _, sub_zero _, sub_zero _⟩

theorem tip_prod {x y : Mix k} (hx : x.fst.fst = 0) (hy : y.fst.fst = 0) :
    x * y = tip (x.fst.snd * y.snd.fst + x.snd.fst * y.fst.snd) := by
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext <;> simp only [tip,fst_inr,fst_zero,snd_zero,
      fst_mul,DualNumber.snd_mul,hx,hy,mul_zero,zero_mul,add_zero]
  · apply TrivSqZeroExt.ext <;> simp only [tip,snd_inr,fst_inr,fst_add,snd_add,
      fst_mul,DualNumber.snd_mul,hx,hy,mul_zero,zero_mul,add_zero,zero_add]

def quadratic (b : Coeff k n) : P k n :=
  ∑ i, ∑ j, MvPolynomial.C (b i j) * (shiftX k i * shiftX k j)

theorem quad_curve (b : Coeff k n) (x : M k n) :
    ev (curve x x) (quadratic b) = tip (2 * WY.pair b x x) := by
  rw [quadratic,WY.pair,map_sum,Finset.mul_sum,← tip_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.mul_sum,← tip_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hi,hi',hi''⟩ := shift_value x i
  obtain ⟨hj,hj',hj''⟩ := shift_value x j
  rw [map_mul,map_mul,tip_prod hi hj,hi',hi'',hj',hj'',mul_tip,curve_value,
    ev,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
  congr 1
  unfold coords
  ring

theorem curve_determinant (x : M k n) (m : ℕ) (a : k) :
    (curve x x).det ^ m * tip a = tip a := by
  rw [mul_tip,← ev_detPoly (k:=k),← map_pow,curve_value,map_pow,ev_detPoly,
    Matrix.det_one,one_pow,one_mul]

end WN.Diff
end

noncomputable section
namespace WN.Diff
open WY WG WC

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem average (h : GroupData G) {b : Coeff k n} (hb : InvPair G b) :
    ∃ f : P k n, WN.Regular.Invariant G f ∧ ∀ x, lie G x →
      ev (curve x x) f = tip ((Nat.card ↥(W G) : k) * (2 * WY.pair b x x)) := by
  classical
  have := wg_finite h
  let _ := Fintype.ofFinite ↥(WY.WG h)
  have he (σ : ↥(WY.WG h)) : ∃ g : Norm G, onT h g = σ.val := σ.property
  choose r hr using he
  let f := ∑ σ : ↥(WY.WG h), WC.conj (r σ).val (quadratic b)
  refine ⟨f,?_,?_⟩
  · have hT (t : Torus G) : ev t.val f =
        ∑ σ : ↥(WY.WG h), ev (σ.val t).val (quadratic b) := by
      unfold f
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← hr,conj_eval,onT_apply]
      rfl
    rintro π ⟨w,hw⟩ t ht
    let a : Torus G := ⟨t,ht⟩
    let τ : ↥(WY.WG h) := ⟨onT h w,⟨w,rfl⟩⟩
    have eq : WN.Regular.twist π t = (τ.val a).val := by
      apply diag_ext (fun i j hij => Matrix.diagonal_apply_ne _ hij) (τ.val a).property.2
      intro i
      rw [Matrix.diagonal_apply_eq]
      exact (normal_entry h w a (hw i)).symm
    rw [eq,hT,hT a]
    exact Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ : ↥(WY.WG h) => ev (σ.val a).val (quadratic b))
  · intro x hx
    unfold f
    rw [map_sum]
    have hv (σ : ↥(WY.WG h)) : ev (curve x x) (WC.conj (r σ).val (quadratic b)) =
        tip (2 * WY.pair b x x) := by
      rw [curve_conj_eval (h.det (r σ).property.1),quad_curve,ad,
        (hb x x hx hx).2 _ (r σ).property.1]
    simp only [hv]
    rw [tip_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,wg_card]

variable [IsAlgClosed k]

theorem class_tangent (p : ℕ) [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    {b : Coeff k n} (hb : InvPair G b) :
    ∃ q : P k n, Central G q ∧ ∀ x, lie G x → WY.diag x →
      H q x x = (Nat.card ↥(W G) : k) * (2 * WY.pair b x x) := by
  obtain ⟨f,hf,hval⟩ := average h hb
  obtain ⟨m,q,hq,hq'⟩ := WN.Regular.extend_class p h hi hc ht hm hf
  refine ⟨q,hq,?_⟩
  intro x hx hd
  have hl := tv_lie.mpr ((lie_T_iff h hi hc ht hm x).mpr ⟨hx,hd⟩)
  have hz := curve_point (tor_group h) hl hl (q - detPoly k n ^ m * f) (by
    intro t ht'
    rw [← ev_self,map_sub,map_mul,map_pow,ev_detPoly,hq' t ht',sub_self])
  rw [map_sub,map_mul,map_pow,ev_detPoly,hval _ hx,curve_determinant,sub_eq_zero] at hz
  rw [← curve_H,hz]
  rfl

omit [IsAlgClosed k] in
theorem H_poly (q : P k n) :
    ∃ P : WG.P k n, ∀ x : M k n, ev x P = H q x x := by
  let X := genericMatrix k n
  refine ⟨H q X X,fun x => ?_⟩
  rw [H,H,mixed_map, Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_mul]
  have he : X.map (ev x) = x := generic_eval x
  rw [he]

omit [IsAlgClosed k] in
theorem pair_poly (b : Coeff k n) :
    ∃ P : WG.P k n, ∀ x : M k n, ev x P = WY.pair b x x := by
  refine ⟨∑ i,∑ j, MvPolynomial.C (b i j)*MvPolynomial.X i*MvPolynomial.X j,fun x => ?_⟩
  simp only [WY.pair,ev,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,coords,
    Algebra.algebraMap_self_apply]

theorem class_form (p : ℕ) [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G) (hd : RootNonzero G)
    {b : Coeff k n} (hb : InvPair G b) :
    ∃ q : P k n, Central G q ∧ ∀ x, lie G x → ∀ y, lie G y →
      pair q x y = (Nat.card ↥(W G) : k) * 2 * 2 * WY.pair b x y := by
  obtain ⟨q,hq,hq'⟩ := class_tangent p h hi hc ht hm hb
  obtain ⟨P,hP⟩ := H_poly q
  obtain ⟨Q,hQ⟩ := pair_poly b
  let d : k := Nat.card ↥(W G)
  have eval (x : M k n) :
      ev x (P - MvPolynomial.C d * (MvPolynomial.C 2 * Q)) =
        H q x x - d * (2 * WY.pair b x x) := by
    rw [map_sub,map_mul,map_mul,hP,hQ]
    simp [ev]
  have hz (x) (hx : lie G x) : H q x x = d * (2 * WY.pair b x x) := by
    rw [← sub_eq_zero,← eval]
    apply dense_lie p h hc hd _ x hx
    intro g hg t ht hdiag
    change ev (ad g t) _ = 0
    rw [eval,hq.ad_H h hg (tv_lie.mpr ht) (tv_lie.mpr ht),ad,
      (hb t t ht ht).2 g hg,hq' t ht hdiag]
    exact sub_self _
  refine ⟨q,hq,?_⟩
  intro x hx y hy
  have hp := hz _ (lie_plus hx hy)
  rw [WY.pair_add_left,WY.pair_add_right,WY.pair_add_right,(hb y x hy hx).1] at hp
  have he : H q (x+y) (x+y) = H q x x + H q y y + pair q x y := by
    simp only [pair,H,mixed,DD,add_mul,mul_add,D_add,coords,Matrix.add_apply,
      Finset.sum_add_distrib]
    ring
  rw [he,hz x hx,hz y hy] at hp
  rw [eq_sub_of_add_eq' hp]
  dsimp only [d]
  ring

theorem class_perfect (p : ℕ) [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G) (hd : RootNonzero G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) (h2 : p ≠ 2)
    {b : Coeff k n} (hb : InvPair G b) (hperf : WY.Perfect b (lie G)) :
    ∃ q : P k n, Central G q ∧ Perfect G q k := by
  obtain ⟨q,hq,hq'⟩ := class_form p h hi hc ht hm hd hb
  have hw : (Nat.card ↥(W G) : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k p _).mp hp
  have ht : (2 : k) ≠ 0 := by
    intro hn
    have hh := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using hn)
    exact h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hh)
  refine ⟨q,hq,fun x hx hf => hperf x (tv_lie.mp hx) ?_⟩
  intro y hy
  have he := hf y (tv_lie.mpr hy)
  rw [hq' x (tv_lie.mp hx) y hy] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero hw ht) ht)

end WN.Diff
end

noncomputable section
namespace WN.Diff
open WY WG

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    {G : Set (M k n)} {z y : M E n} {f : P k n}

def centralIdeal (G : Set (M k n)) (z : M E n) : Ideal (P E n) :=
  ⨅ (d : ℕ) (x : M (Jet E d) n) (_ : point G x)
    (_ : Commute (z.map (algebraMap E (Jet E d))) x), RingHom.ker (ev (k:=E) x)

theorem mem_centralIdeal {p : P E n} : p ∈ centralIdeal G z ↔
    ∀ d (x : M (Jet E d) n), point G x → Commute (z.map (algebraMap E (Jet E d))) x →
    ev x p = 0 := by
  simp only [centralIdeal,Ideal.mem_iInf,RingHom.mem_ker]

theorem change_ev {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
    (x : M R n) (f : P k n) :
    ev x (MvPolynomial.map (algebraMap k E) f) = ev x f := by
  rw [ev,MvPolynomial.aeval_def,MvPolynomial.eval₂_map,← IsScalarTower.algebraMap_eq k E R]
  rfl

def cross (z : M E n) : M (P E n) n :=
  z.map (algebraMap E (P E n)) * genericMatrix E n -
    genericMatrix E n * z.map (algebraMap E (P E n))

theorem cross_ev {R : Type} [CommRing R] [Algebra E R] (x : M R n) (z : M E n) (i j : Fin n) :
    ev x (cross z i j) = (z.map (algebraMap E R) * x - x * z.map (algebraMap E R)) i j := by
  have he : (ev x).mapMatrix (cross z) =
      z.map (algebraMap E R) * x - x * z.map (algebraMap E R) := by
    rw [cross,map_sub,map_mul,map_mul,generic_eval]
    change (z.map _).map (ev x) * x - x * (z.map _).map (ev x) = _
    rw [map_base]
  exact congrArg (fun y : M R n => y i j) he

theorem radical [IsAlgClosed E] {i j : Fin n}
    (hi : ∀ x : M E n, pts G (algebraMap k E) x → Commute x z → x i j = 0) :
    detPoly E n * MvPolynomial.X (i,j) ∈ (centralIdeal G z).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K:=E),
    MvPolynomial.mem_vanishingIdeal_iff]
  intro t ht
  let x : M E n := Matrix.of fun i j => t (i,j)
  have van (g : P E n) (hg : g ∈ centralIdeal G z) : ev x g = 0 := ht g hg
  have hx : point G x := by
    intro p hp
    rw [← change_ev (E:=E)]
    exact van _ (mem_centralIdeal.mpr (fun _ v hv _ => by rw [change_ev,hv p hp]))
  have hc : Commute z x := by
    apply sub_eq_zero.mp
    ext r s
    have he : cross z r s ∈ centralIdeal G z := by
      rw [mem_centralIdeal]
      intro d v _ hv
      rw [cross_ev,hv.eq,sub_self,Matrix.zero_apply]
    have he' := van _ he
    rw [cross_ev] at he'
    exact he'
  change ev x (detPoly E n * MvPolynomial.X (i,j)) = 0
  rw [map_mul,ev_detPoly,ev,MvPolynomial.aeval_X]
  by_cases hu : x.det = 0
  · rw [hu,zero_mul]
  exact mul_eq_zero.mpr (Or.inr (hi x ⟨(Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hu),hx⟩ hc.symm))

omit [Algebra k E] in
theorem offDiag (h : GroupData G) (a : k →+* E) {i j : Fin n}
    (hi : ∀ x : M E n, pts G a x → Commute x z → x i j = 0) : i ≠ j := by
  intro he
  subst j
  have h1 := pts.base h h.one a
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
  exact one_ne_zero ((Matrix.one_apply_eq i).symm.trans (hi _ h1 (Commute.one_left _)))

theorem lift_from_form [PerfectField k] [IsAlgClosed E] (h : GroupData G) (hi : irred G)
    (hf : Central G f) (hp : Perfect G f E) :
    LiftCentral G (algebraMap k E) := by
  intro z hz y hy hcomm i j hv
  obtain ⟨a,ha⟩ := radical hv
  obtain ⟨u,hu,hcu,hs,_⟩ :=
    lifts h hi hf hp (tv_iff.mpr hz) (tv_iff.mpr hy) hcomm.symm a
  have he := mem_centralIdeal.mp ha (a+2) u hu hcu
  rw [map_pow] at he
  have hw := jet_nth _ he
  rw [ev_map] at hw
  change ev (short _ u) _ = 0 at hw
  rw [hs,map_mul,ev_detPoly] at hw
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp (firstJet_unit y)
  have he' := hu'.mul_right_eq_zero.mp hw
  change ev (firstJet y) (MvPolynomial.X (i,j)) = 0 at he'
  rw [ev,MvPolynomial.aeval_X,coords,firstJet_eq,Matrix.add_apply,
    Matrix.one_apply_ne (offDiag h _ hv),zero_add,Matrix.smul_apply,smul_eq_mul] at he'
  exact delta_const _ he'

end WN.Diff

namespace WN
open WY WG

variable {k E : Type} [Field k] [Field E] [IsAlgClosed k] [IsAlgClosed E] {n : ℕ}
    {G : Set (M k n)}

theorem lift_central (p : ℕ) [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G) (hd : RootNonzero G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) (h2 : p = 2 → ∀ g ∈ G, WY.diag g)
    {b : Coeff k n} (hb : InvPair G b) (hperf : WY.Perfect b (lie G)) (a : k →+* E) :
    LiftCentral G a := by
  let _ := a.toAlgebra
  by_cases hp2 : p = 2
  · intro z _ y hy _ i j hv
    have hij := Diff.offDiag h a hv
    have hz : WG.zero G (MvPolynomial.X (i,j)) := by
      intro x hx
      rw [MvPolynomial.eval_X]
      exact h2 hp2 x hx i j hij
    have hty : Diff.TV G y := Diff.tv_iff.mpr hy
    have he := hty _ hz
    rw [Diff.D_X] at he
    exact he
  obtain ⟨q,hq,hq'⟩ := Diff.class_perfect p h hi hc ht hm hd hp hp2 hb hperf
  exact Diff.lift_from_form (E:=E) h hi hq hq'.base

end WN
end

end LiuWeyl

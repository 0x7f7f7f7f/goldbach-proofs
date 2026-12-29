import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective

/- 闭矩阵群、余特征格、环面作用和切空间。 -/

namespace LiuWeyl

noncomputable section
namespace WG

variable {k : Type} [Field k] [PerfectField k]

theorem smooth_principal (A : Type) [CommRing A] [Algebra k A] [IsDomain A]
    [Algebra.FiniteType k A] :
    ∃ f : A, f ≠ 0 ∧ Algebra.Smooth k (Localization.Away f) := by
  let P := (⊥ : Ideal A)
  let L := Localization.AtPrime P
  let : IsFractionRing A L := by
    change IsLocalization (nonZeroDivisors A) L
    rw [← Ideal.primeCompl_bot]
    exact inferInstanceAs (IsLocalization P.primeCompl (Localization.AtPrime P))
  let : Field L := IsFractionRing.toField A
  let : Algebra.EssFiniteType A L :=
    Algebra.EssFiniteType.of_isLocalization L P.primeCompl
  let : Algebra.EssFiniteType k L := .comp k A L
  let : Algebra.IsSmoothAt k P := Algebra.FormallySmooth.of_perfectField (L := L)
  let : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, h, hf⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k P
  exact ⟨f, fun e => h (e ▸ Ideal.zero_mem P), hf⟩

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C]

omit [PerfectField k] in
theorem liftAt (f : A) [Algebra.Smooth k (Localization.Away f)] (g : A →ₐ[k] C)
    (hf : IsUnit (g f)) (q : B →ₐ[k] C) (hq : Function.Surjective q)
    (hn : IsNilpotent (RingHom.ker q)) :
    ∃ h : A →ₐ[k] B, ∀ x, q (h x) = g x := by
  let u : Localization.Away f →ₐ[k] C := IsLocalization.Away.liftAlgHom f hf
  let t := Algebra.FormallySmooth.liftOfSurjective u q hq hn
  refine ⟨t.comp (IsScalarTower.toAlgHom k A (Localization.Away f)), fun x => ?_⟩
  change q (t (algebraMap A (Localization.Away f) x)) = _
  rw [show ∀ y, q (t y) = u y from
    Algebra.FormallySmooth.liftOfSurjective_apply u q hq hn]
  exact IsLocalization.Away.lift_eq f (g := g.toRingHom) hf x

end WG
end

noncomputable section
namespace WY

abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

variable {k : Type} [Field k] {n : ℕ}

def diag (x : M k n) : Prop := ∀ i j, i ≠ j → x i j = 0
def T (G : Set (M k n)) (x : M k n) : Prop := x ∈ G ∧ diag x
abbrev Torus (G : Set (M k n)) := {x // T G x}
def normal (G : Set (M k n)) (x : M k n) : Prop :=
  x ∈ G ∧ (∀ t, T G t → T G (x * t * x⁻¹)) ∧ (∀ t, T G t → T G (x⁻¹ * t * x))
abbrev Norm (G : Set (M k n)) := {x // normal G x}
def raw (G : Set (M k n)) (x : Norm G) (t : Torus G) : M k n :=
  x.val * t.val * x.val⁻¹
def W (G : Set (M k n)) := Set.range (raw G)
def pt (w : Fin n → ℤ) (c : kˣ) : M k n :=
  Matrix.diagonal (fun i => ((c ^ w i : kˣ) : k))
def co (G : Set (M k n)) (w : Fin n → ℤ) : Prop := ∀ c : kˣ, pt w c ∈ G
abbrev Co (G : Set (M k n)) := {w // co G w}

structure GroupData (G : Set (M k n)) : Prop where
  one : (1 : M k n) ∈ G
  group : ∀ x ∈ G, IsUnit x ∧ x⁻¹ ∈ G ∧ ∀ y ∈ G, x * y ∈ G

variable {G : Set (M k n)}

theorem diag_eq {x : M k n} (hx : diag x) :
    x = Matrix.diagonal (fun i => x i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp
  · simp [he, hx i j he]

theorem diag_ext {x y : M k n} (hx : diag x) (hy : diag y)
    (he : ∀ i, x i i = y i i) : x = y :=
  (diag_eq hx).trans ((congrArg Matrix.diagonal (funext he)).trans (diag_eq hy).symm)

theorem pt_diag (w : Fin n → ℤ) (c : kˣ) : diag (pt w c) := by
  intro i j hij
  simp [pt, hij]

def coPt (w : Co G) (c : kˣ) : Torus G := ⟨pt w.val c, w.property c, pt_diag w.val c⟩

theorem GroupData.det (h : GroupData G) {x} (hx : x ∈ G) : IsUnit x.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (h.group _ hx).1

theorem GroupData.norm_inv (h : GroupData G) {x} (hx : normal G x) :
    normal G x⁻¹ := by
  unfold normal
  rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hx.1)]
  exact ⟨(h.group _ hx.1).2.1, hx.2.2, hx.2.1⟩

theorem GroupData.norm_mul (h : GroupData G) {x y}
    (hx : normal G x) (hy : normal G y) : normal G (x * y) := by
  refine ⟨(h.group _ hx.1).2.2 _ hy.1, fun t ht => ?_, fun t ht => ?_⟩
  · simpa only [Matrix.mul_inv_rev, mul_assoc] using hx.2.1 _ (hy.2.1 _ ht)
  · simpa only [Matrix.mul_inv_rev, mul_assoc] using hy.2.2 _ (hx.2.2 _ ht)

def onT (h : GroupData G) (x : Norm G) : Equiv.Perm (Torus G) where
  toFun t := ⟨raw G x t, x.property.2.1 _ t.property⟩
  invFun t := ⟨x.val⁻¹ * t.val * x.val, x.property.2.2 _ t.property⟩
  left_inv t := by
    apply Subtype.ext
    change x.val⁻¹ * (x.val * t.val * x.val⁻¹) * x.val = t.val
    rw [Matrix.mul_assoc x.val t.val, Matrix.nonsing_inv_mul_cancel_left _ _ (h.det x.property.1),
      Matrix.nonsing_inv_mul_cancel_right _ _ (h.det x.property.1)]
  right_inv t := by
    apply Subtype.ext
    change x.val * (x.val⁻¹ * t.val * x.val) * x.val⁻¹ = t.val
    rw [Matrix.mul_assoc x.val⁻¹ t.val, Matrix.mul_nonsing_inv_cancel_left _ _ (h.det x.property.1),
      Matrix.mul_nonsing_inv_cancel_right _ _ (h.det x.property.1)]

theorem onT_apply (h : GroupData G) (x : Norm G) (t : Torus G) :
    (onT h x t).val = x.val * t.val * x.val⁻¹ := rfl

def WG (h : GroupData G) : Subgroup (Equiv.Perm (Torus G)) where
  carrier := Set.range (onT h)
  one_mem' := by
    refine ⟨⟨1, h.one, fun t ht => by simpa, fun t ht => by simpa⟩, ?_⟩
    apply Equiv.ext
    intro t
    apply Subtype.ext
    rw [onT_apply]
    simp
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨⟨_, h.norm_mul x.property y.property⟩, ?_⟩
    apply Equiv.ext
    intro t
    apply Subtype.ext
    simp only [onT_apply, Equiv.Perm.mul_apply, Matrix.mul_inv_rev, mul_assoc]
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨_, h.norm_inv x.property⟩, ?_⟩
    apply Equiv.ext
    intro t
    apply Subtype.ext
    change x.val⁻¹ * t.val * x.val⁻¹⁻¹ = x.val⁻¹ * t.val * x.val
    rw [Matrix.nonsing_inv_nonsing_inv _ (h.det x.property.1)]

end WY
end

noncomputable section
namespace WG
open WY

abbrev IX (n : ℕ) := Fin n × Fin n
abbrev P (k : Type) [Field k] (n : ℕ) := MvPolynomial (IX n) k
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

def coords {R : Type} (x : M R n) (j : IX n) := x j.1 j.2
def ev (x : M B n) : P k n →ₐ[k] B := MvPolynomial.aeval (coords x)
def zero (G : Set (M k n)) (f : P k n) : Prop :=
  ∀ x ∈ G, MvPolynomial.eval (coords x) f = 0
def point (G : Set (M k n)) (x : M B n) : Prop :=
  ∀ f : P k n, zero G f → ev x f = 0

theorem ev_self (x : M k n) (f : P k n) :
    ev x f = MvPolynomial.eval (coords x) f := by
  rw [ev, MvPolynomial.aeval_eq_eval]

theorem rational_point {x : M k n} (hx : x ∈ G) : point G x := by
  intro f hf
  rw [ev_self]
  exact hf x hx

theorem ev_map (x : M B n) (q : B →ₐ[k] C) (f : P k n) :
    q (ev x f) = ev (x.map q) f := by
  have he : q.comp (ev x) = ev (k := k) (x.map q) := by
    ext i
    simp [ev, coords]
  exact DFunLike.congr_fun he f

theorem point_map {x : M B n} (hx : point G x) (q : B →ₐ[k] C) :
    point G (x.map q) := by
  intro f hf
  rw [← ev_map, hx f hf, map_zero]

def left (g : M k n) (j : IX n) : P k n :=
  ∑ i : Fin n, MvPolynomial.C (g j.1 i) * MvPolynomial.X (i,j.2)
def right (g : M k n) (j : IX n) : P k n :=
  ∑ i : Fin n, MvPolynomial.X (j.1,i) * MvPolynomial.C (g i j.2)

theorem left_eval (g : M k n) (x : M B n) (f : P k n) :
    ev x (MvPolynomial.bind₁ (left g) f) =
    ev (g.map (algebraMap k B) * x) f := by
  rw [ev, MvPolynomial.aeval_bind₁, ev]
  congr 2
  funext j
  simp [left, coords, Matrix.mul_apply]

theorem right_eval (g : M k n) (x : M B n) (f : P k n) :
    ev x (MvPolynomial.bind₁ (right g) f) =
    ev (x * g.map (algebraMap k B)) f := by
  rw [ev, MvPolynomial.aeval_bind₁, ev]
  congr 2
  funext j
  simp [right, coords, Matrix.mul_apply]

theorem left_zero (h : GroupData G) {g : M k n} (hg : g ∈ G)
    {f : P k n} (hf : zero G f) : zero G (MvPolynomial.bind₁ (left g) f) := by
  intro x hx
  rw [← ev_self, left_eval, ev_self]
  have e : g.map (algebraMap k k) = g := by ext; rfl
  rw [e]
  exact hf _ ((h.group _ hg).2.2 x hx)

theorem right_zero (h : GroupData G) {g : M k n} (hg : g ∈ G)
    {f : P k n} (hf : zero G f) : zero G (MvPolynomial.bind₁ (right g) f) := by
  intro x hx
  rw [← ev_self, right_eval, ev_self]
  have e : g.map (algebraMap k k) = g := by ext; rfl
  rw [e]
  exact hf _ ((h.group _ hx).2.2 g hg)

theorem point_left (h : GroupData G) {g : M k n} (hg : g ∈ G)
    {x : M B n} (hx : point G x) : point G (g.map (algebraMap k B) * x) := by
  intro f hf
  rw [← left_eval]
  exact hx _ (left_zero h hg hf)

theorem point_right (h : GroupData G) {g : M k n} (hg : g ∈ G)
    {x : M B n} (hx : point G x) : point G (x * g.map (algebraMap k B)) := by
  intro f hf
  rw [← right_eval]
  exact hx _ (right_zero h hg hf)

def I (G : Set (M k n)) : Ideal (P k n) :=
  MvPolynomial.vanishingIdeal k (coords '' G)

theorem mem_I {f : P k n} : f ∈ I G ↔ zero G f := by
  rw [I, MvPolynomial.mem_vanishingIdeal_iff]
  exact Set.forall_mem_image

theorem prime_I (h : GroupData G) (hi : ∀ f g : P k n, zero G (f*g) → zero G f ∨ zero G g) :
    (I G).IsPrime := by
  constructor
  · intro eq
    have h' : (1 : P k n) ∈ I G := eq.symm ▸ Submodule.mem_top
    have e := mem_I.mp h' _ h.one
    exact one_ne_zero ((map_one _).symm.trans e)
  · intro f g hfg
    rw [mem_I] at hfg
    rw [mem_I, mem_I]
    exact hi _ _ hfg

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

abbrev CoordRing (G : Set (M k n)) := P k n ⧸ I G

def pointAlg {x : M C n} (hx : point G x) : CoordRing G →ₐ[k] C :=
  Ideal.Quotient.liftₐ (I G) (ev x) (fun f hf => hx f (mem_I.mp hf))

theorem pointAlg_mk {x : M C n} (hx : point G x) (f : P k n) :
    pointAlg hx (Ideal.Quotient.mk (I G) f) = ev x f := rfl

def matrixOf (u : CoordRing G →ₐ[k] B) : M B n :=
  Matrix.of fun i j => u (Ideal.Quotient.mk (I G) (MvPolynomial.X (i,j)))

theorem matrixOf_point (u : CoordRing G →ₐ[k] B) : point G (matrixOf u) := by
  have e : ev (matrixOf u) = u.comp (Ideal.Quotient.mkₐ k (I G)) := by
    ext i
    rw [ev, MvPolynomial.aeval_X]
    rfl
  intro f hf
  rw [e, AlgHom.comp_apply]
  change u (Ideal.Quotient.mk (I G) f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_I.mpr hf), map_zero]

theorem smooth_lift_aux (f : P k n)
    [Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk (I G) f))]
    (q : B →ₐ[k] C) (hq : Function.Surjective q)
    (hn : IsNilpotent (RingHom.ker q))
    {x : M C n} (hx : point G x) (hf : IsUnit (ev x f)) :
    ∃ y : M B n, point G y ∧ y.map q = x := by
  obtain ⟨u,hu⟩ := liftAt (Ideal.Quotient.mk (I G) f) (pointAlg hx)
    (by rw [pointAlg_mk];exact hf) q hq hn
  refine ⟨matrixOf u,matrixOf_point u,?_⟩
  ext i j
  rw [Matrix.map_apply, matrixOf, Matrix.of_apply, hu, pointAlg_mk, ev, MvPolynomial.aeval_X]
  rfl

theorem map_base (a : M k n) (q : B →ₐ[k] C) :
    (a.map (algebraMap k B)).map q = a.map (algebraMap k C) := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, q.commutes]

theorem lift_identity [PerfectField k] (h : GroupData G)
    (hi : ∀ f g : P k n, zero G (f*g) → zero G f ∨ zero G g)
    (q : B →ₐ[k] C) (hq : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q))
    (ε : C →ₐ[k] k) (he : ∀ z : C, ε z ≠ 0 → IsUnit z)
    {x : M C n} (hx : point G x) (he1 : x.map ε = 1) :
    ∃ y : M B n, point G y ∧ y.map q = x := by
  have : (I G).IsPrime := prime_I h hi
  obtain ⟨d,hnot,hd⟩ := smooth_principal (k := k) (CoordRing G)
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective d
  have hf : ¬zero G f :=
    fun hf => hnot (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_I.mpr hf))
  unfold zero at hf
  push Not at hf
  obtain ⟨g,hg,hnz⟩ := hf
  have hu : IsUnit (ev (g.map (algebraMap k C) * x) f) := by
    apply he
    rw [ev_map, Matrix.map_mul, he1, mul_one, map_base, ev_self]
    exact hnz
  obtain ⟨y,hy,hqy⟩ := smooth_lift_aux f q hq hn (point_left h hg hx) hu
  refine ⟨(g⁻¹).map (algebraMap k B) * y, point_left h (h.group _ hg).2.1 hy, ?_⟩
  rw [Matrix.map_mul, map_base, hqy, ← Matrix.mul_assoc, ← Matrix.map_mul,
      Matrix.nonsing_inv_mul g (h.det hg), Matrix.map_one _ (map_zero _) (map_one _), one_mul]

end WG
end

noncomputable section
namespace WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem pt_zero (c : kˣ) : pt (0 : Fin n → ℤ) c = 1 := by
  simp [pt]

theorem pt_add (x y : Fin n → ℤ) (c : kˣ) :
    pt (x + y) c = pt x c * pt y c := by
  simp only [pt, Pi.add_apply, zpow_add, Units.val_mul, Matrix.diagonal_mul_diagonal]

theorem pt_zsmul (m : ℤ) (x : Fin n → ℤ) (c : kˣ) :
    pt (m • x) c = pt x (c ^ m) := by
  simp only [pt, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, zpow_mul]

theorem GroupData.co_zero (h : GroupData G) : co G 0 := by
  intro c
  rw [pt_zero]
  exact h.one

theorem GroupData.co_add (h : GroupData G) {x y : Fin n → ℤ}
    (hx : co G x) (hy : co G y) : co G (x+y) := by
  intro c
  rw [pt_add]
  exact (h.group _ (hx c)).2.2 _ (hy c)

theorem GroupData.co_zsmul (_h : GroupData G) (m : ℤ) {x : Fin n → ℤ}
    (hx : co G x) : co G (m • x) := by
  intro c
  rw [pt_zsmul]
  exact hx _

theorem GroupData.co_neg (h : GroupData G) {x : Fin n → ℤ} (hx : co G x) :
    co G (-x) := by
  simpa using h.co_zsmul (-1) hx

def coSubmodule (h : GroupData G) : Submodule ℤ (Fin n → ℤ) :=
  { carrier := {x | co G x}, zero_mem' := h.co_zero, add_mem' := h.co_add,
    smul_mem' := h.co_zsmul }

theorem coSubmodule_mem (h : GroupData G) {w : Fin n → ℤ} :
    w ∈ coSubmodule h ↔ co G w := Iff.rfl

theorem zpow_eq_ext [Infinite k] {a b : ℤ}
    (h : ∀ c : kˣ, ((c ^ a : kˣ) : k) = ((c ^ b : kˣ) : k)) : a = b := by
  classical
  by_contra hne
  have hz (c : kˣ) : c ^ (a - b) = 1 := by
    rw [zpow_sub, Units.ext (h c), mul_inv_cancel]
  let d := (a - b).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hu (c : kˣ) : c ^ d = 1 := by
    rw [← zpow_natCast]
    dsimp only [d]
    rw [Int.natCast_natAbs]
    rcases abs_choice (a - b) with he | he
    · rw [he, hz]
    · rw [he, zpow_neg, hz, inv_one]
  apply (Set.infinite_univ (α := k))
  refine ((Polynomial.nthRoots d (1 : k)).toFinset.finite_toSet.insert 0).subset ?_
  intro x _
  by_cases hx : x = 0
  · exact Or.inl hx
  refine Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr ?_))
  exact congrArg (fun c : kˣ => (c : k)) (hu (Units.mk0 x hx))

theorem coPt_ext [Infinite k] {w v : Co G}
    (h : ∀ c : kˣ, coPt w c = coPt v c) : w = v := by
  apply Subtype.ext
  funext i
  apply zpow_eq_ext (k := k)
  intro c
  have he := congrArg (fun t : Torus G => t.val i i) (h c)
  simpa only [coPt, pt, Matrix.diagonal_apply_eq] using he

end WY
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

theorem sq_ker {q : B →ₐ[k] C} (hq : RingHom.ker q ^ 2 = ⊥)
    {x y : B} (hx : q x = 0) (hy : q y = 0) : x*y = 0 := by
  have he : x*y ∈ RingHom.ker q * RingHom.ker q :=
    Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)
  rwa [← pow_two, hq, Ideal.mem_bot] at he

theorem affine_ev {q : B →ₐ[k] C} (hq : RingHom.ker q ^ 2 = ⊥)
    (x y : M B n) (he : y.map q = x.map q) (a : B) (f : P k n) :
    ev (x + a • (y-x)) f = ev x f + a * (ev y f - ev x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add f g hf hg => rw [map_add,hf,hg,map_add,map_add]; ring
  | mul_X f j hf =>
    have h₁ : q (ev y f - ev x f) = 0 := by
      rw [map_sub,ev_map,ev_map,he,sub_self]
    have h₂ : q (coords y j - coords x j) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg (fun m : M C n => m j.1 j.2) he)
    have hz := sq_ker hq h₁ h₂
    rw [map_mul,hf,map_mul,map_mul]
    simp only [ev,MvPolynomial.aeval_X]
    change (ev x f+a*(ev y f-ev x f)) * (coords x j + a * (coords y j - coords x j)) =
      ev x f * coords x j + a * (ev y f * coords y j - ev x f * coords x j)
    calc
      _ = ev x f * coords x j + a * (ev y f * coords y j - ev x f * coords x j) +
            (a^2-a)*((ev y f-ev x f)*(coords y j-coords x j)) := by ring
      _ = _ := by rw [hz,mul_zero,add_zero]

theorem affine_point {q : B →ₐ[k] C} (hq : RingHom.ker q ^ 2 = ⊥)
    {x y : M B n} (hx : point G x) (hy : point G y)
    (he : y.map q = x.map q) (a : B) : point G (x + a • (y-x)) := by
  intro f hf
  rw [affine_ev hq x y he, hx f hf, hy f hf, sub_self, mul_zero, add_zero]

def Ad (w : Fin n → ℤ) (c : kˣ) (x : M B n) : M B n :=
  (pt w c).map (algebraMap k B) * x * (pt (-w) c).map (algebraMap k B)

theorem Ad_apply (w : Fin n → ℤ) (c : kˣ) (x : M B n) (i j : Fin n) :
    Ad w c x i j = algebraMap k B ((c^(w i - w j) : kˣ) : k) * x i j := by
  simp only [Ad,pt,Pi.neg_apply,Matrix.diagonal_map (map_zero (algebraMap k B)),
    Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub, zpow_neg, Units.val_mul, map_mul]
  ring

theorem Ad_point (h : GroupData G) {w : Fin n → ℤ} (hw : co G w)
    (c : kˣ) {x : M B n} (hx : point G x) : point G (Ad w c x) :=
  point_right h (h.co_neg hw c) (point_left h (hw c) hx)

def block (w : Fin n → ℤ) (x : M B n) : Prop :=
  ∀ i j, w i ≠ w j → x i j = 0

def fixed (D : Set (Fin n → ℤ)) (x : M B n) : Prop :=
  ∀ w ∈ D, block w x

theorem Ad_fixed (q : B →ₐ[k] C) {w : Fin n → ℤ} (c : kˣ) (x : M B n)
    (hx : block w (x.map q)) : (Ad w c x).map q = x.map q := by
  ext i j
  rw [Matrix.map_apply, Ad_apply, map_mul, q.commutes]
  by_cases he : w i = w j
  · simp [he]
  · rw [show q (x i j) = 0 from hx i j he, mul_zero, hx i j he]

theorem lift_fixed [PerfectField k] [Infinite k] (h : GroupData G)
    (hi : ∀ f g : P k n, zero G (f*g) → zero G f ∨ zero G g)
    (q : B →ₐ[k] C) (hq : Function.Surjective q) (hn : RingHom.ker q ^ 2 = ⊥)
    (ε : C →ₐ[k] k) (he : ∀ z : C, ε z ≠ 0 → IsUnit z)
    {D : Set (Fin n → ℤ)} (hd : ∀ w ∈ D, co G w)
    {x : M C n} (hx : point G x) (he1 : x.map ε = 1) (hxd : fixed D x) :
    ∃ y : M B n, point G y ∧ y.map q = x ∧ fixed D y := by
  classical
  have step (s : Finset (IX n)) :
      ∃ y : M B n, point G y ∧ y.map q = x ∧
        ∀ j ∈ s, ∀ w ∈ D, w j.1 ≠ w j.2 → y j.1 j.2 = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y,hy,hyq⟩ := lift_identity h hi q hq ⟨2,hn⟩ ε he hx he1
      exact ⟨y,hy,hyq,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y,hy,hyq,hs⟩ := ih
      by_cases hall : ∀ w ∈ D, w j.1 = w j.2
      · refine ⟨y,hy,hyq,?_⟩
        intro i hi' w hw hne
        rcases Finset.mem_insert.mp hi' with rfl | hi'
        · exact (hne (hall w hw)).elim
        exact hs _ hi' w hw hne
      push Not at hall
      obtain ⟨w,hw,hne⟩ := hall
      have hc : ∃ c : kˣ, ((c ^ (w j.1 - w j.2) : kˣ) : k) ≠ 1 := by
        by_contra! ht
        exact hne (sub_eq_zero.mp (zpow_eq_ext (k := k) (b := 0) (fun c => by simp [ht])))
      obtain ⟨c,hc⟩ := hc
      let r : k := ((c ^ (w j.1 - w j.2) : kˣ) : k)
      let a := algebraMap k B (1-r)⁻¹
      have hr : a * (1 - algebraMap k B r) = 1 := by
        rw [← map_one (algebraMap k B), ← map_sub]
        exact (map_mul (algebraMap k B) ((1-r)⁻¹) (1-r)).symm.trans
          (congrArg (algebraMap k B) (inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hc))))
      have ha := Ad_fixed q c y (w := w) (by rw [hyq];exact hxd w hw)
      refine ⟨_, affine_point hn hy (Ad_point h (hd w hw) c hy) ha a, ?_, ?_⟩
      · ext i l
        simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
          Matrix.sub_apply,map_add,map_mul,map_sub]
        have e : q (Ad w c y i l) = q (y i l) :=
          congrArg (fun m : M C n => m i l) ha
        rw [e, sub_self, mul_zero, add_zero]
        exact congrArg (fun m : M C n => m i l) hyq
      · intro i hi' u hu hne'
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,Matrix.sub_apply,Ad_apply]
        rcases Finset.mem_insert.mp hi' with ei | hi'
        · subst i
          change y j.1 j.2 + a * (algebraMap k B r * y j.1 j.2 - y j.1 j.2) = 0
          calc
            _ = (1 - a * (1-algebraMap k B r)) * y j.1 j.2 := by ring
            _ = _ := by rw [hr,sub_self,zero_mul]
        · rw [hs _ hi' u hu hne',mul_zero,sub_self,mul_zero,add_zero]
  obtain ⟨y,hy,hq',hs⟩ := step Finset.univ
  exact ⟨y,hy,hq',fun w hw i j hne => hs (i,j) (Finset.mem_univ _) w hw hne⟩

end WG
end

noncomputable section
namespace WG
open Polynomial

variable (k : Type) [Field k]

def XI : Ideal k[X] := Ideal.span {X}
abbrev Jet (d : ℕ) := k[X] ⧸ (XI k ^ d)
def jet (d : ℕ) : k[X] →ₐ[k] Jet k d := Ideal.Quotient.mkₐ _ _
def cut {d m : ℕ} (h : m ≤ d) : Jet k d →ₐ[k] Jet k m :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h)
variable {k} {d m : ℕ}

theorem cut_jet (h : m ≤ d) (f : k[X]) : cut k h (jet k d f) = jet k m f := rfl
theorem jet_surj : Function.Surjective (jet k d) := Ideal.Quotient.mk_surjective
theorem cut_surj (h : m ≤ d) : Function.Surjective (cut k h) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right h)

theorem jet_zero (f : k[X]) : jet k d f = 0 ↔ X ^ d ∣ f := by
  change Ideal.Quotient.mk (XI k ^ d) f = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, XI, Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem cut_sq (h : 1 ≤ d) :
    RingHom.ker (cut k d.le_succ) ^ 2 = ⊥ := by
  change RingHom.ker (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (I := XI k) d.le_succ)) ^ 2 = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
  apply eq_bot_mono _ (Ideal.map_quotient_self _)
  exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega))

def eps (k : Type) [Field k] {d : ℕ} (h : 0 < d) : Jet k d →ₐ[k] k :=
  Ideal.Quotient.liftₐ (XI k ^ d) (aeval (0 : k)) (by
    intro f hf
    have hm : f ∈ XI k := by
      simpa only [pow_one] using (Ideal.pow_le_pow_right (I := XI k) h hf)
    obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp hm
    rw [hg,map_mul,aeval_X,zero_mul])

theorem eps_jet (h : 0 < d) (f : k[X]) : eps k h (jet k d f) = aeval (0 : k) f := rfl
theorem eps_cut (h : m ≤ d) (hm : 0 < m) (hd : 0 < d) (a : Jet k d) :
    eps k hm (cut k h a) = eps k hd a := by
  obtain ⟨f,rfl⟩ := jet_surj a
  rfl

theorem eps_unit (h : 0 < d) (x : Jet k d) (hx : eps k h x ≠ 0) : IsUnit x := by
  obtain ⟨f,rfl⟩ := jet_surj x
  rw [eps_jet] at hx
  let c := aeval (0 : k) f
  have hc : IsUnit (jet k d (C c)) :=
    ((isUnit_iff_ne_zero.mpr hx).map C).map (jet k d)
  have hnil : IsNilpotent (jet k d (f - C c)) := by
    refine ⟨d,?_⟩
    rw [← map_pow,jet_zero]
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff,coeff_sub,coeff_C_zero,sub_eq_zero]
    simp [c,coeff_zero_eq_eval_zero]
  have hu := hnil.isUnit_add_right_of_commute hc (Commute.all _ _)
  rwa [← map_add,sub_add_cancel] at hu

theorem jet_nth {m : ℕ} (x : Jet k (m+2)) (hx : x^m = 0) :
    cut k (show 2 ≤ m+2 by omega) x = 0 := by
  obtain ⟨f,rfl⟩ := jet_surj x
  rw [← map_pow,jet_zero] at hx
  rw [cut_jet,jet_zero]
  have h : X ∣ f := prime_X.dvd_of_dvd_pow ((dvd_pow_self X (by omega : m+2 ≠ 0)).trans hx)
  obtain ⟨g,rfl⟩ := h
  rw [mul_pow,pow_add] at hx
  have he := (mul_dvd_mul_iff_left (pow_ne_zero m (X_ne_zero (R := k)))).mp hx
  rw [pow_two]
  exact mul_dvd_mul_left _ (prime_X.dvd_of_dvd_pow ((dvd_pow_self X (by decide : 2 ≠ 0)).trans he))

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {D : Set (Fin n → ℤ)}

def line (x : M k n) : M k[X] n :=
  Matrix.of fun i j => C ((1 : M k n) i j) + C (x i j) * X
def firstJet (x : M k n) := (line x).map (jet k 2)

def lie (G : Set (M k n)) (x : M k n) :=
  ∀ f : P k n, zero G f →
    (MvPolynomial.eval₂ Polynomial.C (fun j : IX n =>
      Polynomial.C ((1 : M k n) j.1 j.2) + Polynomial.C (x j.1 j.2) * Polynomial.X) f).coeff 1 = 0

def closed (G : Set (M k n)) :=
  ∀ x : M k n, IsUnit x → point G x → x ∈ G

def irred (G : Set (M k n)) :=
  ∀ f g : P k n, zero G (f*g) → zero G f ∨ zero G g

theorem eps_first (x : M k n) :
    (firstJet x).map (eps k (show 0 < 2 by decide)) = 1 := by
  ext i j
  simp only [firstJet,line,Matrix.map_apply, Matrix.of_apply, eps_jet]
  simp

theorem fixed_first {x : M k n} (hx : fixed D x) : fixed D (firstJet x) := by
  intro w hw i j h
  have ne : i ≠ j := fun e => h (congrArg w e)
  simp [firstJet, line, hx w hw i j h, Matrix.one_apply_ne ne]

theorem lie_jet (h : (1 : M k n) ∈ G) (x : M k n) :
    lie G x ↔ point G (firstJet x) := by
  have h0 (f : P k n) (hf : zero G f) : (ev (line x) f).coeff 0 = 0 := by
    have he : (line x).map (aeval (0 : k)) = 1 := by
      ext i j
      simp [line]
    have e : aeval (0 : k) (ev (line x) f) = 0 := by
      rw [ev_map, he, ev_self]
      exact hf _ h
    simpa [coeff_zero_eq_eval_zero] using e
  constructor
  · intro hx f hf
    rw [firstJet, ← ev_map, jet_zero,X_pow_dvd_iff]
    intro i hi
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl|rfl
    · exact h0 f hf
    · exact hx _ hf
  · intro hx f hf
    have he := hx f hf
    rw [firstJet, ← ev_map, jet_zero,X_pow_dvd_iff] at he
    exact he 1 (by decide)

def short {d : ℕ} (h : 2 ≤ d) (x : M (Jet k d) n) := x.map (cut k h)

theorem pts_arbitrary [PerfectField k] [Infinite k] (h : GroupData G) (hi : irred G)
    (hd : ∀ w ∈ D, co G w) (x : M k n) (hl : lie G x) (hfx : fixed D x) (a : ℕ) :
    ∃ y : M (Jet k (a+2)) n, point G y ∧ fixed D y ∧
      short (show 2 ≤ a+2 by omega) y = firstJet x ∧
      y.map (eps k (show 0 < a+2 by omega)) = 1 := by
  induction a with
  | zero =>
    refine ⟨firstJet x, (lie_jet h.one x).mp hl,fixed_first hfx,?_,eps_first x⟩
    ext i j
    exact cut_jet (show 2 ≤ 0+2 by omega) (line x i j)
  | succ a ih =>
    obtain ⟨y,hy,hyf,hys,hye⟩ := ih
    let q := cut k (a+2).le_succ
    obtain ⟨z,hz,hzq,hzf⟩ := lift_fixed h hi q (cut_surj _) (cut_sq (by omega))
      _ (eps_unit _) hd hy hye hyf
    refine ⟨z,hz,hzf,?_,?_⟩
    · rw [← hys, ← hzq]
      ext i j
      change cut k (show 2 ≤ a+2+1 by omega) (z i j) =
        cut k (show 2 ≤ a+2 by omega) (q (z i j))
      obtain ⟨f,e⟩ := jet_surj (z i j)
      rw [← e]
      rfl
    · rw [← hye, ← hzq]
      ext i j
      exact (eps_cut (a+2).le_succ (by omega) (by omega) (z i j)).symm

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {D : Set (Fin n → ℤ)}

def detPoly (k : Type) [Field k] (n : ℕ) : P k n :=
  (Matrix.of fun i j : Fin n => (MvPolynomial.X (i,j) : P k n)).det

theorem ev_detPoly {B : Type} [CommRing B] [Algebra k B] (x : M B n) :
    ev x (detPoly k n) = x.det := by
  rw [detPoly,AlgHom.map_det]
  congr 1
  ext i j
  change ev x (MvPolynomial.X (i,j)) = _
  rw [ev,MvPolynomial.aeval_X]
  rfl

def fixedIdeal (G : Set (M k n)) (D : Set (Fin n → ℤ)) : Ideal (P k n) :=
  ⨅ (d : ℕ) (y : M (Jet k d) n) (_ : point G y) (_ : fixed D y), RingHom.ker (ev (k:=k) y)

theorem mem_fixedIdeal {f : P k n} :
    f ∈ fixedIdeal G D ↔
    ∀ d (y : M (Jet k d) n), point G y → fixed D y → ev y f = 0 := by
  simp only [fixedIdeal, Ideal.mem_iInf, RingHom.mem_ker]

def fixedGroup (G : Set (M k n)) (D : Set (Fin n → ℤ)) :=
  {x | x ∈ G ∧ fixed D x}

theorem fixed_radical [IsAlgClosed k] (hc : closed G) {f : P k n}
    (hf : zero (fixedGroup G D) f) :
    detPoly k n * f ∈ (fixedIdeal G D).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K:=k), MvPolynomial.mem_vanishingIdeal_iff]
  intro t ht
  let x : M k n := Matrix.of fun i j => t (i,j)
  have to_zero (g : P k n) (hg : g ∈ fixedIdeal G D) : ev x g = 0 := ht g hg
  have hx : point G x := by
    intro g hg
    exact to_zero g (mem_fixedIdeal.mpr fun _ _ hp _ => hp g hg)
  have hd : fixed D x := by
    intro w hw i j hne
    have hm : MvPolynomial.X (i,j) ∈ fixedIdeal G D := by
      rw [mem_fixedIdeal]
      intro d y _ hy
      rw [ev, MvPolynomial.aeval_X]
      exact hy w hw i j hne
    have h := to_zero _ hm
    rw [ev, MvPolynomial.aeval_X] at h
    exact h
  change ev x (detPoly k n * f) = 0
  rw [map_mul,ev_detPoly]
  by_cases hu : x.det = 0
  · rw [hu, zero_mul]
  · have hg := hc x ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)) hx
    rw [ev_self, hf x ⟨hg,hd⟩, mul_zero]

theorem lie_fixed [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hd : ∀ w ∈ D, co G w) {x : M k n} (hl : lie G x) (hfx : fixed D x) :
    lie (fixedGroup G D) x := by
  have h1 : (1 : M k n) ∈ fixedGroup G D := by
    refine ⟨h.one,?_⟩
    intro w _ i j hne
    exact Matrix.one_apply_ne (fun e => hne (congrArg w e))
  rw [lie_jet h1]
  intro f hf
  obtain ⟨a,ha⟩ := fixed_radical hc hf
  obtain ⟨y,hy,hyf,hys,_⟩ := pts_arbitrary h hi hd x hl hfx a
  have hz := mem_fixedIdeal.mp ha (a+2) y hy hyf
  rw [map_pow] at hz
  have e := jet_nth _ hz
  rw [ev_map] at e
  change ev (short _ y) _ = 0 at e
  rw [hys,map_mul,ev_detPoly] at e
  have hu : IsUnit (firstJet x).det := by
    apply eps_unit (show 0 < 2 by decide)
    rw [AlgHom.map_det]
    change ((firstJet x).map (eps k (show 0 < 2 by decide))).det ≠ 0
    rw [eps_first,Matrix.det_one]
    exact one_ne_zero
  exact hu.mul_right_eq_zero.mp e

theorem lie_levi [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    {w : Fin n → ℤ} (hw : co G w) {x : M k n} (hl : lie G x) (hb : block w x) :
    lie {g | g ∈ G ∧ block w g} x := by
  have e : {g | g ∈ G ∧ block w g} = fixedGroup G {w} := by
    ext g
    simp only [fixedGroup,Set.mem_ofPred_eq,fixed, Set.mem_singleton_iff, forall_eq]
  rw [e]
  exact lie_fixed h hi hc (by simpa) hl (by simpa [fixed])

end WG
end

noncomputable section
namespace WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def wgEquiv (h : GroupData G) : ↥(WG h) ≃ ↥(W G) := by
  let f : ↥(WG h) → ↥(W G) := fun σ => ⟨fun t => (σ.val t).val, by
    obtain ⟨x, hx⟩ := σ.property
    exact ⟨x, by rw [← hx]; rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro σ τ he
    exact Subtype.ext (Equiv.ext fun t => Subtype.ext (congrFun (congrArg Subtype.val he) t))
  · rintro ⟨_, x, rfl⟩
    exact ⟨⟨onT h x, x, rfl⟩, rfl⟩

theorem wg_card (h : GroupData G) : Nat.card ↥(WG h) = Nat.card ↥(W G) :=
  Nat.card_congr (wgEquiv h)

theorem nz_perm (x : M k n) (hx : IsUnit x.det) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, x i (π i) ≠ 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), (∏ i, x (σ i) i) ≠ 0 := by
    by_contra! h
    apply hx.ne_zero
    rw [Matrix.det_apply]
    exact Finset.sum_eq_zero fun σ _ => by rw [h σ, smul_zero]
  refine ⟨σ.symm, fun i => ?_⟩
  simpa only [Equiv.apply_symm_apply] using
    (Finset.prod_ne_zero_iff.mp hσ (σ.symm i) (Finset.mem_univ _))

theorem normal_entry (h : GroupData G) (x : Norm G) (t : Torus G) {i j : Fin n}
    (hx : x.val i j ≠ 0) : (onT h x t).val i i = t.val j j := by
  let u := onT h x t
  have he : u.val * x.val = x.val * t.val :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (h.det x.property.1)
  have h₁ : (u.val * x.val) i j = u.val i i * x.val i j :=
    (congrArg (fun a : M k n => (a * x.val) i j) (diag_eq u.property.2)).trans
      (Matrix.diagonal_mul _ _ _ _)
  have h₂ : (x.val * t.val) i j = x.val i j * t.val j j :=
    (congrArg (fun a : M k n => (x.val * a) i j) (diag_eq t.property.2)).trans
      (Matrix.mul_diagonal _ _ _ _)
  apply mul_right_cancel₀ hx
  change u.val i i * x.val i j = t.val j j * x.val i j
  rw [← h₁, he, h₂, mul_comm]

variable {h : GroupData G}

theorem wg_perm (σ : ↥(WG h)) :
    ∃ π : Equiv.Perm (Fin n), ∀ (t : Torus G) (i : Fin n),
      (σ.val t).val i i = t.val (π i) (π i) := by
  obtain ⟨x, hx⟩ := σ.property
  obtain ⟨π, hπ⟩ := nz_perm x.val (h.det x.property.1)
  refine ⟨π, fun t i => ?_⟩
  rw [← hx]
  exact normal_entry h x t (hπ i)

def wt (G : Set (M k n)) (i : Fin n) (t : Torus G) := t.val i i
abbrev Weights (G : Set (M k n)) := ↥(Set.range (wt G))

def moveWt (σ : ↥(WG h)) (w : Weights G) : Weights G :=
  ⟨fun t => w.val (σ.val t), by
    obtain ⟨π, hπ⟩ := wg_perm σ
    obtain ⟨i, hi⟩ := w.property
    refine ⟨π i, ?_⟩
    rw [← hi]
    exact funext (fun t => (hπ t i).symm)⟩

def wtPerm (h : GroupData G) : ↥(WG h) →* Equiv.Perm (Weights G) where
  toFun σ := {
    toFun := moveWt σ⁻¹
    invFun := moveWt σ
    left_inv := by
      intro w
      apply Subtype.ext
      funext t
      change w.val (σ.val.symm (σ.val t)) = w.val t
      rw [Equiv.symm_apply_apply]
    right_inv := by
      intro w
      apply Subtype.ext
      funext t
      change w.val (σ.val (σ.val.symm t)) = w.val t
      rw [Equiv.apply_symm_apply] }
  map_one' := by
    apply Equiv.ext
    intro w
    exact Subtype.ext rfl
  map_mul' := by
    intro σ τ
    apply Equiv.ext
    intro w
    exact Subtype.ext rfl

theorem wtPerm_injective (h : GroupData G) : Function.Injective (wtPerm h) := by
  intro σ τ he
  apply inv_injective
  apply Subtype.ext
  apply Equiv.ext
  intro t
  apply Subtype.ext
  apply diag_ext ((σ⁻¹).val t).property.2 ((τ⁻¹).val t).property.2
  intro i
  let w : Weights G := ⟨wt G i, i, rfl⟩
  exact congrArg (fun π : Equiv.Perm (Weights G) => (π w).val t) he

theorem wg_finite (h : GroupData G) : Finite ↥(WG h) := by
  classical
  exact Finite.of_injective _ (wtPerm_injective h)

theorem w_finite (h : GroupData G) : (W G).Finite := by
  have := wg_finite h
  exact Set.finite_coe_iff.mp (Finite.of_surjective _ (wgEquiv h).surjective)

theorem w_card_dvd (h : GroupData G) :
    Nat.card ↥(W G) ∣ (Nat.card (Weights G)).factorial := by
  classical
  rw [← wg_card h]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm] using
    Subgroup.card_dvd_of_injective _ (wtPerm_injective h)

theorem w_card_dvd_factorial (h : GroupData G) : Nat.card ↥(W G) ∣ n.factorial := by
  classical
  apply (w_card_dvd h).trans
  apply Nat.factorial_dvd_factorial
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using Fintype.card_range_le (wt G)

theorem w_not_dvd_of_lt (h : GroupData G) {p : ℕ} (hp : p.Prime) (hlt : n < p) :
    ¬ p ∣ Nat.card ↥(W G) := fun hd =>
  (not_le.mpr hlt) (hp.dvd_factorial.mp (hd.trans (w_card_dvd_factorial h)))

end WY
end

noncomputable section
namespace WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

def coord (σ : ↥(WG h)) : Equiv.Perm (Fin n) := Classical.choose (wg_perm σ)

theorem coord_spec (σ : ↥(WG h)) (t : Torus G) (i : Fin n) :
    (σ.val t).val i i = t.val (coord σ i) (coord σ i) :=
  Classical.choose_spec (wg_perm σ) t i

theorem coord_pt (σ : ↥(WG h)) (w : Co G) (c : kˣ) :
    (σ.val (coPt w c)).val = pt (fun i => w.val (coord σ i)) c := by
  apply diag_ext (σ.val (coPt w c)).property.2 (pt_diag _ _)
  intro i
  rw [coord_spec]
  simp only [coPt, pt, Matrix.diagonal_apply_eq]

def act (σ : ↥(WG h)) (w : Co G) : Co G :=
  ⟨fun i => w.val (coord σ i), fun c => (coord_pt σ w c) ▸ (σ.val (coPt w c)).property.1⟩

theorem act_apply (σ : ↥(WG h)) (w : Co G) (i : Fin n) :
    (act σ w).val i = w.val (coord σ i) := rfl

theorem act_coPt (σ : ↥(WG h)) (w : Co G) (c : kˣ) :
    σ.val (coPt w c) = coPt (act σ w) c := Subtype.ext (coord_pt σ w c)

theorem act_one [Infinite k] (w : Co G) : act (1 : ↥(WG h)) w = w := by
  apply coPt_ext
  intro c
  rw [← act_coPt]
  rfl

theorem act_mul [Infinite k] (σ τ : ↥(WG h)) (w : Co G) :
    act (σ * τ) w = act σ (act τ w) := by
  apply coPt_ext
  intro c
  rw [← act_coPt, ← act_coPt, ← act_coPt]
  rfl

def actLinear (σ : ↥(WG h)) : coSubmodule h →ₗ[ℤ] coSubmodule h where
  toFun := fun w => act σ w
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable (H : Subgroup ↥(WG h))

theorem subgroup_card_dvd : Nat.card H ∣ Nat.card ↥(W G) := by
  rw [← wg_card h]
  exact H.card_subgroup_dvd_card

theorem subgroup_card_ne_zero {p : ℕ} [CharP k p] (hp : ¬ p ∣ Nat.card ↥(W G)) :
    (Nat.card H : k) ≠ 0 := by
  intro hc
  exact hp (((CharP.cast_eq_zero_iff k p (Nat.card H)).mp hc).trans (subgroup_card_dvd H))

variable [Fintype H]

def avg (w : Co G) : Co G :=
  ⟨∑ σ : H, (act σ.val w).val,
    (coSubmodule h).sum_mem fun σ _ => (act σ.val w).property⟩

theorem avg_apply (w : Co G) (i : Fin n) :
    (avg H w).val i = ∑ σ : H, w.val (coord σ.val i) := by
  change (∑ σ : H, (act σ.val w).val) i = _
  rw [Finset.sum_apply]
  rfl

theorem avg_fixed [Infinite k] (w : Co G) (σ : H) :
    act σ.val (avg H w) = avg H w := by
  apply Subtype.ext
  funext i
  rw [act_apply, avg_apply, avg_apply]
  calc
    _ = ∑ τ : H, (act (σ * τ).val w).val i := by
      apply Finset.sum_congr rfl
      intro τ _
      change (act σ.val (act τ.val w)).val i = (act (σ.val * τ.val) w).val i
      rw [act_mul]
    _ = _ := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : H => w.val (coord τ.val i))

theorem avg_cast (w : Co G) (i : Fin n) :
    ((avg H w).val i : k) = ∑ σ : H, (w.val (coord σ.val i) : k) := by
  rw [avg_apply, Int.cast_sum]

theorem avg_cast_fixed (w : Co G)
    (hw : ∀ σ : H, ∀ i, ((act σ.val w).val i : k) = (w.val i : k)) (i : Fin n) :
    ((avg H w).val i : k) = (Nat.card H : k) * (w.val i : k) := by
  rw [avg_cast]
  change (∑ σ : H, ((act σ.val w).val i : k)) = _
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end WY
end

noncomputable section
namespace WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

def coVec (w : Co G) (i : Fin n) : k := (w.val i : k)

def fieldAct (σ : ↥(WG h)) : (Fin n → k) →ₗ[k] (Fin n → k) where
  toFun x i := x (coord σ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fieldAct_apply (σ : ↥(WG h)) (x : Fin n → k) (i : Fin n) :
    fieldAct σ x i = x (coord σ i) := rfl

variable (H : Subgroup ↥(WG h))

theorem fieldAct_sum [Fintype H] (w : Co G) :
    (∑ σ : H, fieldAct σ.val) (coVec w) = coVec (avg H w) := by
  funext i
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact (avg_cast H w i).symm

theorem span_fixed [Infinite k] {p : ℕ} [CharP k p] (hp : ¬ p ∣ Nat.card ↥(W G))
    (x : Fin n → k) (hx : x ∈ Submodule.span k (Set.range (coVec (G := G))))
    (hfx : ∀ σ : H, ∀ i, x (coord σ.val i) = x i) :
    x ∈ Submodule.span k (coVec '' {w : Co G | ∀ σ : H, act σ.val w = w}) := by
  classical
  have := wg_finite h
  let _ := Fintype.ofFinite H
  let R := ∑ σ : H, fieldAct σ.val
  let U := Submodule.span k (coVec '' {w : Co G | ∀ σ : H, act σ.val w = w})
  have hle : Submodule.span k (Set.range (coVec (G := G))) ≤ U.comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change (∑ σ : H, fieldAct σ.val) (coVec w) ∈ U
    rw [fieldAct_sum]
    exact Submodule.subset_span ⟨avg H w, avg_fixed H w, rfl⟩
  have hact (σ : H) : fieldAct σ.val x = x := funext (hfx σ)
  have he : R x = (Nat.card H : k) • x := by
    simp only [R, LinearMap.sum_apply, hact, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  have hu : R x ∈ U := hle hx
  rw [he] at hu
  exact (U.smul_mem_iff (subgroup_card_ne_zero H hp)).mp hu

end WY
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {D : Set (Fin n → ℤ)}

theorem lie_mono {H : Set (M k n)} (h : H ⊆ G) {x : M k n} (hx : lie H x) : lie G x :=
  fun f hf => hx f (fun y hy => hf y (h hy))

theorem lie_zero_coord {x : M k n} (hx : lie G x) {i j : Fin n}
    (hz : ∀ g ∈ G, g i j = 0) : x i j = 0 := by
  have hm : zero G (MvPolynomial.X (i,j)) := by
    intro g hg
    rw [MvPolynomial.eval_X]
    exact hz g hg
  have e := hx _ hm
  simpa using e

theorem lie_fixed_iff [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hd : ∀ w ∈ D, co G w) (x : M k n) :
    lie (fixedGroup G D) x ↔ lie G x ∧ fixed D x := by
  constructor
  · intro hl
    exact ⟨lie_mono (H:=fixedGroup G D) (G:=G) (fun _ a => a.1) hl,fun w hw i j he =>
      lie_zero_coord hl (fun _ a => a.2 w hw i j he)⟩
  · exact fun a => lie_fixed h hi hc hd a.1 a.2

def torusParam (G : Set (M k n)) :=
  ∀ t, T G t → ∃ (r : ℕ) (a : Fin r → kˣ) (w : Fin r → Fin n → ℤ),
    (∀ j, co G (w j)) ∧ ∀ i, t i i = ∏ j, ((a j ^ w j i : kˣ) : k)

def maxT (G : Set (M k n)) :=
  ∀ g ∈ G, (∀ t, T G t → Commute g t) → T G g

theorem fixed_co_iff_diag (ht : torusParam G) (hm : maxT G) {g : M k n} (hg : g ∈ G) :
    fixed {w | co G w} g ↔ diag g := by
  constructor
  · intro h
    apply (show (∀ t, T G t → Commute g t) → diag g from fun x => (hm g hg x).2)
    intro t ht'
    obtain ⟨r,a,w,hw,he⟩ := ht t ht'
    show g * t = t * g
    rw [diag_eq ht'.2]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hx : g i j = 0
    · rw [hx,zero_mul,mul_zero]
    have hw' (l : Fin r) : w l i = w l j :=
      Classical.byContradiction fun hn => hx (h (w l) (hw l) i j hn)
    have he' : t i i = t j j := by simp only [he,hw']
    rw [he',mul_comm]
  · exact fun h w _ i j he => h i j (fun e => he (congrArg w e))

theorem lie_T_iff [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (x : M k n) :
    lie {g | T G g} x ↔ lie G x ∧ diag x := by
  constructor
  · intro hx
    exact ⟨lie_mono (H:={g | T G g}) (G:=G) (fun _ a => a.1) hx,fun i j he =>
      lie_zero_coord hx (fun _ a => a.2 i j he)⟩
  · intro hx
    exact lie_mono (G := {g | T G g}) (H := fixedGroup G {w | co G w})
      (fun _ a => ⟨a.1,(fixed_co_iff_diag ht hm a.1).mp a.2⟩)
      (lie_fixed h hi hc (fun _ hw => hw) hx.1
        (fun w _ i j he => hx.2 i j (fun e => he (congrArg w e))))

theorem central_lie_diag [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hx : lie G x)
    (hfx : fixed {w | co G w} x) : diag x := by
  exact ((lie_T_iff h hi hc ht hm x).mp
    (lie_mono (G := {g | T G g}) (H := fixedGroup G {w | co G w})
      (fun _ a => ⟨a.1,(fixed_co_iff_diag ht hm a.1).mp a.2⟩)
      (lie_fixed h hi hc (fun _ hw => hw) hx hfx))).2

end WG
end

noncomputable section
namespace WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

theorem combine_avoids (w u : Fin n → ℤ) :
    ∃ t : ℤ, ∀ i j, (w + t • u) i = (w + t • u) j → w i = w j ∧ u i = u j := by
  let B (p : Fin n × Fin n) := {t : ℤ | u p.1 ≠ u p.2 ∧
    w p.1 + t * u p.1 = w p.2 + t * u p.2}
  have hfin (p) : (B p).Finite := by
    apply Set.Subsingleton.finite
    intro t ht s hs
    apply mul_right_cancel₀ (sub_ne_zero.mpr ht.1)
    rw [mul_sub, mul_sub]
    linarith only [ht.2, hs.2]
  obtain ⟨t, ht⟩ := (Set.finite_iUnion hfin).exists_notMem
  refine ⟨t, fun i j he => ?_⟩
  change w i + t * u i = w j + t * u j at he
  have hu : u i = u j := by
    by_contra hn
    exact ht (Set.mem_iUnion.mpr ⟨(i, j), hn, he⟩)
  rw [hu] at he
  exact ⟨add_right_cancel he, hu⟩

variable (H : Subgroup ↥(WG h))

theorem fixed_separator_only :
    ∃ w : Co G, (∀ σ : H, act σ.val w = w) ∧
      ∀ i j, w.val i = w.val j ↔
        ∀ u : Co G, (∀ σ : H, act σ.val u = u) → u.val i = u.val j := by
  have aux (s : Finset (Fin n × Fin n)) :
      ∃ w : Co G, (∀ σ : H, act σ.val w = w) ∧
        ∀ p ∈ s, w.val p.1 = w.val p.2 →
          ∀ u : Co G, (∀ σ : H, act σ.val u = u) → u.val p.1 = u.val p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨0, h.co_zero⟩, fun _ => Subtype.ext rfl, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨w, hw, hs⟩ := ih
      by_cases hp : ∀ u : Co G, (∀ σ : H, act σ.val u = u) → u.val p.1 = u.val p.2
      · refine ⟨w, hw, fun q hq he => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp
        · exact hs q hq he
      push Not at hp
      obtain ⟨u, hu, hne⟩ := hp
      obtain ⟨t, ht⟩ := combine_avoids w.val u.val
      let z : Co G := ⟨w.val + t • u.val, h.co_add w.property (h.co_zsmul t u.property)⟩
      refine ⟨z, fun σ => ?_, fun q hq he => ?_⟩
      · apply Subtype.ext
        change (act σ.val w).val + t • (act σ.val u).val = w.val + t • u.val
        rw [hw, hu]
      · obtain ⟨he₁, he₂⟩ := ht q.1 q.2 he
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (hne he₂).elim
        · exact hs q hq he₁
  obtain ⟨w, hw, hs⟩ := aux Finset.univ
  exact ⟨w, hw, fun i j => ⟨hs (i, j) (Finset.mem_univ _), fun hn => hn w hw⟩⟩

theorem fixed_separator [Infinite k] {p : ℕ} [CharP k p] (hp : ¬ p ∣ Nat.card ↥(W G))
    (x : Fin n → k) (hx : x ∈ Submodule.span k (Set.range (coVec (G := G))))
    (hfx : ∀ σ : H, ∀ i, x (coord σ.val i) = x i) :
    ∃ w : Co G, (∀ σ : H, act σ.val w = w) ∧
      (∀ i j, x i ≠ x j → w.val i ≠ w.val j) ∧
      ∀ i j, w.val i = w.val j ↔
        ∀ u : Co G, (∀ σ : H, act σ.val u = u) → u.val i = u.val j := by
  obtain ⟨w, hw, hs⟩ := fixed_separator_only H
  refine ⟨w, hw, fun i j hne he => hne ?_, hs⟩
  have hx' := span_fixed H hp x hx hfx
  clear hne hfx hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    exact congrArg (fun a : ℤ => (a : k)) ((hs i j).mp he u hu)
  | zero => rfl
  | add a b _ _ ha hb => exact congrArg₂ (· + ·) ha hb
  | smul c a _ ha => exact congrArg (fun v : k => c * v) ha

end WY
end

noncomputable section
namespace WN

open MvPolynomial

variable {ι E A : Type} [Field E]

/-- Coefficient of the first-order change of f at x in the direction v. -/
def first (x v : ι → E) (f : MvPolynomial ι E) : E :=
  (eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) f).coeff 1

theorem first_mul_X (x v : ι → E) (f : MvPolynomial ι E) (i : ι) :
    first x v (f * X i) = first x v f * x i + eval x f * v i := by
  have h0 (p : MvPolynomial ι E) :
      (eval₂ Polynomial.C (fun j => Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X)
        p).coeff 0 = eval x p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [eval₂_add, Polynomial.coeff_add, hp, hq, map_add]
    | mul_X p j hp =>
      rw [eval₂_mul, eval₂_X, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_zero, add_zero, hp, map_mul, eval_X]
  unfold first
  rw [eval₂_mul, eval₂_X, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C]
  rw [show 1 = 0 + 1 from rfl, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, h0]

variable [CommRing A] [Algebra E A]

theorem cancel_differences (x : ι → E) (y : ι → A) (s : A)
    (hs : ∀ i, s * (y i - algebraMap E A (x i)) = 0) (f : MvPolynomial ι E) :
    s * aeval y f = s * algebraMap E A (eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eval_C]
  | add f g hf hg => rw [map_add, map_add, map_add, mul_add, mul_add, hf, hg]
  | mul_X f i hf =>
    have hi := hs i
    rw [mul_sub, sub_eq_zero] at hi
    rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ← mul_assoc, hf, mul_right_comm, hi,
      mul_right_comm, mul_assoc]

/-- A common multiplier killing all second-order terms turns a finite
difference into the tangent equation, after a linear functional. -/
theorem first_eq_difference (x : ι → E) (y : ι → A) (t : A)
    (ht : ∀ i j, t * (y i - algebraMap E A (x i)) * (y j - algebraMap E A (x j)) = 0)
    (L : A →ₗ[E] E) (f : MvPolynomial ι E) :
    first x (fun i => L (t * (y i - algebraMap E A (x i)))) f =
      L (t * (aeval y f - algebraMap E A (eval x f))) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [first]
  | add f g hf hg =>
    have h (v : ι → E) : first x v (f+g) = first x v f + first x v g := by
      rw [first, first, first, eval₂_add, Polynomial.coeff_add]
    rw [h, hf, hg, ← map_add, ← mul_add, map_add (aeval y), map_add (eval x),
      map_add (algebraMap E A), add_sub_add_comm]
  | mul_X f i hf =>
    have he := cancel_differences x y _ (ht i) f
    have h : t * (aeval y f * y i - algebraMap E A (eval x f) * algebraMap E A (x i)) =
        x i • (t * (aeval y f - algebraMap E A (eval x f))) +
        eval x f • (t * (y i - algebraMap E A (x i))) := by
      calc
        _ = algebraMap E A (x i) * (t * (aeval y f - algebraMap E A (eval x f))) +
            t * (y i - algebraMap E A (x i)) * aeval y f := by ring
        _ = _ := by rw [he, Algebra.smul_def, Algebra.smul_def, mul_comm _ (algebraMap E A (eval x f))]
    rw [first_mul_X, hf, map_mul (aeval y), map_mul (eval x), map_mul (algebraMap E A),
      aeval_X, eval_X, h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm _ (x i)]

end WN
end

noncomputable section
namespace WG

open WY

variable {k : Type} [Field k] {n : ℕ}

def genericMatrix (k : Type) [Field k] (n : ℕ) : M (P k n) n :=
  Matrix.of fun i j => MvPolynomial.X (i,j)

theorem generic_eval {B : Type} [CommRing B] [Algebra k B] (x : M B n) :
    (ev (k := k) x).mapMatrix (genericMatrix k n) = x := by
  ext i j
  exact MvPolynomial.aeval_X (coords x) (i,j)

/-- Clear a power of the determinant in an equation evaluated on the inverse. -/
theorem clear_inv (f : P k n) :
    ∃ (d : ℕ) (q : P k n), ∀ (B : Type) [CommRing B] [Algebra k B] (x : M B n),
      IsUnit x.det → ev x q = x.det ^ d * ev x⁻¹ f := by
  let Y := genericMatrix k n
  have hdet {B : Type} [CommRing B] [Algebra k B] (x : M B n) :
      ev x Y.det = x.det := by
    rw [AlgHom.map_det, generic_eval]
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    intro B _ _ x hx
    simp only [ev, MvPolynomial.aeval_C, pow_zero, one_mul]
  | add f g hf hg =>
    obtain ⟨d,q,hq⟩ := hf
    obtain ⟨m,r,hr⟩ := hg
    refine ⟨d+m, Y.det^m * q + Y.det^d * r, ?_⟩
    intro B _ _ x hx
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hdet, hq _ x hx, hr _ x hx,
      pow_add, map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨d,q,hq⟩ := hf
    refine ⟨d+1, q * Y.adjugate i.1 i.2, ?_⟩
    intro B _ _ x hx
    have hadj : x.adjugate = x.det • x⁻¹ := by
      rw [x.nonsing_inv_apply hx, smul_smul, mul_comm, hx.val_inv_mul, one_smul]
    have hij : ev x (Y.adjugate i.1 i.2) = x.det * (x⁻¹ i.1 i.2) := by
      change (ev x).mapMatrix Y.adjugate i.1 i.2 = _
      rw [AlgHom.map_adjugate, generic_eval, hadj, Matrix.smul_apply, smul_eq_mul]
    have hx' : ev (k := k) x⁻¹ (MvPolynomial.X i) = x⁻¹ i.1 i.2 :=
      MvPolynomial.aeval_X (coords x⁻¹) i
    rw [map_mul, hq _ x hx, hij, map_mul, hx', pow_succ]
    ring

theorem point_inv {B : Type} [CommRing B] [Algebra k B] {G : Set (M k n)}
    (h : GroupData G) {x : M B n} (hx : point G x) (hu : IsUnit x) :
    point G x⁻¹ := by
  intro f hf
  obtain ⟨d,q,hq⟩ := clear_inv f
  have hzero : zero G q := by
    intro g hg
    rw [← ev_self, hq _ g (h.det hg), ev_self, hf _ (h.group _ hg).2.1, mul_zero]
  have hd := (Matrix.isUnit_iff_isUnit_det x).mp hu
  have he := hx _ hzero
  rw [hq _ x hd] at he
  exact (hd.pow d).mul_right_eq_zero.mp he

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {B : Type} [CommRing B] [Algebra k B]

def shift (v : Fin n → k) (a : B) (y : M B n) : M B n :=
  Matrix.of fun i j => y i j + a * algebraMap k B (v i - v j) * y i j

def scaledIn (v : Fin n → k) (a : B) (y : M B n) (J : Ideal B) : Prop :=
  ∀ i j, a * algebraMap k B (v i - v j) * y i j ∈ J

theorem shift_deriv (v : Fin n → k) (f : P k n) :
    ∃ g : P k n, ∀ (B : Type) [CommRing B] [Algebra k B] (a : B)
      (y : M B n) (J : Ideal B), J^2 = ⊥ → scaledIn v a y J →
      ev (shift v a y) f = ev y f + a * ev y g ∧ a * ev y g ∈ J := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    intro B _ _ a y J hJ hv
    simp [ev]
  | add f g hf hg =>
    obtain ⟨F,hF⟩ := hf
    obtain ⟨L,hL⟩ := hg
    refine ⟨F+L,?_⟩
    intro B _ _ a y J hJ hv
    have u := hF B a y J hJ hv
    have t := hL B a y J hJ hv
    rw [map_add,u.1,t.1,map_add,map_add,mul_add,add_add_add_comm]
    exact ⟨rfl,J.add_mem u.2 t.2⟩
  | mul_X f j hf =>
    obtain ⟨F,hF⟩ := hf
    let c := v j.1 - v j.2
    refine ⟨F * MvPolynomial.X j + f * (MvPolynomial.C c * MvPolynomial.X j),?_⟩
    intro B _ _ a y J hJ hv
    have u := hF B a y J hJ hv
    have hX : ev (k:=k) y (MvPolynomial.X j) = coords y j := by rw [ev, MvPolynomial.aeval_X]
    have hC : ev y (MvPolynomial.C c) = algebraMap k B c := MvPolynomial.aeval_C _ _
    have hl : ev (k:=k) (shift v a y) (MvPolynomial.X j) =
        coords y j + a * algebraMap k B c * coords y j := by rw [ev, MvPolynomial.aeval_X]; rfl
    have hh : a * algebraMap k B c * coords y j ∈ J := hv _ _
    have hz : a * ev y F * (a * algebraMap k B c * coords y j) = 0 := by
      have hm : _ ∈ J * J := Ideal.mul_mem_mul u.2 hh
      rwa [← pow_two,hJ,Ideal.mem_bot] at hm
    rw [map_mul,u.1,hl,map_mul,hX,map_add,map_mul,map_mul,map_mul,hC,hX]
    have he : a * (ev y F * coords y j + ev y f * (algebraMap k B c * coords y j)) =
        a * ev y F * coords y j + ev y f * (a * algebraMap k B c * coords y j) := by ring
    rw [he]
    constructor
    · rw [add_mul,mul_add,mul_add,hz]
      ring
    · exact J.add_mem (J.mul_mem_right _ u.2) (J.mul_mem_left _ hh)

def delta (k : Type) [Field k] := jet k 2 X

theorem delta_sq : delta k * delta k = 0 := by
  rw [← pow_two, delta, ← map_pow, jet_zero]

theorem delta_eps : eps k (show 0 < 2 by decide) (delta k) = 0 := by
  rw [delta,eps_jet,aeval_X]

theorem delta_ne : delta k ≠ 0 := by
  intro e
  rw [delta,jet_zero,X_pow_dvd_iff] at e
  simpa using e 1 (by decide)

theorem delta_const (c : k) :
    delta k * algebraMap k (Jet k 2) c = 0 → c = 0 := by
  intro h
  by_contra hn
  have hu : IsUnit (algebraMap k (Jet k 2) c) :=
    (isUnit_iff_ne_zero.mpr hn).map _
  exact delta_ne (hu.mul_left_eq_zero.mp h)

theorem firstJet_eq (x : M k n) :
    firstJet x = 1 + delta k • x.map (algebraMap k (Jet k 2)) := by
  ext i j
  rw [firstJet,Matrix.map_apply,line,Matrix.of_apply,map_add,map_mul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul, Matrix.map_apply,delta]
  have hc (c : k) : jet k 2 (Polynomial.C c) = algebraMap k (Jet k 2) c := (jet k 2).commutes c
  rw [hc,hc,mul_comm]
  simp [Matrix.one_apply,apply_ite]

theorem firstJet_neg (x : M k n) :
    firstJet (-x) = 1 - delta k • x.map (algebraMap k (Jet k 2)) := by
  rw [firstJet_eq,Matrix.map_neg _ (map_neg _),smul_neg,sub_eq_add_neg]

theorem delta_mul (x y : M (Jet k 2) n) :
    (delta k • x) * (delta k • y) = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  exact Finset.sum_eq_zero fun l _ => by
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_mul_mul_comm,delta_sq, zero_mul]

theorem firstJet_inverse (x : M k n) :
    (firstJet x)⁻¹ = firstJet (-x) := by
  apply Matrix.inv_eq_right_inv
  rw [firstJet_eq,firstJet_neg, add_mul,mul_sub, mul_sub, one_mul,one_mul,mul_one,
      delta_mul]
  abel

theorem firstJet_unit (x : M k n) : IsUnit (firstJet x) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply eps_unit (show 0 < 2 by decide)
  rw [AlgHom.map_det]
  change ((firstJet x).map (eps k (show 0 < 2 by decide))).det ≠ 0
  rw [eps_first,Matrix.det_one]
  exact one_ne_zero

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem first_linear {ι : Type} (a x y : ι → k) (c : k) (f : MvPolynomial ι k) :
    WN.first a (x+c • y) f = WN.first a x f + c * WN.first a y f := by
  induction f using MvPolynomial.induction_on with
  | C b => simp [WN.first]
  | add f g hf hg =>
    have ha (v : ι → k) : WN.first a v (f+g) = WN.first a v f + WN.first a v g := by
      simp [WN.first]
    rw [ha,ha,ha,hf,hg]
    ring
  | mul_X f j hf =>
    rw [WN.first_mul_X,WN.first_mul_X,WN.first_mul_X,hf,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem lie_linear (x y : M k n) (hx : lie G x) (hy : lie G y)
    (c : k) : lie G (x+c • y) := by
  intro f hf
  have e := first_linear (coords (1 : M k n)) (coords x) (coords y) c f
  exact e.trans (by rw [show WN.first (coords (1 : M k n)) (coords x) f = 0 from hx f hf,
    show WN.first (coords (1 : M k n)) (coords y) f = 0 from hy f hf,mul_zero,add_zero])

theorem lie_0 (h : GroupData G) : lie G 0 := by
  rw [lie_jet h.one,firstJet_eq,Matrix.map_zero _ (map_zero _),smul_zero,add_zero]
  have hp := point_map (rational_point h.one) (Algebra.ofId k (Jet k 2))
  rwa [Matrix.map_one _ (map_zero _) (map_one _)] at hp

theorem lie_plus {x y : M k n} (hx : lie G x) (hy : lie G y) :
    lie G (x+y) := by simpa using lie_linear _ _ hx hy 1

theorem lie_scale (h : GroupData G) {x : M k n} (hx : lie G x) (a : k) :
    lie G (a • x) := by simpa using lie_linear _ _ (lie_0 h) hx a

def tangentSpace (h : GroupData G) : Submodule k (M k n) :=
  Submodule.ofLinearComb {x | lie G x} ⟨0,lie_0 h⟩
    (fun _ hx _ hy a b => lie_plus (lie_scale h hx a) (lie_scale h hy b))

theorem lie_sum {ι : Type} (h : GroupData G) (s : Finset ι) (v : ι → M k n)
    (hv : ∀ i ∈ s, lie G (v i)) : lie G (∑ i ∈ s, v i) :=
  (tangentSpace h).sum_mem hv

theorem lie_conj (h : GroupData G) {x g : M k n} (hx : lie G x) (hg : g ∈ G) :
    lie G (g*x*g⁻¹) := by
  rw [lie_jet h.one] at hx ⊢
  have e : g.map (algebraMap k (Jet k 2)) * firstJet x * (g⁻¹).map (algebraMap k (Jet k 2))
       = firstJet (g*x*g⁻¹) := by
    rw [firstJet_eq,firstJet_eq,mul_add,mul_one,add_mul,← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ (h.det hg),Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul,Matrix.map_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply,Matrix.mul_apply,← mul_assoc,Finset.mul_sum, Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_apply,smul_eq_mul]
    ring
  rw [← e]
  exact point_right h (h.group _ hg).2.1 (point_left h hg hx)

end WG
end

namespace WN

open MvPolynomial WY

variable {k B ι σ : Type} [Field k] [CommRing B] [Algebra k B] {n : ℕ}

/-- A polynomial over a k-algebra uses only finitely many elements of
any vector-space basis. The formula holds after enlarging that finite set. -/
theorem expansion (b : Module.Basis ι k B) (f : MvPolynomial σ B) :
    ∃ (s : Finset ι) (q : ι → MvPolynomial σ k), ∀ t : Finset ι, s ⊆ t →
      ∀ z : σ → B, eval z f = ∑ i ∈ t, b i * aeval z (q i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨(b.repr c).support, fun i => C (b.repr c i), fun t ht z => ?_⟩
    rw [eval_C]
    calc
      c = ∑ i ∈ (b.repr c).support, (b.repr c i) • b i := (b.linearCombination_repr c).symm
      _ = ∑ i ∈ t, (b.repr c i) • b i := by
        refine Finset.sum_subset ht fun i _ hi => ?_
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [aeval_C, Algebra.smul_def, mul_comm]
  | add f g hf hg =>
    obtain ⟨s,q,hq⟩ := hf
    obtain ⟨s',q',hq'⟩ := hg
    refine ⟨s ∪ s', fun i => q i + q' i, fun t ht z => ?_⟩
    rw [map_add, hq t (Finset.subset_union_left.trans ht),
      hq' t (Finset.subset_union_right.trans ht), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, mul_add]
  | mul_X f j hf =>
    obtain ⟨s,q,hq⟩ := hf
    refine ⟨s, fun i => q i * X j, fun t ht z => ?_⟩
    rw [map_mul, eval_X, hq t ht, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, mul_assoc]

/-- Vanishing on all base points extends to arbitrary algebra-valued points,
even when the polynomial itself has coefficients in the larger algebra. -/
theorem extend_vanishing (G : Set (M k n)) (x : M B n) (hx : WG.point G x)
    (f : MvPolynomial (WG.IX n) B)
    (hf : ∀ g ∈ G, eval (WG.coords (g.map (algebraMap k B))) f = 0) :
    eval (WG.coords x) f = 0 := by
  let b := Module.Free.chooseBasis k B
  obtain ⟨s,q,hq⟩ := expansion b f
  have hzero (i) (hi : i ∈ s) : WG.zero G (q i) := by
    intro g hg
    have h := hf g hg
    rw [hq s le_rfl] at h
    refine linearIndependent_iff'.mp b.linearIndependent s
      (fun j => eval (WG.coords g) (q j)) ?_ i hi
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [Algebra.smul_def, mul_comm, eval₂_comp, aeval_def]
    rfl
  rw [hq s le_rfl]
  refine Finset.sum_eq_zero fun i hi => ?_
  change b i * WG.ev x (q i) = 0
  rw [hx _ (hzero i hi), mul_zero]

end WN

namespace WG

open WY

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {n : ℕ}
    {G : Set (M k n)}

/-- Algebra-valued points are closed under multiplication, with no
reducedness assumption on the coefficient algebra. -/
theorem point_mul (h : GroupData G) {x y : M B n} (hx : point G x) (hy : point G y) :
    point G (x*y) := by
  intro f hf
  let X : M (MvPolynomial (IX n) B) n := Matrix.of fun i j => MvPolynomial.X (i,j)
  let p := ev (x.map (MvPolynomial.C : B →+* MvPolynomial (IX n) B) * X) f
  have hp (z : M B n) : MvPolynomial.eval (coords z) p = ev (x*z) f := by
    let φ := (MvPolynomial.aeval (coords z) :
      MvPolynomial (IX n) B →ₐ[B] B).restrictScalars k
    have h1 : (x.map (MvPolynomial.C : B →+* MvPolynomial (IX n) B)).map φ = x := by
      ext i j
      exact MvPolynomial.aeval_C (coords z) (x i j)
    have h2 : X.map φ = z := by
      ext i j
      exact MvPolynomial.aeval_X (coords z) (i,j)
    change φ (ev _ f) = _
    rw [ev_map, Matrix.map_mul, h1, h2]
  rw [← hp y]
  refine WN.extend_vanishing G y hy p fun g hg => ?_
  rw [hp]
  exact point_right h hg hx f hf

end WG

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem shift_diag (v : Fin n → k) (y : M (Jet k 2) n) :
    shift v (delta k) y =
      firstJet (Matrix.diagonal v) * y * firstJet (-(Matrix.diagonal v)) := by
  have hp : firstJet (Matrix.diagonal v) =
      Matrix.diagonal (fun i => 1 + delta k * algebraMap k (Jet k 2) (v i)) := by
    rw [firstJet_eq]
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hm : firstJet (-Matrix.diagonal v) =
      Matrix.diagonal (fun i => 1 - delta k * algebraMap k (Jet k 2) (v i)) := by
    rw [firstJet_neg]
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [hp,hm]
  ext i j
  rw [shift,Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,map_sub]
  let a := algebraMap k (Jet k 2) (v i)
  let b := algebraMap k (Jet k 2) (v j)
  change y i j + delta k * (a - b) * y i j = (1 + delta k * a) * y i j * (1 - delta k * b)
  calc
    _ = (1 + delta k * a) * y i j * (1 - delta k * b)
            + (delta k * delta k) * (a * y i j * b) := by ring
    _ = _ := by rw [delta_sq,zero_mul,add_zero]

theorem shift_first (h : GroupData G) {v : Fin n → k} (hv : lie G (Matrix.diagonal v))
    {y : M (Jet k 2) n} (hy : point G y) :
    point G (shift v (delta k) y) := by
  rw [lie_jet h.one] at hv
  rw [shift_diag,← firstJet_inverse]
  exact point_mul h (point_mul h hv hy) (point_inv h hv (firstJet_unit _))

theorem shift_point (h : GroupData G) {v : Fin n → k} (hv : lie G (Matrix.diagonal v))
    {B : Type} [CommRing B] [Algebra k B] (a : B) {y : M B n} (hy : point G y)
    {J : Ideal B} (hJ : J^2 = ⊥) (hsc : scaledIn v a y J) :
    point G (shift v a y) := by
  intro f hf
  obtain ⟨g,hg⟩ := shift_deriv v f
  have hz : zero G g := by
    intro u hu
    let q := Algebra.ofId k (Jet k 2)
    let z := u.map q
    have hz := point_map (rational_point hu) q
    have hs := shift_first h hv hz f hf
    have ha : scaledIn v (delta k) z (RingHom.ker (cut k (show 1 ≤ 2 by decide))) := by
      intro i j
      apply RingHom.mem_ker.mpr
      have e : cut k (show 1 ≤ 2 by decide) (delta k) = 0 := by
        rw [delta,cut_jet,jet_zero,pow_one]
      rw [map_mul,map_mul,e,zero_mul,zero_mul]
    rw [(hg _ _ z _ (cut_sq (by decide)) ha).1,hz f hf,zero_add,← ev_map,ev_self] at hs
    exact delta_const _ hs
  rw [(hg B a y J hJ hsc).1,hy f hf,hy g hz,mul_zero,add_zero]

theorem block_v_lift [PerfectField k] (h : GroupData G) (hi : irred G)
    {v : Fin n → k} (hv : lie G (Matrix.diagonal v))
    {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (q : B →ₐ[k] C) (hq : Function.Surjective q) (hn : RingHom.ker q ^ 2 = ⊥)
    (ε : C →ₐ[k] k) (he : ∀ z : C, ε z ≠ 0 → IsUnit z)
    {x : M C n} (hx : point G x) (he1 : x.map ε = 1)
    (hxd : ∀ i j, v i ≠ v j → x i j = 0) :
    ∃ y : M B n, point G y ∧ y.map q = x ∧ ∀ i j, v i ≠ v j → y i j = 0 := by
  classical
  have step (s : Finset (IX n)) :
      ∃ y : M B n, point G y ∧ y.map q = x ∧
        ∀ j ∈ s, v j.1 ≠ v j.2 → y j.1 j.2 = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y,hy,hyq⟩ := lift_identity h hi q hq ⟨2,hn⟩ ε he hx he1
      exact ⟨y,hy,hyq,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y,hy,hyq,hs⟩ := ih
      by_cases hall : v j.1 = v j.2
      · refine ⟨y,hy,hyq,?_⟩
        intro i hi' hne
        rcases Finset.mem_insert.mp hi' with rfl | hi'
        · exact (hne hall).elim
        exact hs _ hi' hne
      let r := v j.1 - v j.2
      let a := algebraMap k B (-r⁻¹)
      have hr : a * algebraMap k B r = -1 := by
        dsimp only [a,r]
        rw [← map_mul,neg_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hall),map_neg,map_one]
      have ha : scaledIn v a y (RingHom.ker q) := by
        intro i l
        apply RingHom.mem_ker.mpr
        by_cases hi : v i = v l
        · rw [hi,sub_self,map_zero,mul_zero,zero_mul,map_zero]
        · have e : q (y i l) = x i l := congrArg (fun m : M C n => m i l) hyq
          rw [map_mul,e,hxd i l hi,mul_zero]
      refine ⟨_,shift_point h hv a hy hn ha,?_,?_⟩
      · ext i l
        rw [Matrix.map_apply,shift,Matrix.of_apply,map_add,RingHom.mem_ker.mp (ha i l),add_zero]
        exact congrArg (fun m : M C n => m i l) hyq
      · intro i hi' hne
        rw [shift,Matrix.of_apply]
        rcases Finset.mem_insert.mp hi' with ei | hi'
        · subst i
          change y j.1 j.2 + a * algebraMap k B r * y j.1 j.2 = 0
          rw [hr,neg_one_mul,add_neg_cancel]
        · rw [hs _ hi' hne,mul_zero,add_zero]
  obtain ⟨y,hy,hq',hs⟩ := step Finset.univ
  exact ⟨y,hy,hq',fun i j hne => hs (i,j) (Finset.mem_univ _) hne⟩

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def diagMon (k : Type) [Field k] (v : Fin n → ℕ) : P k n :=
  ∏ i, MvPolynomial.X (i,i) ^ v i

theorem diagMon_eq (ht : torusParam G) {v u : Fin n → ℕ}
    (hrel : ∀ w, co G w → ∑ i, w i * (v i : ℤ) = ∑ i, w i * (u i : ℤ)) :
    zero {t | T G t} (diagMon k v - diagMon k u) := by
  intro x hx
  obtain ⟨r,a,w,hw,he⟩ := ht x hx
  have he' (v : Fin n → ℕ) : MvPolynomial.eval (coords x) (diagMon k v) =
      ∏ j, ((a j ^ (∑ i, w j i * (v i : ℤ)) : kˣ) : k) := by
    simp only [diagMon,map_prod,map_pow,MvPolynomial.eval_X,coords,he]
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hp (s : Finset (Fin n)) : (∏ i ∈ s, ((a j ^ w j i : kˣ) : k)^v i) =
        ((a j ^ (∑ i ∈ s, w j i * (v i : ℤ)) : kˣ) : k) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add, Units.val_mul,
          zpow_mul,zpow_natCast, Units.val_pow_eq_pow_val]
    exact hp _
  rw [map_sub,he',he',sub_eq_zero]
  exact Finset.prod_congr rfl fun j _ => by rw [hrel (w j) (hw j)]

open Polynomial

theorem coeff_one_product (a b : k[X]) :
    (a*b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  rw [coeff_mul, show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
  simp

theorem mon_power (a : k) (m : ℕ) :
    ((1 + C a * X)^m).coeff 0 = 1 ∧
    ((1 + C a * X)^m).coeff 1 = a * (m : k) := by
  induction m with
  | zero => rw [pow_zero, Polynomial.coeff_one, Polynomial.coeff_one];simp
  | succ m ih =>
    rw [pow_succ, mul_coeff_zero,coeff_one_product,ih.1,ih.2]
    simp only [coeff_add, Polynomial.coeff_one, coeff_mul_X_zero, coeff_mul_X,coeff_C_zero,
      Nat.cast_succ, mul_add]
    simp [add_comm]

theorem diagMon_deriv (v : Fin n → ℕ) (x : M k n) :
    (ev (line x) (diagMon k v)).coeff 1 = ∑ i, x i i * (v i : k) := by
  have he (s : Finset (Fin n)) :
      let p := ∏ i ∈ s, (1 + C (x i i) * X)^(v i)
      p.coeff 0 = 1 ∧ p.coeff 1 = ∑ i ∈ s, x i i * (v i : k) := by
    induction s using Finset.induction_on with
    | empty => dsimp only; rw [Finset.prod_empty, Polynomial.coeff_one, Polynomial.coeff_one];simp
    | @insert a s ha ih =>
      dsimp only at ih ⊢
      rw [Finset.prod_insert ha,mul_coeff_zero,coeff_one_product,ih.1,ih.2,
        (mon_power _ _).1,(mon_power _ _).2,Finset.sum_insert ha]
      simp [add_comm]
  simp only [diagMon,map_prod,map_pow,ev,MvPolynomial.aeval_X,coords,
    line,Matrix.of_apply,Matrix.one_apply_eq,map_one]
  exact (he Finset.univ).2

theorem tor_rel (ht : torusParam G) (x : M k n) (hx : lie {t | T G t} x)
    (y : Fin n → ℤ) (hy : ∀ w, co G w → ∑ i, w i * y i = 0) :
    ∑ i, x i i * (y i : k) = 0 := by
  let v := fun i => (y i).toNat
  let u := fun i => (-y i).toNat
  have hv (i : Fin n) : (v i : ℤ) - u i = y i := by dsimp [v,u]; omega
  have hr : ∀ w, co G w → ∑ i, w i * (v i : ℤ) = ∑ i, w i * (u i : ℤ) := by
    intro w hw
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hv]
    exact hy w hw
  have h : (ev (line x) (diagMon k v - diagMon k u)).coeff 1 = 0 :=
    hx _ (diagMon_eq ht hr)
  rw [map_sub,coeff_sub,diagMon_deriv,diagMon_deriv,← Finset.sum_sub_distrib] at h
  have hcast (i : Fin n) : (v i : k) - (u i : k) = (y i : k) := by
    simpa using congrArg (fun z : ℤ => (z : k)) (hv i)
  simp_rw [← mul_sub,hcast] at h
  exact h

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem co_sat [IsAlgClosed k] (h : GroupData G)
    {m : ℤ} (hm : m ≠ 0) {w : Fin n → ℤ} (hw : co G (m • w)) : co G w := by
  have hu : co G ((m.natAbs : ℤ) • w) := by
    rw [Int.natCast_natAbs]
    rcases abs_choice m with e | e
    · rw [e]; exact hw
    · rw [e,neg_smul]; exact h.co_neg hw
  intro c
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) (Int.natAbs_pos.mpr hm)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_ne_zero.mpr hm)] at hz
    exact c.ne_zero hz.symm
  let a := Units.mk0 z hz0
  have hc : a ^ m.natAbs = c := by apply Units.ext; simp [a,hz]
  have e := hu a
  rwa [pt_zsmul,zpow_natCast,hc] at e

theorem co_free [IsAlgClosed k] (h : GroupData G) :
    Module.Free ℤ ((Fin n → ℤ) ⧸ coSubmodule h) := by
  have : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ coSubmodule h) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro m q
    obtain ⟨w,rfl⟩ := (coSubmodule h).mkQ_surjective q
    rw [← map_smul,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    intro hw
    exact or_iff_not_imp_left.mpr fun hm => co_sat h hm hw
  exact Module.free_of_finite_type_torsion_free'

theorem span_criterion [IsAlgClosed k] (h : GroupData G) (x : Fin n → k)
    (hx : ∀ y : Fin n → ℤ, (∀ w, co G w → ∑ i, w i * y i = 0) →
      ∑ i, x i * (y i : k) = 0) :
    x ∈ Submodule.span k (Set.range (coVec (G := G))) := by
  let U := coSubmodule h
  have : Module.Free ℤ ((Fin n → ℤ) ⧸ U) := co_free h
  obtain ⟨r,hr⟩ := Module.projective_lifting_property U.mkQ LinearMap.id U.mkQ_surjective
  let e (i : Fin n) : Fin n → ℤ := Pi.single i 1
  let t := r.comp U.mkQ
  have hsum (z : Fin n → ℤ) : ∑ i, z i • e i = z := by
    ext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  have hrel (j : Fin n) : ∑ i, x i * ((t (e i) j : ℤ) : k) = 0 := by
    apply hx (fun i => t (e i) j)
    intro w hw
    have q : U.mkQ w = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact hw
    have hz : t w = 0 := by simp [t,q]
    have he := congrArg t (hsum w)
    rw [hz,map_sum] at he
    simp only [map_smul] at he
    have hf := congrFun he j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at hf
    simpa only [zsmul_eq_mul,Int.cast_id] using hf
  have hc (i : Fin n) : e i - t (e i) ∈ U := by
    have hh : U.mkQ (t (e i)) = U.mkQ (e i) := DFunLike.congr_fun hr (U.mkQ (e i))
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,map_sub,hh,sub_self]
  let w (i : Fin n) : Co G := ⟨_,hc i⟩
  have he : ∑ i, x i • coVec (w i) = x := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coVec, w,Pi.sub_apply,
      Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hrel, sub_zero]
    simp [e,Pi.single_apply]
  exact he ▸ Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (w i)))

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem tor_span [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hl : lie G x) (hx : diag x) :
    (fun i => x i i) ∈ Submodule.span k (Set.range (coVec (G := G))) :=
  span_criterion h _ (tor_rel ht x ((lie_T_iff h hi hc ht hm x).mpr ⟨hl,hx⟩))

def torStab (h : GroupData G) (x : M k n) : Subgroup ↥(WY.WG h) where
  carrier := {σ | ∃ g : Norm G, onT h g = σ.val ∧ Commute g.val x}
  one_mem' := by
    let g : Norm G := ⟨1, h.one, by simp, by simp⟩
    refine ⟨g,?_,Commute.one_left _⟩
    ext t : 1
    apply Subtype.ext
    simp [onT_apply,g]
  inv_mem' := by
    rintro σ ⟨g,hg,hx⟩
    let a : Norm G := ⟨g.val⁻¹,h.norm_inv g.property⟩
    have hu := h.det g.property.1
    refine ⟨a,?_,?_⟩
    · change onT h a = σ.val⁻¹
      rw [← hg]
      ext t : 1
      apply Subtype.ext
      rw [onT_apply]
      change g.val⁻¹ * t.val * (g.val⁻¹)⁻¹ = g.val⁻¹ * t.val * g.val
      rw [Matrix.nonsing_inv_nonsing_inv g.val hu]
    · change g.val⁻¹ * x = x * g.val⁻¹
      calc
        _ = g.val⁻¹ * (x * g.val) * g.val⁻¹ := by
          rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _ hu]
        _ = _ := by rw [← hx.eq,Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  mul_mem' := by
    rintro σ τ ⟨g,hg,hx⟩ ⟨a,ha,ha'⟩
    let b : Norm G := ⟨g.val * a.val,h.norm_mul g.property a.property⟩
    refine ⟨b,?_,hx.mul_left ha'⟩
    change onT h b = σ.val * τ.val
    rw [← hg, ← ha]
    ext t : 1
    apply Subtype.ext
    simp only [Equiv.Perm.mul_apply, onT_apply,b,Matrix.mul_inv_rev, Matrix.mul_assoc]

theorem normal_coord (h : GroupData G) (g : Norm G) (t : Torus G)
    (i j : Fin n) (hx : g.val i j ≠ 0) :
    t.val (coord (h := h) ⟨onT h g,⟨g,rfl⟩⟩ i) (coord (h := h) ⟨onT h g,⟨g,rfl⟩⟩ i) =
    t.val j j := by
  rw [← coord_spec]
  let s := onT h g t
  have he : s.val * g.val = g.val * t.val := by
    rw [show s.val = _ from onT_apply h g t, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (h.det g.property.1), mul_one]
  have hc := congrArg (fun m : M k n => m i j) he
  rw [diag_eq s.property.2,diag_eq t.property.2] at hc
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (g.val i j)] at hc
  exact mul_right_cancel₀ hx hc

theorem diag_comm {x g : M k n} (hx : diag x) :
    Commute g x ↔ ∀ i j, g i j ≠ 0 → x i i = x j j := by
  change g*x = x*g ↔ _
  rw [diag_eq hx]
  simp only [Matrix.diagonal_apply_eq]
  constructor
  · intro he i j h
    have e := congrArg (fun m : M k n => m i j) he
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (g i j)] at e
    exact (mul_right_cancel₀ h e).symm
  · intro he
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hz : g i j = 0
    · simp [hz]
    rw [he i j hz,mul_comm]

theorem torStab_spec [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hl : lie G x) (hx : diag x)
    (σ : ↥(torStab h x)) (i : Fin n) :
    x (coord σ.val i) (coord σ.val i) = x i i := by
  obtain ⟨g,hg,hgx⟩ := σ.property
  have row : ∃ j, g.val i j ≠ 0 := by
    by_contra! hrow
    have e := congrArg (fun a : M k n => a i i) (Matrix.mul_nonsing_inv g.val (h.det g.property.1))
    simp [Matrix.mul_apply,hrow] at e
  obtain ⟨j,hj⟩ := row
  have ht' (t : Torus G) : t.val (coord σ.val i) (coord σ.val i) = t.val j j := by
    have e : (⟨onT h g,⟨g,rfl⟩⟩ : ↥(WY.WG h)) = σ.val := Subtype.ext hg
    rw [← e]
    exact normal_coord h g t i j hj
  let b := coord σ.val i
  have he : zero {y | T G y} (MvPolynomial.X (b,b) - MvPolynomial.X (j,j)) := by
    intro y hy
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X,sub_eq_zero]
    exact ht' ⟨y,hy⟩
  have hd := (lie_T_iff h hi hc ht hm x).mpr ⟨hl,hx⟩ _ he
  have hb : x b b - x j j = 0 := by simpa using hd
  exact (sub_eq_zero.mp hb).trans (((diag_comm hx).mp hgx i j hj).symm)

theorem normalizer_lift [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {p : ℕ} [CharP k p] (hp : ¬ p ∣ Nat.card ↥(W G))
    {x : M k n} (hl : lie G x) (hx : diag x) :
    ∃ w, co G w ∧ (∀ y : M k n, block w y → Commute y x) ∧
      (∀ g, normal G g → Commute g x → block w g) ∧
      (∀ y : M k n, fixed {u | co G u ∧ ∀ g, normal G g → Commute g x → block u g} y → block w y) := by
  let H := torStab h x
  have := wg_finite h
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨w,hw,he,_⟩ := fixed_separator H hp (fun i => x i i)
    (tor_span h hi hc ht hm hl hx) (torStab_spec h hi hc ht hm hl hx)
  have hg (g : M k n) (hn : normal G g) (hg : Commute g x) : block w.val g := by
    let a : Norm G := ⟨g,hn⟩
    let σ : ↥(WY.WG h) := ⟨onT h a,⟨a,rfl⟩⟩
    have hv : act σ w = w := hw ⟨σ,a,rfl,hg⟩
    intro i j hij
    by_contra he'
    apply hij
    apply zpow_eq_ext (k:=k)
    intro c
    have hc' := normal_coord h a (coPt w c) i j he'
    have hk : w.val (coord σ i) = w.val i := congrArg (fun b : Co G => b.val i) hv
    change (coPt w c).val (coord σ i) (coord σ i) = (coPt w c).val j j at hc'
    simpa only [coPt,pt,Matrix.diagonal_apply_eq,hk] using hc'
  exact ⟨w.val,w.property,fun y hy => (diag_comm hx).mpr fun i j hne =>
    Classical.byContradiction fun hneq => hne (hy i j (he i j hneq)),hg,
    fun _ hy => hy w.val ⟨w.property,hg⟩⟩

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def ptB {B : Type} [CommRing B] (w : Fin n → ℤ) (c : Bˣ) : M B n :=
  Matrix.diagonal (fun i => ((c ^ w i : Bˣ) : B))

theorem co_poly (w : Fin n → ℤ) (f : P k n) :
    ∃ d : ℕ, ∃ P : k[X], ∀ (B : Type) [CommRing B] [Algebra k B] (c : Bˣ),
      (c : B)^d * ev (ptB w c) f = aeval (c : B) P := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a,?_⟩
    intro B _ _ c
    simp [ev]
  | add f g hf hg =>
    obtain ⟨d,p,hp⟩ := hf
    obtain ⟨m,q,hq⟩ := hg
    refine ⟨d+m,X^m*p+X^d*q,?_⟩
    intro B _ _ c
    rw [pow_add,map_add,map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,← hp,← hq]
    ring
  | mul_X f i hf =>
    obtain ⟨d,p,hp⟩ := hf
    by_cases e : i.1 = i.2
    · let b := w i.2
      refine ⟨d + (-b).toNat,p * X ^ b.toNat,?_⟩
      intro B _ _ c
      have he : ev (k:=k) (ptB w c) (MvPolynomial.X i) = ((c^b : Bˣ) : B) := by
        rw [ev,MvPolynomial.aeval_X,coords,ptB,e,Matrix.diagonal_apply_eq]
      have hh : (c : B)^(-b).toNat * ((c^b : Bˣ) : B) = (c : B)^b.toNat := by
        rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,← zpow_add,
          show (((-b).toNat : ℤ)+b) = b.toNat by omega,zpow_natCast,Units.val_pow_eq_pow_val]
      rw [map_mul,he,pow_add,mul_mul_mul_comm,hh,hp,map_mul,map_pow,aeval_X]
    · refine ⟨0,0,?_⟩
      intro B _ _ c
      simp [ev,coords,ptB,e]

theorem co_point [Infinite k] {w : Fin n → ℤ} (hw : co G w)
    {B : Type} [CommRing B] [Algebra k B] (c : Bˣ) : point G (ptB w c) := by
  intro f hf
  obtain ⟨d,p,hp⟩ := co_poly w f
  have hd : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton (0:k)) |>.mono
    intro z hz
    let a := Units.mk0 z (show z ≠ 0 from hz.2)
    have e := hp k a
    rw [ev_self,show ptB w a = pt w a from rfl, hf _ (hw a),mul_zero] at e
    simpa [IsRoot,a] using e.symm
  have e := hp B c
  rw [hd,map_zero] at e
  exact (c.isUnit.pow d).mul_right_eq_zero.mp e

def infinitesimal (k : Type) [Field k] : (Jet k 2)ˣ :=
  ⟨1 + delta k,1 - delta k,by rw [add_mul,one_mul,mul_sub,mul_one,delta_sq];abel,
    by rw [mul_comm,add_mul,one_mul,mul_sub,mul_one,delta_sq];abel⟩

theorem inf_pow (m : ℤ) :
    ((infinitesimal k ^ m : (Jet k 2)ˣ) : Jet k 2) =
      1 + delta k * algebraMap k (Jet k 2) (m : k) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one,Units.val_mul,ih]
    change _ * (1+delta k) = _
    rw [Int.cast_add,Int.cast_one,map_add,map_one,add_mul,one_mul,mul_add,mul_one,
      mul_right_comm (delta k) _ (delta k),delta_sq,zero_mul,mul_add,mul_one]
    ring
  | pred m ih =>
    rw [zpow_sub_one,Units.val_mul,ih]
    change _ * (1-delta k) = _
    rw [Int.cast_sub,Int.cast_one,map_sub,map_one,add_mul,one_mul,mul_sub,mul_one,
      mul_right_comm (delta k) _ (delta k),delta_sq,zero_mul,mul_sub,mul_one]
    ring

theorem co_lie [Infinite k] (h : GroupData G) (w : Co G) :
    lie G (Matrix.diagonal (coVec w)) := by
  rw [lie_jet h.one]
  have e : firstJet (Matrix.diagonal (coVec w)) = ptB w.val (infinitesimal k) := by
    rw [firstJet_eq]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [ptB,inf_pow,coVec]
    · simp [ptB,hij]
  rw [e]
  exact co_point w.property _

theorem co_iff_lie [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (x : Fin n → k) :
    x ∈ Submodule.span k (Set.range (coVec (G := G))) ↔ lie G (Matrix.diagonal x) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w,rfl⟩ := ha
      exact co_lie h w
    | zero => simpa using lie_0 h
    | add a b _ _ ha hb =>
      change lie G (Matrix.diagonal (fun i => a i + b i))
      rw [← Matrix.diagonal_add]
      exact lie_plus ha hb
    | smul c a _ ha =>
      rw [Matrix.diagonal_smul]
      exact lie_scale h ha c
  · intro hx
    have hd : diag (Matrix.diagonal x) := fun i j hij => Matrix.diagonal_apply_ne _ hij
    simpa using tor_span h hi hc ht hm hx hd

end WG
end

end LiuWeyl

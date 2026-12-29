import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves

/- 分块高斯消元、主子式和抛物分解对中心化子的推论。 -/

namespace LiuWeyl

noncomputable section
namespace WN

open WY

variable {k E I : Type} [Field k] [Field E] (w : I → ℤ)

def level (a : ℤ) (x : I → E) : I → E := fun i => if w i = a then x i else 0

def upper (a : ℤ) : Module.End E (I → E) where
  toFun x i := if a ≤ w i then x i else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply]
    split <;> simp

theorem upper_apply (a : ℤ) (x : I → E) (i : I) :
    upper w a x i = if a ≤ w i then x i else 0 := rfl

variable [Fintype I]

theorem sum_level (x : I → E) :
    (∑ a ∈ Finset.univ.image w, level w a x) = x := by
  funext i
  rw [Finset.sum_apply]
  simp [level, Finset.mem_image_of_mem w (Finset.mem_univ i)]

theorem sum_upper (a : ℤ) (x : I → E) :
    (∑ b ∈ Finset.univ.image w, if a ≤ b then level w b x else 0) = upper w a x := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (w i)
    (Finset.mem_image_of_mem w (Finset.mem_univ i))]
  · rw [upper_apply]
    split <;> simp [level]
  · intro b _ h
    split <;> simp [level, Ne.symm h]

theorem level_mem_of_torus [Infinite k] [Algebra k E] (L : Submodule E (I → E))
    (h : ∀ x ∈ L, ∀ t : kˣ,
      (fun i => algebraMap k E (↑(t ^ w i) : k) * x i) ∈ L)
    (a : ℤ) (x : I → E) (hx : x ∈ L) : level w a x ∈ L := by
  have aux (s : Finset ℤ) : ∃ y ∈ L, (∀ i, w i = a → y i = x i) ∧
      ∀ i, w i ∈ s → w i ≠ a → y i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, fun _ _ => rfl, by simp⟩
    | @insert b s _ ih =>
      obtain ⟨y,hy,h1,h2⟩ := ih
      by_cases hb : a = b
      · subst b
        exact ⟨y, hy, h1, fun i hi he => h2 i ((Finset.mem_insert.mp hi).resolve_left he) he⟩
      have ht : ∃ t : kˣ, (↑(t ^ a) : k) ≠ (↑(t ^ b) : k) := by
        by_contra! h'
        exact hb (zpow_eq_ext h')
      obtain ⟨t,ht⟩ := ht
      let c (j : ℤ) := algebraMap k E (↑(t ^ j) : k)
      have hc : c a - c b ≠ 0 := sub_ne_zero.mpr (fun e => ht ((algebraMap k E).injective e))
      refine ⟨_, L.smul_mem ((c a - c b)⁻¹) (L.sub_mem (h y hy t) (L.smul_mem (c b) hy)),
        fun i hi => ?_, fun i hi he => ?_⟩
      · change (c a - c b)⁻¹ * (c (w i) * y i - c b * y i) = _
        rw [hi, ← sub_mul, inv_mul_cancel_left₀ hc, h1 _ hi]
      · change (c a - c b)⁻¹ * (c (w i) * y i - c b * y i) = _
        rcases Finset.mem_insert.mp hi with e | e
        · rw [e, sub_self, mul_zero]
        · rw [h2 i e he, mul_zero, mul_zero, sub_self, mul_zero]
  obtain ⟨y,hy,h1,h2⟩ := aux (Finset.univ.image w)
  have hey : y = level w a x := by
    funext i
    by_cases hi : w i = a
    · exact (h1 i hi).trans (ite_eq_left hi).symm
    · exact (h2 i (Finset.mem_image_of_mem w (Finset.mem_univ i)) hi).trans (ite_eq_right hi).symm
  exact hey ▸ hy

/-- A graded subspace carried to the same subspace by an upper unitriangular
and a lower triangular operator is invariant under both. -/
theorem triangular_stable (L : Submodule E (I → E)) (A B C : Module.End E (I → E))
    (hlevel : ∀ a x, x ∈ L → level w a x ∈ L)
    (himage : L.map A = L.map B)
    (hinv : ∀ x ∈ L, C (B x) = x)
    (hA : ∀ a x, upper w a (A (upper w a x)) = upper w a (A x))
    (he : ∀ a x, upper w a (A (level w a x)) = level w a x)
    (hB : ∀ a x, upper w a (B (upper w a x)) = B (upper w a x)) :
    L.map A = L := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ (Submodule.finrank_map_le A L)).symm
  intro x hx
  rw [← sum_level w x]
  refine Submodule.sum_mem _ fun a _ => ?_
  let U := upper w a (E := E)
  let D := L.map U
  have hD : D ≤ L := by
    rintro _ ⟨y,hy,rfl⟩
    rw [show U = upper w a from rfl, ← sum_upper]
    refine L.sum_mem fun b _ => ?_
    split
    · exact hlevel b y hy
    · exact L.zero_mem
  have hBD : D.map B ≤ D.map (U.comp A) := by
    rintro _ ⟨y,hy,rfl⟩
    have hb : B y ∈ L.map A := himage.symm ▸ (show B y ∈ L.map B from ⟨y,hD hy,rfl⟩)
    obtain ⟨z,hz,hz'⟩ := hb
    refine ⟨U z,⟨z,hz,rfl⟩,?_⟩
    change U (A (U z)) = _
    rw [show U (A (U z)) = U (A z) from hA a z, hz']
    obtain ⟨t,_,rfl⟩ := hy
    exact hB _ _
  have hD' : D ≤ (D.map B).map C := by
    intro t ht
    exact ⟨B t,⟨t,ht,rfl⟩,hinv _ (hD ht)⟩
  have hEq : D.map B = D.map (U.comp A) :=
    Submodule.eq_of_le_of_finrank_le hBD
      ((Submodule.finrank_map_le _ D).trans
        ((Submodule.finrank_mono hD').trans (Submodule.finrank_map_le _ _)))
  have hu : level w a x ∈ D.map (U.comp A) :=
    ⟨U (level w a x),⟨level w a x,hlevel _ _ hx,rfl⟩,(hA _ _).trans (he a x)⟩
  rw [← hEq] at hu
  rw [himage]
  exact Submodule.map_mono hD hu

end WN
end

noncomputable section
namespace WN.Word

open WY

abbrev Key (n : ℕ) := Option (Fin n × Fin n)
abbrev W (n d : ℕ) := Fin d → Key n
variable {E k : Type} [Field E] [Field k] {n d : ℕ}

def val (x : M E n) : Key n → E
  | none => 1
  | some (i,j) => x i j

def wt (w : Fin n → ℤ) : Key n → ℤ
  | none => 0
  | some (i,_) => w i

def step (g : M E n) : Key n → Key n → E
  | none, none => 1
  | some (i,j), some (r,s) => if j = s then g i r else 0
  | _, _ => 0

def weight (w : Fin n → ℤ) (I : W n d) := ∑ i, wt w (I i)
def V (d : ℕ) (x : M E n) (I : W n d) := ∏ i, val x (I i)
def actM (d : ℕ) (g : M E n) : Matrix (W n d) (W n d) E :=
  Matrix.of fun I J => ∏ i, step g (I i) (J i)
def act (d : ℕ) (g : M E n) : Module.End E (W n d → E) :=
  (actM d g).mulVecLin

theorem val_mul (g x : M E n) (i : Key n) :
    val (g*x) i = ∑ j, step g i j * val x j := by
  rw [Fintype.sum_option]
  rcases i with _|⟨r,s⟩
  · simp [step, val]
  · rw [Fintype.sum_prod_type]
    simp [step, val, Matrix.mul_apply]

theorem act_apply (g : M E n) (x : W n d → E) (I : W n d) :
    act d g x I = ∑ J, actM d g I J * x J := rfl

theorem act_V (d : ℕ) (g x : M E n) : act d g (V d x) = V d (g*x) := by
  funext I
  rw [act_apply]
  simp only [V, val_mul, Finset.prod_univ_sum, Fintype.piFinset_univ, actM,
    Matrix.of_apply, Finset.prod_mul_distrib]

def prepend (d : ℕ) (a : Key n) : (W n (d+1) → E) →ₗ[E] (W n d → E) where
  toFun x I := x (Fin.cons a I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prepend_V (d : ℕ) (a : Key n) (x : M E n) :
    prepend d a (V (d+1) x) = val x a • V d x := by
  funext I
  change V _ _ (Fin.cons a I) = _
  simp [V, Fin.prod_univ_succ]

variable [Algebra k E]

theorem linearize (E : Type) [Field E] [Algebra k E] (p : WG.P k n) :
    ∃ d : ℕ, ∀ m, d ≤ m → ∃ F : (W n m → E) →ₗ[E] E,
      ∀ x : M E n, F (V m x) = WG.ev x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun m _ => ⟨algebraMap k E c • LinearMap.proj (fun _ => none),fun x => ?_⟩⟩
    change algebraMap k E c * V m x (fun _ => none) = _
    simp [V, val, WG.ev]
  | add f g hf hg =>
    obtain ⟨d,hf⟩ := hf
    obtain ⟨d',hg⟩ := hg
    refine ⟨max d d',fun m hm => ?_⟩
    obtain ⟨F,hF⟩ := hf m ((le_max_left _ _).trans hm)
    obtain ⟨D,hD⟩ := hg m ((le_max_right _ _).trans hm)
    exact ⟨F+D,fun x => by rw [LinearMap.add_apply, hF, hD, map_add]⟩
  | mul_X f a hf =>
    obtain ⟨d,hf⟩ := hf
    refine ⟨d+1,fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨F,hF⟩ := hf m (Nat.le_of_succ_le_succ hm)
      refine ⟨F.comp (prepend m (some a)),fun x => ?_⟩
      rw [LinearMap.comp_apply, prepend_V, map_smul, hF, map_mul, smul_eq_mul, mul_comm]
      congr 1
      exact (MvPolynomial.aeval_X (WG.coords x) a).symm

def space (G : Set (M k n)) (E : Type) [Field E] [Algebra k E] (d : ℕ) :=
  Submodule.span E (V d '' {x : M E n | WG.point G x})

theorem space_point {G : Set (M k n)} {g : M E n}
    (h : ∀ d : ℕ, V d g ∈ space G E d) : WG.point G g := by
  intro p hp
  obtain ⟨d,hd⟩ := linearize E p
  obtain ⟨F,hF⟩ := hd d le_rfl
  have hle : space G E d ≤ LinearMap.ker F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hF]
    exact hx p hp
  rw [← hF]
  exact hle (h d)

end WN.Word
end

noncomputable section
namespace WN

open WY MvPolynomial

abbrev Keys (n : ℕ) := Bool × Fin n × Fin n
abbrev CP (K : Type) [Field K] (n : ℕ) := MvPolynomial (Keys n) K
variable {k K E R : Type} [Field k] [Field K] [Field E] [CommRing R] {n : ℕ}

def pair (u v : M R n) (i : Keys n) := if i.1 then u i.2.1 i.2.2 else v i.2.1 i.2.2

def readPair (a : K →+* R) (u v : M R n) : CP K n →+* R :=
  eval₂Hom a (pair u v)

def variableMatrix (K : Type) [Field K] (n : ℕ) (b : Bool) : M (CP K n) n :=
  Matrix.of fun i j => X (b,i,j)

theorem read_one (a : K →+* R) (u v : M R n) :
    (1 : M (CP K n) n).map (readPair a u v) = 1 :=
  Matrix.map_one _ (map_zero (readPair a u v)) (map_one (readPair a u v))

theorem read_true (a : K →+* R) (u v : M R n) :
    (variableMatrix K n true).map (readPair a u v) = u := by
  ext i j
  exact eval₂Hom_X' a (pair u v) (true,i,j)

theorem read_false (a : K →+* R) (u v : M R n) :
    (variableMatrix K n false).map (readPair a u v) = v := by
  ext i j
  exact eval₂Hom_X' a (pair u v) (false,i,j)

theorem read_const (a : K →+* R) (u v : M R n) (x : M K n) :
    (x.map (C : K →+* CP K n)).map (readPair a u v) = x.map a := by
  ext i j
  exact eval₂_C a (pair u v) (x i j)

theorem read_eqs (φ : k →+* K) (a : K →+* R) (u v : M R n) (f : WG.P k n) :
    readPair a u v (rename (Prod.mk true) (MvPolynomial.map φ f)) =
      eval₂ (a.comp φ) (WG.coords u) f := by
  change eval₂ a (pair u v) _ = _
  rw [eval₂_rename, eval₂_map]
  rfl

variable [Algebra k K]

/-- Equations for an opposite triangular chart, using two matrix variables
to record a change of basis and its inverse. The relation tests either
values or first coefficients. -/
structure Chart (G : Set (M k n)) (x : M K n) (w : Fin n → ℤ) (c : ℤ)
    (a : K →+* R) (u v : M R n) (P : R → R → Prop) : Prop where
  left : ∀ i j, P ((u*v) i j) ((1 : M R n) i j)
  right : ∀ i j, P ((v*u) i j) ((1 : M R n) i j)
  low : ∀ i j, w j ≤ w i → P (u i j) ((1 : M R n) i j)
  back : ∀ i j, w j ≤ w i → P (v i j) ((1 : M R n) i j)
  high : ∀ i j, w i - w j < c → P ((u * x.map a * v) i j) 0
  point : ∀ f : WG.P k n, WG.zero G f →
    P (eval₂ (a.comp (algebraMap k K)) (WG.coords u) f) 0

variable {G : Set (M k n)} {x : M K n} {w : Fin n → ℤ} {c : ℤ}

theorem transfer_chart (a : K →+* E) (u v : M E n) (he : Chart G x w c a u v Eq)
    (b : K →+* R) (u' v' : M R n) (P : R → R → Prop)
    (h : ∀ f g : CP K n, readPair a u v f = readPair a u v g →
      P (readPair b u' v' f) (readPair b u' v' g)) :
    Chart G x w c b u' v' P := by
  let U := variableMatrix K n true
  let V := variableMatrix K n false
  have hm (F D : M (CP K n) n) (i j : Fin n) :
      F.map (readPair a u v) i j = D.map (readPair a u v) i j →
      P (F.map (readPair b u' v') i j) (D.map (readPair b u' v') i j) :=
    h (F i j) (D i j)
  constructor
  · intro i j
    have s := hm (U * V) 1 i j
    simp only [U,V,Matrix.map_mul,read_one,read_true,read_false] at s
    exact s (he.left i j)
  · intro i j
    have s := hm (V * U) 1 i j
    simp only [U,V,Matrix.map_mul,read_one,read_true,read_false] at s
    exact s (he.right i j)
  · intro i j hij
    have s := hm U 1 i j
    simp only [U,read_one,read_true] at s
    exact s (he.low i j hij)
  · intro i j hij
    have s := hm V 1 i j
    simp only [V,read_one,read_false] at s
    exact s (he.back i j hij)
  · intro i j hij
    have s := hm (U * x.map (C : K →+* CP K n) * V) 0 i j
    simp only [U,V,Matrix.map_mul,read_true,read_false,
      read_const] at s
    exact s (he.high i j hij)
  · intro f hf
    have s := h (rename (Prod.mk true) (MvPolynomial.map (algebraMap k K) f)) 0
    rw [read_eqs, read_eqs, map_zero, map_zero] at s
    exact s (he.point f hf)

end WN
end

noncomputable section
namespace WN

open WY

variable {k K E : Type} [Field k] [Field K] [Field E] {n : ℕ}

def line (u d : M E n) : M (Polynomial E) n :=
  Matrix.of fun i j => Polynomial.C (u i j) + Polynomial.C (d i j) * Polynomial.X

def cf (m : ℕ) (u : M (Polynomial E) n) : M E n :=
  Matrix.of fun i j => (u i j).coeff m

theorem cf_line_zero (u d : M E n) : cf 0 (line u d) = u := by
  ext i j
  simp [cf, line]

theorem cf_line_one (u d : M E n) : cf 1 (line u d) = d := by
  ext i j
  simp [cf, line]

theorem cf_mul_zero (u v : M (Polynomial E) n) : cf 0 (u*v) = cf 0 u * cf 0 v := by
  ext i j
  simp only [cf, Matrix.of_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_zero]

theorem cf_mul_one (u v : M (Polynomial E) n) :
    cf 1 (u*v) = cf 0 u * cf 1 v + cf 1 u * cf 0 v := by
  ext i j
  simp only [cf, Matrix.of_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_one, Matrix.add_apply, Finset.sum_add_distrib]

theorem cf_unit : cf 1 (1 : M (Polynomial E) n) = 0 := by
  ext i j
  change ((1 : M (Polynomial E) n) i j).coeff 1 = 0
  rw [Matrix.one_apply]
  split
  · rw [Polynomial.coeff_one, ite_eq_right one_ne_zero]
  · exact Polynomial.coeff_zero _

def Negative (w : Fin n → ℤ) (y : M E n) : Prop :=
  ∀ i j, w j ≤ w i → y i j = 0

def High (w : Fin n → ℤ) (c : ℤ) (y : M E n) : Prop :=
  ∀ i j, w i - w j < c → y i j = 0

def TangentAt (G : Set (M k n)) (a : k →+* E) (u d : M E n) : Prop :=
  ∀ f : WG.P k n, WG.zero G f →
    (MvPolynomial.eval₂ (Polynomial.C.comp a) (WG.coords (line u d)) f).coeff 1 = 0

variable [Algebra k K] {G : Set (M k n)} {x : M K n} {w : Fin n → ℤ} {c : ℤ}
    {a : K →+* E} {u v : M E n}

def eqFirst (p q : Polynomial E) : Prop := p.coeff 1 = q.coeff 1

theorem chart_tangent (he : Chart G x w c a u v Eq)
    (ht : ∀ y : M E n, TangentAt G (a.comp (algebraMap k K)) u (y*u) →
      Negative w y → High w c (y*(u*x.map a*v) - (u*x.map a*v)*y) → y = 0)
    (du dv : M E n) (h : Chart G x w c (Polynomial.C.comp a)
      (line u du) (line v dv) eqFirst) : du = 0 ∧ dv = 0 := by
  have hvu : v * u = 1 := Matrix.ext he.right
  have hprod : cf 1 (line u du * line v dv) = cf 1 1 := Matrix.ext h.left
  rw [cf_mul_one, cf_line_zero, cf_line_zero, cf_line_one, cf_line_one, cf_unit] at hprod
  let y := du * v
  have hdu : y * u = du := by rw [show y = du * v from rfl, Matrix.mul_assoc, hvu, Matrix.mul_one]
  have hdv : dv = -(v*y) := by
    have hp : u * dv = -y := eq_neg_of_add_eq_zero_left hprod
    rw [← Matrix.mul_neg, ← hp, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
  have hlow : Negative w du := by
    intro i j hij
    have h' : cf 1 (line u du) i j = cf 1 1 i j := h.low i j hij
    rw [cf_line_one, cf_unit] at h'
    exact h'
  have hy : y = 0 := by
    apply ht y
    · rw [hdu]
      intro f hf
      exact (show _ = _ from h.point f hf).trans (Polynomial.coeff_zero _)
    · intro i j hij
      dsimp only [y]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : w r ≤ w i
      · rw [hlow i r hr, zero_mul]
      have hlt : w j < w r := lt_of_le_of_lt hij (not_le.mp hr)
      have hne : r ≠ j := fun e => (ne_of_lt hlt) (congrArg w e.symm)
      rw [he.back r j hlt.le, Matrix.one_apply_ne hne, mul_zero]
    · have hrel : x.map (Polynomial.C.comp a) = line (x.map a) 0 := by
        ext i j
        simp [line]
      intro i j hij
      have h' : cf 1 (line u du * x.map (Polynomial.C.comp a) * line v dv) i j = 0 :=
        (show _ = _ from h.high i j hij).trans (Polynomial.coeff_zero _)
      rw [hrel, cf_mul_one, cf_mul_zero, cf_mul_one, cf_line_zero, cf_line_zero,
        cf_line_zero, cf_line_one, cf_line_one, cf_line_one, Matrix.mul_zero, zero_add] at h'
      rw [← hdu, hdv, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc y,
        Matrix.mul_assoc y, add_comm, ← sub_eq_add_neg] at h'
      exact h'
  rw [← hdu, hdv, hy, Matrix.zero_mul, Matrix.mul_zero, neg_zero]
  exact ⟨rfl,rfl⟩

end WN
end

namespace WN

open WY

variable {E : Type} [Field E] {n : ℕ} {w : Fin n → ℤ} {u q : M E n}

def Lower (w : Fin n → ℤ) (u : M E n) : Prop :=
  ∀ i j, w j ≤ w i → u i j = (1 : M E n) i j

theorem Lower.tri (hu : Lower w u) : u.BlockTriangular w := by
  intro i j hij
  have hne : i ≠ j := fun e => (ne_of_lt hij) (congrArg w e.symm)
  rw [hu _ _ hij.le, Matrix.one_apply_ne hne]

theorem Lower.unit (hu : Lower w u) : IsUnit u := by
  have hd : u.det = 1 := by
    rw [hu.tri.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have he : u.toSquareBlock w a = 1 := by
      ext i j
      change u i.val j.val = _
      rw [hu _ _ (le_of_eq (j.property.trans i.property.symm))]
      simp [Matrix.one_apply, Subtype.val_inj]
    rw [he, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det, hd]
  exact isUnit_one

theorem Lower.inv (hu : Lower w u) : Lower w u⁻¹ := by
  let _ := hu.unit.invertible
  have ht := Matrix.blockTriangular_inv_of_blockTriangular hu.tri
  intro i j hij
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu.unit
  calc
    u⁻¹ i j = ((1 : M E n)*u⁻¹) i j := by rw [Matrix.one_mul]
    _ = (u*u⁻¹) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : w t ≤ w i
      · rw [hu _ _ h]
      · have htj : w j < w t := lt_of_le_of_lt hij (not_le.mp h)
        rw [ht htj, mul_zero, mul_zero]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hd]

theorem High.inv (hq : High w 0 q) (hu : IsUnit q) : High w 0 q⁻¹ := by
  let _ := hu.invertible
  have ht : q.BlockTriangular (fun i => -w i) := by
    intro i j hij
    exact hq i j (sub_neg.mpr (neg_lt_neg_iff.mp hij))
  have hi := Matrix.blockTriangular_inv_of_blockTriangular ht
  intro i j hij
  exact hi (neg_lt_neg (sub_neg.mp hij))

theorem High.mul {a b : ℤ} {x y : M E n} (hx : High w a x) (hy : High w b y) :
    High w (a+b) (x*y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : w i - w t < a
  · rw [hx _ _ h, zero_mul]
  rw [hy t j (by omega), mul_zero]

theorem High.conj {c : ℤ} {x : M E n} (hx : High w c x) (hq : High w 0 q)
    (hu : IsUnit q) : High w c (q*x*q⁻¹) := by
  simpa only [zero_add, add_zero] using (hq.mul hx).mul (hq.inv hu)

end WN

namespace WN.Word

open WY

variable {E : Type} [Field E] {n d : ℕ} {w : Fin n → ℤ} {u q : M E n}

theorem step_diag (hu : Lower w u) (i : Key n) : step u i i = 1 := by
  rcases i with _|⟨i,j⟩
  · rfl
  · simp [step, hu i i le_rfl]

theorem step_lower (hu : Lower w u) {i j : Key n} (h : step u i j ≠ 0) :
    i = j ∨ wt w i < wt w j := by
  rcases i with _|⟨i,c⟩ <;> rcases j with _|⟨r,s⟩
  · exact Or.inl rfl
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  · by_cases h' : w i < w r
    · exact Or.inr h'
    have h'' : c = s ∧ i = r := by
      simpa [step, hu i r (not_lt.mp h'), Matrix.one_apply] using h
    exact Or.inl (by rw [h''.1, h''.2])

theorem step_high (hq : High w 0 q) {i j : Key n} (h : step q i j ≠ 0) :
    wt w j ≤ wt w i := by
  rcases i with _|⟨i,c⟩ <;> rcases j with _|⟨r,s⟩
  · exact le_rfl
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  · change w r ≤ w i
    by_contra! h'
    exact h (by simp [step, hq i r (sub_neg.mpr h')])

theorem actM_diag (hu : Lower w u) (I : W n d) : actM d u I I = 1 := by
  change ∏ i, step u (I i) (I i) = 1
  exact Finset.prod_eq_one fun i _ => step_diag hu (I i)

theorem actM_lower (hu : Lower w u) {I J : W n d} (h : actM d u I J ≠ 0) :
    I = J ∨ weight w I < weight w J := by
  change ∏ i, step u (I i) (J i) ≠ 0 at h
  have h' (i) : I i = J i ∨ wt w (I i) < wt w (J i) :=
    step_lower hu (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  by_cases he : I = J
  · exact Or.inl he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine Or.inr (Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, (h' i).resolve_left hi⟩)
  intro j _
  rcases h' j with hj | hj
  · rw [hj]
  · exact hj.le

theorem actM_high (hq : High w 0 q) {I J : W n d} (h : actM d q I J ≠ 0) :
    weight w J ≤ weight w I := by
  change ∏ i, step q (I i) (J i) ≠ 0 at h
  exact Finset.sum_le_sum fun i hi => step_high hq (Finset.prod_ne_zero_iff.mp h i hi)

theorem upper_lower (hu : Lower w u) (a : ℤ) (x : W n d → E) :
    upper (weight w) a (act d u (upper (weight w) a x)) = upper (weight w) a (act d u x) := by
  funext I
  rw [upper_apply, upper_apply]
  split
  · rename_i h
    rw [act_apply, act_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hm : actM d u I J = 0
    · rw [hm, zero_mul, zero_mul]
    have hJ : a ≤ weight w J := by
      rcases actM_lower hu hm with rfl | h'
      · exact h
      · exact h.trans h'.le
    rw [upper_apply, ite_eq_left hJ]
  · rfl

theorem upper_level (hu : Lower w u) (a : ℤ) (x : W n d → E) :
    upper (weight w) a (act d u (level (weight w) a x)) = level (weight w) a x := by
  funext I
  rw [upper_apply]
  split
  · rename_i h
    rw [act_apply, Finset.sum_eq_single_of_mem I (Finset.mem_univ I),
      actM_diag hu, one_mul]
    intro J _ hJ
    by_cases hm : actM d u I J = 0
    · rw [hm, zero_mul]
    have hgt := (actM_lower hu hm).resolve_left (Ne.symm hJ)
    simp [level, ne_of_gt (lt_of_le_of_lt h hgt)]
  · rename_i h
    simp [level, ne_of_lt (not_le.mp h)]

theorem upper_high (hq : High w 0 q) (a : ℤ) (x : W n d → E) :
    upper (weight w) a (act d q (upper (weight w) a x)) = act d q (upper (weight w) a x) := by
  funext I
  rw [upper_apply]
  split
  · rfl
  · rename_i h
    symm
    rw [act_apply]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hm : actM d q I J = 0
    · rw [hm, zero_mul]
    have h' : ¬ a ≤ weight w J := fun hj => h (hj.trans (actM_high hq hm))
    rw [upper_apply, ite_eq_right h', mul_zero]

end WN.Word

namespace WN

open WY

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

theorem one_point (E : Type) [Field E] [Algebra k E] (h : GroupData G) :
    WG.point G (1 : M E n) := by
  have e := WG.point_map (WG.rational_point h.one) (Algebra.ofId k E)
  rwa [Matrix.map_one _ (map_zero _) (map_one _)] at e

theorem factor_eq {g q u : M E n} (hg : IsUnit g) (e : q*g = u) : q = u*g⁻¹ := by
  rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg),
    Matrix.mul_one]

namespace Word

theorem V_mem {x : M E n} (hx : WG.point G x) (d : ℕ) :
    V d x ∈ space G E d := Submodule.subset_span ⟨x,hx,rfl⟩

theorem map_factor (h : GroupData G) {a b c : M E n} (hc : WG.point G c)
    (e : a = b*c) (d : ℕ) :
    (space G E d).map (act d a) ≤ (space G E d).map (act d b) := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨V d (c*x),V_mem (WG.point_mul h hc hx) _,?_⟩
  change act d b (V d (c*x)) = act d a (V d x)
  rw [act_V, act_V, e, Matrix.mul_assoc]

theorem inverse_action {q : M E n} (hq : IsUnit q) (d : ℕ) (x : W n d → E)
    (hx : x ∈ space G E d) : act d q⁻¹ (act d q x) = x := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,_,rfl⟩ := hv
    rw [act_V, act_V, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hq), Matrix.one_mul]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx]

theorem scale {d : ℕ} (w : Fin n → ℤ) (t : kˣ) (x : M E n) (I : W n d) :
    V d ((pt w t).map (algebraMap k E) * x) I =
      algebraMap k E (↑(t ^ weight w I) : k) * V d x I := by
  have hval (i : Key n) : val ((pt w t).map (algebraMap k E) * x) i =
      algebraMap k E (↑(t ^ wt w i) : k) * val x i := by
    rcases i with _|⟨i,j⟩
    · simp [val,wt]
    · simp [val,wt,pt,Matrix.diagonal_map (map_zero (algebraMap k E)), Matrix.diagonal_mul]
  have hprod (s : Finset (Fin d)) :
      (∏ i ∈ s, algebraMap k E (↑(t ^ wt w (I i)) : k)) =
      algebraMap k E (↑(t ^ (∑ i ∈ s, wt w (I i))) : k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, Units.val_mul, map_mul]
  simp only [V,hval,Finset.prod_mul_distrib,hprod,weight]

theorem space_level [Infinite k] (h : GroupData G) (hw : co G w) (d : ℕ)
    (a : ℤ) (x : W n d → E) (hx : x ∈ space G E d) :
    level (weight w) a x ∈ space G E d := by
  refine level_mem_of_torus (k := k) (weight w) _ ?_ a x hx
  intro v hv t
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    have he := V_mem (WG.point_left h (hw t) hx) d
    rwa [show V d ((pt w t).map (algebraMap k E) * x) =
      (fun I => algebraMap k E (↑(t ^ weight w I) : k) * V d x I) from funext (scale w t x)] at he
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact (space G E d).zero_mem
  | add _ _ _ _ hx hy =>
    simpa only [Pi.add_apply, mul_add, Pi.add_def] using (space G E d).add_mem hx hy
  | smul c _ _ hx =>
    simpa only [Pi.smul_apply, Pi.smul_def, smul_eq_mul, mul_left_comm _ c]
      using (space G E d).smul_mem c hx

end Word

open Word

/-- In a triangular factorization, both factors belong to the algebraic group.
The proof uses only the action on tensors of bounded degree. -/
theorem triangular_point [Infinite k] (h : GroupData G) (hw : co G w)
    (g q u : M E n) (hg : WG.point G g) (hg' : IsUnit g)
    (hq : High w 0 q) (hu : Lower w u) (he : q*g = u) : WG.point G u := by
  have e := factor_eq hg' he
  have hq' : IsUnit q := by rw [e]; exact hu.unit.mul (Matrix.isUnit_nonsing_inv_iff.mpr hg')
  refine space_point fun d => ?_
  have himage : (space G E d).map (act d u) = (space G E d).map (act d q) :=
    le_antisymm (map_factor h hg he.symm d) (map_factor h (WG.point_inv h hg hg') e d)
  have hst := triangular_stable (weight w) (space G E d) (act d u) (act d q) (act d q⁻¹)
    (space_level h hw d) himage (inverse_action hq' d)
    (upper_lower hu) (upper_level hu) (upper_high hq)
  rw [← hst]
  exact ⟨V d 1,V_mem (one_point E h) d,by rw [act_V,Matrix.mul_one]⟩

end WN

noncomputable section
namespace WN

open WY

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

abbrev Cut (w : Fin n → ℤ) (i : Fin n) := {j : Fin n // w j ≤ w i}
def incl (w : Fin n → ℤ) (i : Fin n) : Cut w i → Fin n := Subtype.val

def principal {R : Type} (w : Fin n → ℤ) (i : Fin n) (g : M R n) :=
  g.submatrix (incl w i) (incl w i)

def OpenCell (w : Fin n → ℤ) (g : M E n) : Prop :=
  ∀ i, IsUnit (principal w i g).det

def reduce (w : Fin n → ℤ) (g : M E n) : M E n :=
  Matrix.of fun i j => if h : w j ≤ w i then
    (principal w i g)⁻¹ ⟨i, le_rfl⟩ ⟨j,h⟩ else 0

theorem reduce_high (w : Fin n → ℤ) (g : M E n) : High w 0 (reduce w g) := by
  intro i j h
  simp [reduce, not_le.mpr (sub_neg.mp h)]

theorem reduce_lower {g : M E n} (hc : OpenCell w g) : Lower w (reduce w g * g) := by
  intro i j hij
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun t => w t ≤ w i)]
  have hzero : ∑ t : {t : Fin n // ¬ w t ≤ w i}, reduce w g i t.val * g t.val j = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [reduce,t.property]
  rw [hzero, add_zero]
  calc
    _ = ((principal w i g)⁻¹ * principal w i g) ⟨i,le_rfl⟩ ⟨j,hij⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [reduce,t.property,principal,incl]
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ (hc i)]
      simp [Matrix.one_apply]

theorem big_cell [Infinite k] (h : GroupData G) (hw : co G w)
    (g : M E n) (hg : WG.point G g) (hg' : IsUnit g) (hc : OpenCell w g) :
    ∃ q u : M E n, High w 0 q ∧ Lower w u ∧ q*g = u ∧ IsUnit q ∧ IsUnit u ∧
      WG.point G q ∧ WG.point G u := by
  let q := reduce w g
  let u := q*g
  have hq : High w 0 q := reduce_high w g
  have hu : Lower w u := reduce_lower hc
  have hu' := triangular_point h hw g q u hg hg' hq hu rfl
  have e : q = u*g⁻¹ := factor_eq hg' rfl
  refine ⟨q,u,hq,hu,rfl,?_,hu.unit,?_,hu'⟩
  · rw [e]
    exact hu.unit.mul (Matrix.isUnit_nonsing_inv_iff.mpr hg')
  · rw [e]
    exact WG.point_mul h hu' (WG.point_inv h hg hg')

end WN
end

noncomputable section
namespace WN

open WY

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

def cellPoly (w : Fin n → ℤ) (g : M E n) : WG.P E n :=
  ∏ i, (principal w i (g.map MvPolynomial.C * WG.genericMatrix E n)).det

theorem cellPoly_eval (w : Fin n → ℤ) (g x : M E n) :
    MvPolynomial.eval (WG.coords x) (cellPoly w g) = ∏ i, (principal w i (g*x)).det := by
  let φ := MvPolynomial.eval (WG.coords x)
  have hg : (g.map (MvPolynomial.C : E →+* WG.P E n)).map φ = g := by
    ext i j
    simp [φ]
  have hx : (WG.genericMatrix E n).map φ = x := by
    ext i j
    simp [WG.genericMatrix,φ,WG.coords]
  change φ _ = _
  rw [cellPoly,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RingHom.map_det]
  have hsub (a : M (WG.P E n) n) :
      φ.mapMatrix (principal w i a) = principal w i (a.map φ) := rfl
  rw [hsub,Matrix.map_mul,hg,hx]

theorem open_cell_one (w : Fin n → ℤ) : OpenCell w (1 : M E n) := by
  intro i
  have he : principal w i (1 : M E n) = 1 := by
    ext a b
    simp [principal,incl,Matrix.one_apply,Subtype.val_inj]
  rw [he,Matrix.det_one]
  exact isUnit_one

theorem cell_open (w : Fin n → ℤ) (g x : M E n) :
    MvPolynomial.eval (WG.coords x) (cellPoly w g) ≠ 0 ↔ OpenCell w (g*x) := by
  rw [cellPoly_eval, Finset.prod_ne_zero_iff]
  simp [OpenCell,isUnit_iff_ne_zero]

/-- Move a geometric point to the open chart by a rational right translation. -/
theorem move_open (h : GroupData G) (w : Fin n → ℤ)
    (g : M E n) (hg : WG.point G g) (hg' : IsUnit g) :
    ∃ x ∈ G, OpenCell w (g * x.map (algebraMap k E)) := by
  by_contra! he
  have hbad (x : M k n) (hx : x ∈ G) :
      MvPolynomial.eval (WG.coords (x.map (algebraMap k E))) (cellPoly w g) = 0 := by
    by_contra hne
    exact he x hx ((cell_open w g _).mp hne)
  have good : OpenCell w (g*g⁻¹) := by
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg')]
    exact open_cell_one w
  exact (cell_open w g _).mpr good
    (extend_vanishing G _ (WG.point_inv h hg hg') _ hbad)

end WN
end

noncomputable section
namespace WN

open WY

variable {k E R : Type} [Field k] [Field E] [CommRing R] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

def minor (w : Fin n → ℤ) (x : M R n) := ∏ i, (principal w i x).det

theorem minor_ne {g : M E n} : minor w g ≠ 0 ↔ OpenCell w g := by
  simp [minor,OpenCell,Finset.prod_ne_zero_iff,isUnit_iff_ne_zero]

theorem minor_one (w : Fin n → ℤ) : minor w (1 : M R n) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have he : principal w i (1 : M R n) = 1 := by
    ext a b
    simp [principal,incl,Matrix.one_apply,Subtype.val_inj]
  rw [he,Matrix.det_one]

theorem map_minor {S : Type} [CommRing S] (φ : R →+* S) (w : Fin n → ℤ) (x : M R n) :
    φ (minor w x) = minor w (x.map φ) := by
  rw [minor,minor,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RingHom.map_det]
  rfl

theorem High.principal_mul {p : M E n} (hp : High w 0 p) (i : Fin n) (x : M E n) :
    principal w i (p*x) = principal w i p * principal w i x := by
  ext r s
  change (p*x) r.val s.val = _
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun t => w t ≤ w i)]
  have hzero : ∑ t : {t : Fin n // ¬ w t ≤ w i}, p r.val t.val * x t.val s.val = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hp _ _ (sub_neg.mpr (lt_of_le_of_lt r.property (not_le.mp t.property))), zero_mul]
  rw [hzero,add_zero]
  rfl

theorem High.minor_mul {p : M E n} (hp : High w 0 p) (x : M E n) :
    minor w (p*x) = minor w p * minor w x := by
  simp only [minor,hp.principal_mul,Matrix.det_mul,Finset.prod_mul_distrib]

theorem High.minor_unit {p : M E n} (hp : High w 0 p) (hu : IsUnit p) :
    minor w p ≠ 0 := by
  have he := hp.minor_mul p⁻¹
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det p).mp hu), minor_one] at he
  intro h
  rw [h,zero_mul] at he
  exact one_ne_zero he

theorem High.minor_inv {p : M E n} (hp : High w 0 p) (hu : IsUnit p) :
    minor w p⁻¹ = (minor w p)⁻¹ := by
  have he := hp.minor_mul p⁻¹
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det p).mp hu), minor_one] at he
  exact (inv_eq_of_mul_eq_one_right he.symm).symm

theorem Lower.minor_eq_one {u : M E n} (hu : Lower w u) : minor w u = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have htri : (principal w i u).BlockTriangular (fun j => w j.val) :=
    fun {_ _} hij => hu.tri hij
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have he : (principal w i u).toSquareBlock (fun j => w j.val) a = 1 := by
    ext r s
    change u r.val.val s.val.val = _
    rw [hu _ _ (le_of_eq (s.property.trans r.property.symm))]
    simp [Matrix.one_apply,Subtype.val_inj]
  rw [he,Matrix.det_one]

theorem normal_row [Infinite k] (h : GroupData G) (hw : co G w)
    {z : M k n} (hz : normal G z) {i j r : Fin n} (hij : z i j ≠ 0) (hir : z i r ≠ 0) :
    w j = w r := by
  apply zpow_eq_ext (k := k)
  intro c
  let d := z * pt w c * z⁻¹
  have hd : diag d := (hz.2.1 _ ⟨hw c,pt_diag _ _⟩).2
  have he : d * z = z * pt w c := by
    dsimp only [d]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (h.det hz.1), Matrix.mul_one]
  rw [diag_eq hd] at he
  have hv (s : Fin n) (hs : z i s ≠ 0) : d i i = (↑(c ^ w s) : k) := by
    have e := congrArg (fun a : M k n => a i s) he
    change (Matrix.diagonal (fun i => d i i) * z) i s = (z * pt w c) i s at e
    rw [Matrix.diagonal_mul,pt,Matrix.mul_diagonal,mul_comm (z i s)] at e
    exact mul_right_cancel₀ hs e
  exact (hv _ hij).symm.trans (hv _ hir)

theorem normal_high [Infinite k] (h : GroupData G) (hw : co G w)
    {z : M k n} (hz : normal G z) (he : minor w z ≠ 0) : High w 0 z := by
  intro i j hij
  by_contra hne
  let r : Cut w i := ⟨i,le_rfl⟩
  have hrow (s : Cut w i) : principal w i z r s = 0 := by
    by_contra h'
    have eq := normal_row h hw hz hne (show z i s.val ≠ 0 from h')
    exact (not_le.mpr (sub_neg.mp hij)) (eq ▸ s.property)
  have hrr := congrArg (fun a : Matrix (Cut w i) (Cut w i) k => a r r)
    (Matrix.mul_nonsing_inv _ (minor_ne.mp he i))
  simp [Matrix.mul_apply,hrow] at hrr

end WN
end

namespace WN

open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

def Bruhat (G : Set (M k n)) (w : Fin n → ℤ) : Prop :=
  ∀ g ∈ G, ∃ p q z : M k n, p ∈ G ∧ q ∈ G ∧ High w 0 p ∧ High w 0 q ∧
    normal G z ∧ g = p*z*q

/-- On the negative cell, the translates of the product of the principal
minors separate the origin from every other point. -/
theorem minor_separates [Infinite k] (h : GroupData G) (hw : co G w)
    (hb : Bruhat G w) {u : M k n} (hu : u ∈ G) (hl : Lower w u)
    (hf : ∀ t ∈ G, minor w (u*t) = minor w t) : u = 1 := by
  obtain ⟨p,q,z,hp,hq,hp',hq',hz,hu'⟩ := hb u hu
  have hm := hf q⁻¹ (h.group _ hq).2.1
  rw [hu', Matrix.mul_assoc (p*z), Matrix.mul_nonsing_inv _ (h.det hq), Matrix.mul_one,
    hp'.minor_mul] at hm
  have hnon := (hq'.inv (h.group _ hq).1).minor_unit
    (Matrix.isUnit_nonsing_inv_iff.mpr (h.group _ hq).1)
  have hz' : minor w z ≠ 0 := fun he => hnon (by rw [← hm,he,mul_zero])
  have hhi : High w 0 u := by
    rw [hu']
    exact (hp'.mul (normal_high h hw hz hz')).mul hq'
  ext i j
  by_cases hj : w j ≤ w i
  · exact hl i j hj
  · have ne : i ≠ j := fun e => (ne_of_lt (not_le.mp hj)) (congrArg w e)
    rw [hhi i j (sub_neg.mpr (not_le.mp hj)), Matrix.one_apply_ne ne]

end WN

noncomputable section
namespace WG
open WY WN

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem norm_weights [Infinite k] (h : GroupData G) (hw : co G w)
    {z : M k n} (hz : normal G z) {i j : Fin n} (hij : z i j ≠ 0) :
    (∀ l, z i l ≠ 0 → w l = w j) ∧ (∀ l, z l j ≠ 0 → w l = w i) := by
  let a : Norm G := ⟨z,hz⟩
  have eq (t : Torus G) (i j : Fin n) (hne : z i j ≠ 0) :
      (onT h a t).val i i = t.val j j := by
    have e := normal_coord h a t i j hne
    rw [← coord_spec] at e
    exact e
  constructor
  · intro l hl
    apply zpow_eq_ext (k := k)
    intro c
    let t := coPt (⟨w,hw⟩ : Co G) c
    simpa only [t,coPt,pt,Matrix.diagonal_apply_eq] using (eq t i l hl).symm.trans (eq t i j hij)
  · intro l hl
    apply zpow_eq_ext (k := k)
    intro c
    let t := coPt (⟨w,hw⟩ : Co G) c
    obtain ⟨s,hs⟩ := (onT h a).surjective t
    have e := (eq s l j hl).trans (eq s i j hij).symm
    rw [hs] at e
    simpa only [t,coPt,pt,Matrix.diagonal_apply_eq] using e

theorem high_diag_conj {x a b : M k n} (hx : diag x)
    (he : ∀ i j, w i = w j → x i i = x j j)
    (ha : High w 0 a) (hb : High w 0 b) (hab : a*b = 1)
    (i j : Fin n) (hij : w i = w j) : (a*x*b) i j = x i j := by
  rw [diag_eq hx]
  conv_rhs => rw [← Matrix.mul_one (Matrix.diagonal _), ← hab]
  rw [Matrix.diagonal_mul,Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal]
  rcases lt_trichotomy (w i) (w l) with h|h|h
  · simp [ha i l (by omega)]
  · rw [he i l h,mul_comm (a i l),mul_assoc]
  · simp [hb l j (by omega)]

theorem comm_high [Infinite k] (h : GroupData G) (hw : co G w) (hb : Bruhat G w)
    {x : M k n} (hx : diag x)
    (he : ∀ i j, w i = w j → x i i = x j j)
    (hz : ∀ z, normal G z → Commute z x → block w z)
    {g : M k n} (hg : g ∈ G) (hcomm : Commute g x) : High w 0 g := by
  obtain ⟨a,b,z,ha,hb,ha',hb',hn,rfl⟩ := hb g hg
  have e : a⁻¹*x*a*z = z*(b*x*b⁻¹) := by
    have e := congrArg (fun u => a⁻¹ * u * b⁻¹) hcomm.eq
    simp only [Matrix.mul_assoc] at e ⊢
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (h.det ha),
      Matrix.mul_nonsing_inv _ (h.det hb),Matrix.mul_one] at e
    exact e.symm
  have hzx : Commute z x := by
    rw [diag_comm hx]
    intro i j hij
    obtain ⟨hr,hc⟩ := norm_weights h hw hn hij
    have ez : (x*z) i j = (z*x) i j := by
      calc
        _ = (a⁻¹*x*a*z) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : z l j = 0
          · simp [hl]
          rw [high_diag_conj hx he (ha'.inv (h.group _ ha).1) ha'
            (Matrix.nonsing_inv_mul _ (h.det ha)) i l (hc l hl).symm]
        _ = _ := by
          rw [e,Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : z i l = 0
          · simp [hl]
          rw [high_diag_conj hx he hb' (hb'.inv (h.group _ hb).1)
            (Matrix.mul_nonsing_inv _ (h.det hb)) l j (hr l hl)]
    rw [diag_eq hx, Matrix.diagonal_mul, Matrix.mul_diagonal,mul_comm (z i j)] at ez
    exact mul_right_cancel₀ hij ez
  have hz' : High w 0 z := fun i j hlt => hz z hn hzx i j (by omega)
  exact (ha'.mul hz').mul hb'

theorem cent_of_bruhat [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {p : ℕ} [CharP k p] (hp : ¬ p ∣ Nat.card ↥(W G))
    (hb : ∀ w, co G w → Bruhat G w)
    {x : M k n} (hl : lie G x) (hx : diag x) :
    ∃ w, co G w ∧ (∀ g ∈ G, Commute g x ↔ block w g) ∧
      ∀ y, lie G y → (Commute y x ↔ block w y) := by
  obtain ⟨w,hw,h₁,h₂,_⟩ := normalizer_lift h hi hc ht hm hp hl hx
  refine ⟨w,hw,central_criterion h hi hc hl hx ?_ h₁⟩
  have he (i j : Fin n) (e : w i = w j) : x i i = x j j := by
    let y : M k n := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
    have hy : block w y := by
      intro a b hab
      change (if a = i ∧ b = j then (1 : k) else 0) = 0
      exact ite_eq_right (fun h => hab (by rw [h.1,h.2,e]))
    exact (diag_comm hx).mp (h₁ y hy) i j (by simp [y])
  intro g hg hgx i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact comm_high h hw (hb w hw) hx he h₂ hg hgx i j (sub_neg.mpr hlt)
  · have hw' := h.co_neg hw
    exact comm_high h hw' (hb _ hw') hx
      (fun a b e => he a b (neg_injective e))
      (fun z hn hz a b e => h₂ z hn hz a b (fun r => e (congrArg Neg.neg r)))
      hg hgx i j (sub_neg.mpr (neg_lt_neg hlt))

end WG
end

namespace WN

open WY MvPolynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

theorem finite_values (G : Set (M k n)) (p : WG.P L n) :
    (Submodule.span k ((fun t : M k n => eval (WG.coords (t.map (algebraMap k L))) p) '' G)).FG := by
  let b := Module.Free.chooseBasis k L
  obtain ⟨s,f,hf⟩ := expansion b p
  have hF : FiniteDimensional k (Submodule.span k (b '' (s : Set _))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (s.finite_toSet.image _))
  refine Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span k (b '' (s : Set _))) (Submodule.span_le.mpr ?_))
  rintro _ ⟨t,ht,rfl⟩
  dsimp only
  rw [hf s le_rfl]
  refine Submodule.sum_mem _ fun i hi => ?_
  have he : b i * aeval (WG.coords (t.map (algebraMap k L))) (f i) =
      (eval (WG.coords t) (f i)) • b i := by
    rw [Algebra.smul_def, mul_comm, eval₂_comp, aeval_def]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem finite_max (V : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ V)
    (S : Set L) (hS : (Submodule.span k S).FG) (hne : ∃ x ∈ S, x ≠ 0) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ z ∈ S, ∃ c : V, (c : L) * y = z := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hS
  obtain ⟨x,hx,hx'⟩ := hne
  have hss : s.Nonempty := by
    by_contra hempty
    have h : x ∈ Submodule.span k S := Submodule.subset_span hx
    rw [he,Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, Submodule.span_empty,
      Submodule.mem_bot] at h
    exact hx' h
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image s V.valuation hss
  have hdiv (z : L) (hz : z ∈ S) : ∃ c : V, (c : L) * y = z := by
    have hm : z ∈ Submodule.span k S := Submodule.subset_span hz
    clear hz
    rw [he] at hm
    induction hm using Submodule.span_induction with
    | mem t ht => exact (V.valuation_le_iff t y).mp (hmax _ ht)
    | zero => exact ⟨0,zero_mul _⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := hv
      exact ⟨a+b,add_mul _ _ _⟩
    | smul c u _ hu =>
      obtain ⟨a,rfl⟩ := hu
      rw [Algebra.smul_def]
      exact ⟨(⟨algebraMap k L c,hk c⟩ : V)*a, mul_assoc _ _ _⟩
  refine ⟨y, hs hy, ?_, hdiv⟩
  obtain ⟨c,hc⟩ := hdiv x hx
  exact fun h => hx' (hc.symm.trans (by rw [h,mul_zero]))

theorem maximal_minor (h : GroupData G) (V : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ V) (w : Fin n → ℤ)
    (g : M L n) (hg : WG.point G g) (hg' : IsUnit g) :
    ∃ z ∈ G, OpenCell w (g*z.map (algebraMap k L)) ∧
      ∀ s ∈ G, ∃ c : V, (c : L) * minor w (g*z.map (algebraMap k L)) =
        minor w (g*s.map (algebraMap k L)) := by
  let S := (fun t : M k n => minor w (g*t.map (algebraMap k L))) '' G
  have hf : (Submodule.span k S).FG := by
    have e := finite_values G (cellPoly w g)
    simpa only [cellPoly_eval, S, minor] using e
  obtain ⟨t,ht,ht'⟩ := move_open h w g hg hg'
  obtain ⟨_,⟨z,hz,rfl⟩,hne,hmax⟩ :=
    finite_max V hk S hf ⟨_,⟨t,ht,rfl⟩, minor_ne.mpr ht'⟩
  exact ⟨z,hz,minor_ne.mp hne,fun s hs => hmax _ ⟨s,hs,rfl⟩⟩

theorem integral_minors [Infinite k] (h : GroupData G) (hw : co G w)
    (V : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ V)
    (g : M L n) (hg : WG.point G g) (hg' : IsUnit g) :
    ∃ z ∈ G, ∃ q u : M L n, High w 0 q ∧ Lower w u ∧
      q * (g*z.map (algebraMap k L)) = u ∧ IsUnit q ∧ WG.point G u ∧
      ∀ s ∈ G, minor w (u*s.map (algebraMap k L)) ∈ V := by
  obtain ⟨z,hz,hz',hmax⟩ := maximal_minor h V hk w g hg hg'
  have hgz := WG.point_right h hz hg
  have hu' := hg'.mul ((h.group _ hz).1.map (algebraMap k L).mapMatrix)
  obtain ⟨q,u,hq,hu,e,hq',_,_,huP⟩ := big_cell h hw _ hgz hu' hz'
  refine ⟨z,hz,q,u,hq,hu,e,hq',huP,fun s hs => ?_⟩
  obtain ⟨c,hc⟩ := hmax (z*s) ((h.group _ hz).2.2 _ hs)
  have he : minor w q * minor w (g*z.map (algebraMap k L)) = 1 := by
    rw [← hq.minor_mul,e,hu.minor_eq_one]
  rw [← e, Matrix.mul_assoc q, hq.minor_mul,Matrix.mul_assoc g,← Matrix.map_mul, ← hc,
    mul_left_comm, he, mul_one]
  exact c.property

end WN

namespace WN

open Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem integral_interpolation (V : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ V) (p : L[X]) (S : Set k) (hS : S.Infinite)
    (h : ∀ c ∈ S, p.eval (algebraMap k L c) ∈ V) (t : L) (ht : t ∈ V) :
    p.eval t ∈ V ∧ ∃ b ∈ V, p.eval t - p.eval 0 = b*t := by
  obtain ⟨d,hd⟩ := (show ∃ d : ℕ, p.natDegree ≤ d from ⟨p.natDegree,le_rfl⟩)
  induction d using Nat.strong_induction_on generalizing p S with
  | ind d ih =>
    obtain ⟨a,ha⟩ := hS.nonempty
    let c := algebraMap k L a
    have hca : p.eval c ∈ V := h a ha
    obtain ⟨q,he⟩ :=
      (show X - C c ∣ p - C (p.eval c) from X_sub_C_dvd_sub_C_eval)
    have ev (r : L) : p.eval r - p.eval c = (r-c)*q.eval r := by
      have e := congrArg (Polynomial.eval r) he
      simpa only [eval_sub,eval_mul,eval_C,eval_X] using e
    by_cases hq : q = 0
    · have hv (r : L) : p.eval r = p.eval c := by
        apply sub_eq_zero.mp
        rw [ev,hq,eval_zero,mul_zero]
      rw [hv t,hv 0,sub_self]
      exact ⟨hca,0,V.zero_mem,(zero_mul _).symm⟩
    have hdq : q.natDegree < d := by
      have e := congrArg Polynomial.natDegree he
      rw [natDegree_sub_C, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at e
      omega
    have hs (b) (hb : b ∈ S \ {a}) : q.eval (algebraMap k L b) ∈ V := by
      have hne : algebraMap k L b - c ≠ 0 :=
        sub_ne_zero.mpr (fun e => hb.2 ((algebraMap k L).injective e))
      have hinv : (algebraMap k L b - c)⁻¹ ∈ V := by
        change (algebraMap k L b - algebraMap k L a)⁻¹ ∈ V
        rw [← map_sub, ← map_inv₀]
        exact hk _
      have e := V.toSubring.mul_mem hinv (V.sub_mem (h b hb.1) hca)
      rwa [ev,inv_mul_cancel_left₀ hne] at e
    obtain ⟨hqt,b,hb,heb⟩ := ih _ hdq q (S \ {a}) (hS.sdiff (Set.finite_singleton a)) hs le_rfl
    constructor
    · rw [← sub_add_cancel (p.eval t) (p.eval c), ev]
      exact V.toSubring.add_mem (V.toSubring.mul_mem (V.sub_mem ht (hk a)) hqt) hca
    · refine ⟨q.eval t - c*b, V.sub_mem hqt (V.toSubring.mul_mem (hk a) hb), ?_⟩
      calc
        _ = (p.eval t - p.eval c) - (p.eval 0 - p.eval c) := by ring
        _ = (q.eval t - c*b)*t := by
          rw [ev,ev, show q.eval 0 = q.eval t - b*t from eq_sub_iff_add_eq.mpr
            ((add_comm _ _).trans (sub_eq_iff_eq_add.mp heb).symm)]
          ring

theorem interpolate_small [Infinite k] (V : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ V) (p : L[X])
    (h : ∀ c : kˣ, p.eval (algebraMap k L (c : k)) ∈ V)
    (t : L) (ht : t ∈ V.nonunits) : p.eval t - p.eval 0 ∈ V.nonunits := by
  have ht' := V.mem_nonunits_iff.mp ht
  obtain ⟨_,b,hb,he⟩ := integral_interpolation V hk p ({0}ᶜ : Set k)
    (by simpa only [Set.sdiff_eq,Set.univ_inter] using Set.infinite_univ.sdiff (Set.finite_singleton (0 : k)))
    (fun c hc => h (Units.mk0 c hc)) t (V.mem_of_valuation_le_one _ ht'.le)
  exact V.mem_nonunits_iff.mpr (lt_of_le_of_lt ((V.valuation_le_iff _ _).mpr ⟨⟨b,hb⟩,he.symm⟩) ht')

end WN

noncomputable section
namespace WN

open WY Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {u : M L n}

def scaled (w : Fin n → ℤ) (u : M L n) (t : L) : M L n :=
  Matrix.of fun i j => u i j * t ^ (w j - w i).toNat

def curve (w : Fin n → ℤ) (u : M L n) : M L[X] n :=
  Matrix.of fun i j => C (u i j) * X ^ (w j - w i).toNat

theorem curve_eval (w : Fin n → ℤ) (u : M L n) (t : L) :
    (curve w u).map (evalRingHom t) = scaled w u t := by
  ext i j
  simp [curve,scaled]

theorem scaled_lower (hu : Lower w u) (t : L) : Lower w (scaled w u t) := by
  intro i j hij
  simp [scaled,Int.toNat_eq_zero.mpr (sub_nonpos.mpr hij),hu i j hij]

theorem scaled_zero (hu : Lower w u) : scaled w u 0 = 1 := by
  ext i j
  by_cases h : w j ≤ w i
  · exact scaled_lower hu _ i j h
  have hpos : 0 < (w j - w i).toNat := by omega
  have hne : i ≠ j := fun e => h (le_of_eq (congrArg w e.symm))
  simp [scaled, zero_pow hpos.ne', Matrix.one_apply_ne hne]

theorem scaled_base (hu : Lower w u) (c : kˣ) :
    scaled w u (algebraMap k L (c : k)) =
      (pt w c⁻¹).map (algebraMap k L) * u * (pt w c).map (algebraMap k L) := by
  ext i j
  simp only [scaled,Matrix.of_apply,pt,Matrix.diagonal_map (map_zero (algebraMap k L)),
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : w i ≤ w j
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h),
      zpow_sub, inv_zpow, Units.val_mul, map_mul]
    ring
  have hne : i ≠ j := fun e => h (le_of_eq (congrArg w e))
  rw [hu i j (not_le.mp h).le, Matrix.one_apply_ne hne, zero_mul, mul_zero, zero_mul]

theorem scaled_point [Infinite k] (h : GroupData G) (hw : co G w) (hu : Lower w u)
    (hp : WG.point G u) (t : L) : WG.point G (scaled w u t) := by
  intro f hf
  let p := MvPolynomial.eval₂ (C.comp (algebraMap k L)) (WG.coords (curve w u)) f
  have he (a : L) : p.eval a = WG.ev (scaled w u a) f := by
    change evalRingHom a (MvPolynomial.eval₂ _ _ _) = _
    rw [MvPolynomial.eval₂_comp_left, ← curve_eval]
    have hconst : (evalRingHom a).comp (C.comp (algebraMap k L)) = algebraMap k L := by
      ext
      simp
    rw [hconst]
    rfl
  have hp0 : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot ?_
    have hs := Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))
    refine (hs.image (algebraMap k L).injective.injOn).mono ?_
    rintro _ ⟨a,ha,rfl⟩
    let c := Units.mk0 a (show a ≠ 0 from ha.2)
    change p.eval (algebraMap k L (c : k)) = 0
    rw [he, scaled_base hu c]
    exact WG.point_right h (hw c) (WG.point_left h (hw c⁻¹) hp) f hf
  rw [← he, hp0, eval_zero]

theorem high_pt (w : Fin n → ℤ) (c : kˣ) :
    High w 0 ((pt w c).map (algebraMap k L)) := by
  intro i j hij
  have hne : i ≠ j := fun e => (ne_of_lt (sub_neg.mp hij)) (congrArg w e)
  rw [Matrix.map_apply,pt_diag _ _ i j hne,map_zero]

theorem scaled_minor [Infinite k] (h : GroupData G) (hw : co G w)
    (V : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ V) (hu : Lower w u)
    (hb : ∀ s ∈ G, minor w (u*s.map (algebraMap k L)) ∈ V)
    (t : L) (ht : t ∈ V.nonunits) (s : M k n) (hs : s ∈ G) :
    minor w (scaled w u t * s.map (algebraMap k L)) -
      minor w (s.map (algebraMap k L)) ∈ V.nonunits := by
  let x := s.map (algebraMap k L)
  let p := minor w (curve w u * x.map Polynomial.C)
  have he (a : L) : p.eval a = minor w (scaled w u a * x) := by
    change evalRingHom a (minor _ _) = _
    rw [map_minor,Matrix.map_mul,curve_eval]
    have hc : (x.map C).map (evalRingHom a) = x := by ext; simp
    rw [hc]
  have hi (c : kˣ) : p.eval (algebraMap k L (c : k)) ∈ V := by
    rw [he,scaled_base hu c, Matrix.mul_assoc, Matrix.mul_assoc,
      (high_pt w c⁻¹).minor_mul, ← map_minor]
    refine V.toSubring.mul_mem (hk _) ?_
    dsimp only [x]
    rw [← Matrix.map_mul]
    exact hb _ ((h.group _ (hw c)).2.2 _ hs)
  have hz := interpolate_small V hk p hi t ht
  rwa [he,he,scaled_zero hu,Matrix.one_mul] at hz

end WN
end

noncomputable section
namespace WN

open WY

variable {k E R S : Type} [Field k] [Field E] [CommRing R] [CommRing S] {n : ℕ}
    {G : Set (M k n)}

def On (G : Set (M k n)) (a : k →+* R) (u : M R n) : Prop :=
  ∀ f : WG.P k n, WG.zero G f → MvPolynomial.eval₂ a (WG.coords u) f = 0

def pts (G : Set (M k n)) (a : k →+* R) (u : M R n) : Prop :=
  IsUnit u ∧ On G a u

theorem On.map {a : k →+* R} {u : M R n} (hu : On G a u) (φ : R →+* S) :
    On G (φ.comp a) (u.map φ) := by
  intro f hf
  have e := congrArg φ (hu _ hf)
  rw [MvPolynomial.eval₂_comp_left, map_zero] at e
  exact e

theorem On.mul (h : GroupData G) {a : k →+* R} {u v : M R n}
    (hu : On G a u) (hv : On G a v) : On G a (u*v) := by
  let _ := a.toAlgebra
  exact WG.point_mul (B := R) (x := u) (y := v) h hu hv

theorem line_mul (u d v : M E n) :
    line u d * v.map Polynomial.C = line (u*v) (d*v) := by
  have hl (x y : M E n) :
      line x y = x.map Polynomial.C + (Polynomial.X : Polynomial E) • y.map Polynomial.C := by
    ext i j
    simp [line]
  rw [hl, hl, Matrix.add_mul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul]

theorem tangent_jet {a : k →+* E} {u : M E n} (hu : On G a u) (d : M E n) :
    TangentAt G a u d ↔
    On G ((WG.jet E 2).toRingHom.comp (Polynomial.C.comp a))
      ((line u d).map (WG.jet E 2).toRingHom) := by
  have hzero (f : WG.P k n) (hf : WG.zero G f) :
      (MvPolynomial.eval₂ (Polynomial.C.comp a) (WG.coords (line u d)) f).coeff 0 = 0 := by
    have hcoords : (Polynomial.evalRingHom (0 : E)) ∘ WG.coords (line u d) = WG.coords u := by
      funext j
      simp [WG.coords, line]
    have hconst : (Polynomial.evalRingHom (0 : E)).comp (Polynomial.C.comp a) = a := by
      ext
      simp
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change Polynomial.evalRingHom (0 : E) _ = 0
    rw [MvPolynomial.eval₂_comp_left, hcoords, hconst, hu f hf]
  have hj (f : WG.P k n) :
      MvPolynomial.eval₂ ((WG.jet E 2).toRingHom.comp (Polynomial.C.comp a))
        (WG.coords ((line u d).map (WG.jet E 2).toRingHom)) f = 0 ↔
      ∀ i < 2, (MvPolynomial.eval₂ (Polynomial.C.comp a)
        (WG.coords (line u d)) f).coeff i = 0 := by
    rw [← Polynomial.X_pow_dvd_iff, ← WG.jet_zero]
    change _ ↔ (WG.jet E 2).toRingHom _ = 0
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  constructor
  · intro hd f hf
    apply (hj f).mpr
    intro i hi
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl|rfl
    · exact hzero _ hf
    · exact hd _ hf
  · intro hd f hf
    exact (hj f).mp (hd _ hf) 1 (by decide)

theorem tangent_translate (h : GroupData G) {a : k →+* E} {u v y : M E n}
    (hu : On G a u) (hv : On G a v) (huv : u*v = 1)
    (hd : TangentAt G a u (y*u)) : TangentAt G a 1 y := by
  let φ := (WG.jet E 2).toRingHom
  have hj := On.mul h ((tangent_jet hu _).mp hd) ((hv.map Polynomial.C).map φ)
  have hm : (line u (y*u)).map φ * (v.map Polynomial.C).map φ = (line 1 y).map φ := by
    rw [← Matrix.map_mul, line_mul, Matrix.mul_assoc, huv, Matrix.mul_one]
  rw [hm] at hj
  have h1 := On.mul h hu hv
  rw [huv] at h1
  exact (tangent_jet h1 _).mpr hj

end WN
end

namespace WN

/-- If finitely many nilpotents do not all vanish, multiply them by a
common factor so that at least one survives and all quadratic terms vanish. -/
theorem short_difference {ι A : Type} [Fintype ι] [CommRing A]
    (δ : ι → A) (hn : ∀ i, IsNilpotent (δ i)) (hne : ∃ i, δ i ≠ 0) :
    ∃ t : A, (∃ i, t * δ i ≠ 0) ∧ ∀ i j, t * δ i * δ j = 0 := by
  classical
  have step (s : Finset ι) :
      ∃ t : A, (∃ i, t * δ i ≠ 0) ∧ ∀ i ∈ s, ∀ j, t * δ i * δ j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, by simpa using hne, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert i s _ ih =>
      obtain ⟨t, ht, hs⟩ := ih
      obtain ⟨n, hn'⟩ := hn i
      have hzero : t * δ i ^ n = 0 := by rw [hn', mul_zero]
      clear hn'
      induction n generalizing t with
      | zero =>
        rw [pow_zero, mul_one] at hzero
        obtain ⟨j, hj⟩ := ht
        exact False.elim (hj (by rw [hzero, zero_mul]))
      | succ n ih =>
        by_cases h : ∀ j, t * δ i * δ j = 0
        · refine ⟨t, ht, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact h
          · exact hs j hj
        · refine ih (t * δ i) (not_forall.mp h) ?_ ?_
          · intro j hj k
            rw [mul_comm t (δ i), mul_assoc, mul_assoc, ← mul_assoc t, hs j hj k, mul_zero]
          · rw [mul_assoc, ← pow_succ']
            exact hzero
  obtain ⟨t, ht, he⟩ := step Finset.univ
  exact ⟨t, ht, fun i => he i (Finset.mem_univ i)⟩

end WN

namespace WN

open MvPolynomial

/-- A unique geometric solution with trivial tangent space remains unique
over arbitrary commutative algebras, even those with nonzero nilpotents. -/
theorem rigid_over_algebra {ι E A : Type} [Fintype ι] [Field E] [IsAlgClosed E]
    [CommRing A] [Algebra E A] (S : Set (MvPolynomial ι E)) (x : ι → E)
    (hx : ∀ f ∈ S, eval x f = 0)
    (hu : ∀ z : ι → E, (∀ f ∈ S, eval z f = 0) → z = x)
    (ht : ∀ v : ι → E, (∀ f ∈ S, first x v f = 0) → v = 0)
    (y : ι → A) (hy : ∀ f ∈ S, aeval y f = 0) :
    ∀ i, y i = algebraMap E A (x i) := by
  let I := RingHom.ker ((aeval y : MvPolynomial ι E →ₐ[E] A).toRingHom)
  let δ (i : ι) := y i - algebraMap E A (x i)
  have hn (i : ι) : IsNilpotent (δ i) := by
    have h : X i - C (x i) ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := E)]
      intro z hz
      have hzx : z = x := hu z fun f hf => hz f (hy f hf)
      rw [hzx, map_sub, aeval_C, aeval_X]
      exact sub_self _
    obtain ⟨m, hm⟩ := h
    change aeval y ((X i - C (x i)) ^ m) = 0 at hm
    rw [map_pow, map_sub, aeval_X, aeval_C] at hm
    exact ⟨m, hm⟩
  intro i
  by_contra hne
  obtain ⟨t, ⟨j, hj⟩, hδ⟩ := short_difference δ hn ⟨i, sub_ne_zero.mpr hne⟩
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero E hj
  have hzero : (fun a => L (t * δ a)) = 0 := by
    apply ht
    intro f hf
    rw [first_eq_difference x y t hδ L, hy f hf, hx f hf, map_zero, sub_self, mul_zero, map_zero]
  exact hL (congrFun hzero j)

end WN

namespace WN

open MvPolynomial
open scoped TensorProduct

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]

/-- The two scalar embeddings agree exactly on the ground field. -/
theorem rational_of_tensor_eq (z : E) (h : (1 : E) ⊗ₜ[K] z = z ⊗ₜ[K] (1 : E)) :
    ∃ c : K, algebraMap K E c = z := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  let φ := (TensorProduct.rid K E).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.id (R := K) (M := E)) L
  refine ⟨L z, ?_⟩
  have hh := congrArg φ h
  simpa [φ, hL, Algebra.smul_def] using hh

/-- Rational descent for an isolated solution cut out over K. Geometric
uniqueness alone would not suffice when K is imperfect. -/
theorem rational_of_unique_tangent [Fintype ι] [IsAlgClosed E]
    (S : Set (MvPolynomial ι K)) (x : ι → E)
    (hx : ∀ f ∈ S, eval₂ (algebraMap K E) x f = 0)
    (hu : ∀ z : ι → E, (∀ f ∈ S, eval₂ (algebraMap K E) z f = 0) → z = x)
    (ht : ∀ v : ι → E, (∀ f ∈ S, (eval₂ (Polynomial.C.comp (algebraMap K E))
      (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) f).coeff 1 = 0) → v = 0) :
    ∃ z : ι → K, ∀ i, algebraMap K E (z i) = x i := by
  let T := MvPolynomial.map (algebraMap K E) '' S
  let ρ : E →ₐ[K] E ⊗[K] E := Algebra.TensorProduct.includeRight
  let y (i : ι) := ρ (x i)
  have hx' : ∀ f ∈ T, eval x f = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    rw [eval_map]
    exact hx f hf
  have hu' : ∀ z : ι → E, (∀ f ∈ T, eval z f = 0) → z = x := by
    intro z hz
    apply hu
    intro f hf
    rw [eval₂_eq_eval_map]
    exact hz _ ⟨f, hf, rfl⟩
  have ht' : ∀ v : ι → E, (∀ f ∈ T, first x v f = 0) → v = 0 := by
    intro v hv
    apply ht
    intro f hf
    have h := hv _ ⟨f, hf, rfl⟩
    rwa [first, eval₂_map] at h
  have hy : ∀ f ∈ T, aeval y f = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K E (E ⊗[K] E)]
    change aeval (fun i => ρ (x i)) f = 0
    rw [← comp_aeval_apply, aeval_def, hx f hf, map_zero]
  have h := rigid_over_algebra T x hx' hu' ht' y hy
  exact Classical.skolem.mp fun i => rational_of_tensor_eq (K := K) (x i) (h i)

end WN

noncomputable section
namespace WN

open WY MvPolynomial

variable {k K E R : Type} [Field k] [Field K] [Field E] {n : ℕ}

def half (b : Bool) (z : Keys n → R) : M R n := Matrix.of fun i j => z (b,i,j)

theorem repack (z : Keys n → R) : pair (half true z) (half false z) = z := by
  funext ⟨b,i,j⟩
  cases b <;> rfl

theorem repack_line (u v : M E n) (z : Keys n → E) :
    pair (line u (half true z)) (line v (half false z)) =
      (fun i => Polynomial.C (pair u v i) + Polynomial.C (z i) * Polynomial.X) := by
  funext ⟨b,i,j⟩
  cases b <;> rfl

variable [Algebra k K] [Algebra K E] [IsAlgClosed E] {G : Set (M k n)}
    {x : M K n} {w : Fin n → ℤ} {c : ℤ} {u v : M E n}

theorem chart_descent (he : Chart G x w c (algebraMap K E) u v Eq)
    (hu : ∀ u' v' : M E n, Chart G x w c (algebraMap K E) u' v' Eq → u' = u ∧ v' = v)
    (ht : ∀ y : M E n, TangentAt G ((algebraMap K E).comp (algebraMap k K)) u (y*u) →
      Negative w y → High w c (y*(u*x.map (algebraMap K E)*v) - (u*x.map (algebraMap K E)*v)*y) →
      y = 0) : ∃ g g' : M K n, Chart G x w c (RingHom.id K) g g' Eq := by
  let a := algebraMap K E
  let S := {f : CP K n | readPair a u v f = 0}
  have hrat : ∃ z : Keys n → K, ∀ i, a (z i) = pair u v i := by
    refine rational_of_unique_tangent S (pair u v) (fun _ h => h) ?_ ?_
    · intro z hz
      have hc : Chart G x w c a (half true z) (half false z) Eq := by
        refine transfer_chart a u v he _ _ _ _ fun f g hfg => ?_
        have hsub : f-g ∈ S := by
          change readPair a u v (f-g) = 0
          rw [map_sub, hfg, sub_self]
        have hzero : readPair a (half true z) (half false z) (f-g) = 0 := by
          change eval₂ a (pair _ _) _ = 0
          rw [repack]
          exact hz _ hsub
        rwa [map_sub, sub_eq_zero] at hzero
      obtain ⟨h₁,h₂⟩ := hu _ _ hc
      exact (repack z).symm.trans (congrArg₂ pair h₁ h₂)
    · intro z hz
      have hc : Chart G x w c (Polynomial.C.comp a)
          (line u (half true z)) (line v (half false z)) eqFirst := by
        refine transfer_chart a u v he _ _ _ _ fun f g hfg => ?_
        have hsub : f-g ∈ S := by
          change readPair a u v (f-g) = 0
          rw [map_sub, hfg, sub_self]
        have hzero : (readPair (Polynomial.C.comp a)
            (line u (half true z)) (line v (half false z)) (f-g)).coeff 1 = 0 := by
          change (eval₂ (Polynomial.C.comp a) (pair _ _) _).coeff 1 = 0
          rw [repack_line]
          exact hz _ hsub
        rw [map_sub, Polynomial.coeff_sub, sub_eq_zero] at hzero
        exact hzero
      obtain ⟨h₁,h₂⟩ := chart_tangent he ht _ _ hc
      rw [← repack z, h₁, h₂]
      funext ⟨b,i,j⟩
      cases b <;> rfl
  obtain ⟨z,hz⟩ := hrat
  refine ⟨half true z, half false z, transfer_chart a u v he _ _ _ _ ?_⟩
  intro f g hfg
  have hmap (p : CP K n) :
      a (readPair (RingHom.id K) (half true z) (half false z) p) = readPair a u v p := by
    change a (eval (pair _ _) p) = eval₂ a (pair u v) p
    rw [repack, eval₂_comp, show a ∘ z = pair u v from funext hz]
  apply a.injective
  rw [hmap, hmap, hfg]

end WN
end

namespace WN

open WY

variable {k E R S : Type} [Field k] [Field E] [CommRing R] [CommRing S] {n : ℕ}
    {G : Set (M k n)} {a : k →+* R} {u v : M R n}

theorem matrix_map_inv (hu : IsUnit u) (φ : R →+* S) : (u⁻¹).map φ = (u.map φ)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det u).mp hu),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem pts.inv (h : GroupData G) (hu : pts G a u) : pts G a u⁻¹ := by
  let _ := a.toAlgebra
  exact ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu.1,WG.point_inv (B := R) (x := u) h hu.2 hu.1⟩

theorem pts.mul (h : GroupData G) (hu : pts G a u) (hv : pts G a v) :
    pts G a (u*v) := ⟨hu.1.mul hv.1, On.mul h hu.2 hv.2⟩

theorem pts.map (hu : pts G a u) (φ : R →+* S) : pts G (φ.comp a) (u.map φ) :=
  ⟨hu.1.map φ.mapMatrix, On.map hu.2 φ⟩

theorem pts.base (h : GroupData G) {z : M k n} (hz : z ∈ G) (a : k →+* R) :
    pts G a (z.map a) :=
  pts.map (a := RingHom.id k) (G := G) (u := z)
    ⟨(h.group _ hz).1, fun _ hf => hf _ hz⟩ a

theorem Lower.mul {w : Fin n → ℤ} {u v : M E n} (hu : Lower w u) (hv : Lower w v) :
    Lower w (u*v) := by
  intro i j h
  rw [← hv i j h]
  calc
    _ = ((1 : M E n) * v) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : w t ≤ w i
      · rw [hu _ _ ht]
      rw [hv.tri (lt_of_le_of_lt h (not_le.mp ht)),mul_zero,mul_zero]
    _ = _ := by rw [Matrix.one_mul]

theorem Lower.unique {w : Fin n → ℤ} {u v : M E n} (hu : Lower w u) (hv : Lower w v)
    (hh : High w 0 (u*v⁻¹)) : u = v := by
  have he : u*v⁻¹ = 1 := by
    ext i j
    by_cases h : w j ≤ w i
    · exact (hu.mul hv.inv) i j h
    have h' := not_le.mp h
    have hn : i ≠ j := fun e => (ne_of_lt h') (congrArg w e)
    rw [hh i j (sub_neg.mpr h'), Matrix.one_apply_ne hn]
  have h := congrArg (fun a : M E n => a*v) he
  simpa only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hv.unit), Matrix.one_mul, Matrix.mul_one] using h

variable {K : Type} [Field K] [Algebra k K] {w : Fin n → ℤ} {c : ℤ}
    {x : M K n} {u v : M E n} {b : K →+* E}

theorem Chart.unit (he : Chart G x w c b u v Eq) : IsUnit u :=
  ⟨⟨u, v, Matrix.ext he.left, Matrix.ext he.right⟩,rfl⟩

theorem Chart.inv (he : Chart G x w c b u v Eq) : u⁻¹ = v :=
  Matrix.inv_eq_right_inv (Matrix.ext he.left)

theorem Chart.pts (he : Chart G x w c b u v Eq) :
    WN.pts G (b.comp (algebraMap k K)) u := ⟨he.unit, he.point⟩

theorem Chart.high_inv (he : Chart G x w c b u v Eq) :
    High w c (u*x.map b*u⁻¹) := by
  rw [he.inv]
  exact he.high

theorem mk_chart (hu : pts G (b.comp (algebraMap k K)) u) (hl : Lower w u)
    (hh : High w c (u*x.map b*u⁻¹)) : Chart G x w c b u u⁻¹ Eq := by
  have hd := (Matrix.isUnit_iff_isUnit_det u).mp hu.1
  exact ⟨fun i j => by rw [Matrix.mul_nonsing_inv _ hd],
    fun i j => by rw [Matrix.nonsing_inv_mul _ hd], hl, hl.inv, hh, hu.2⟩

theorem local_descent [Algebra K E] [IsAlgClosed E] (h : GroupData G)
    (hu : pts G ((algebraMap K E).comp (algebraMap k K)) u) (hl : Lower w u)
    (hh : High w c (u*x.map (algebraMap K E)*u⁻¹))
    (uniq : ∀ t : M E n, pts G ((algebraMap K E).comp (algebraMap k K)) t →
      High w c (t*x.map (algebraMap K E)*t⁻¹) → High w 0 (t*u⁻¹))
    (inj : ∀ y : M E n, TangentAt G ((algebraMap K E).comp (algebraMap k K)) 1 y →
      Negative w y → High w c (y*(u*x.map (algebraMap K E)*u⁻¹) -
        (u*x.map (algebraMap K E)*u⁻¹)*y) → y = 0) :
    ∃ g : M K n, pts G (algebraMap k K) g ∧ Lower w g ∧ High w c (g*x*g⁻¹) := by
  have he := mk_chart hu hl hh
  have huniq (t v : M E n) (ht : Chart G x w c (algebraMap K E) t v Eq) : t = u ∧ v = u⁻¹ := by
    have ht' : Lower w t := ht.low
    have e := ht'.unique hl (uniq t ht.pts ht.high_inv)
    exact ⟨e,ht.inv.symm.trans (congrArg Inv.inv e)⟩
  have hd := (Matrix.isUnit_iff_isUnit_det u).mp hu.1
  have hht (y : M E n) (hy : TangentAt G ((algebraMap K E).comp (algebraMap k K)) u (y*u)) :=
    inj y (tangent_translate h hu.2 (pts.inv h hu).2 (Matrix.mul_nonsing_inv _ hd) hy)
  obtain ⟨z,z',hz⟩ := chart_descent he huniq hht
  exact ⟨z,hz.pts,hz.low,hz.high_inv⟩

end WN

end LiuWeyl

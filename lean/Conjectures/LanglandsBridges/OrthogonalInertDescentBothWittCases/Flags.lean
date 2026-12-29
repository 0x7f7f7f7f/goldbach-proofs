import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Order.Zorn

/- 二次型的旗标、带符号置换、布吕阿分解和轨道边界的秩条件。 -/

namespace LiuInert

noncomputable section
namespace Inert

abbrev J (n : ℕ) := Fin (2*n)
abbrev I (n : ℕ) := J n ⊕ (J n ⊕ Unit)
abbrev P (k : Type) (n : ℕ) := I n → k
abbrev A (k : Type) (n : ℕ) := Fin (n-1) → k
abbrev M (k : Type) (n : ℕ) := Matrix (I n) (I n) k

variable {k G : Type} [Field k] [Group G] {n : ℕ}

def e (i : J n) : I n := Sum.inl i
def f (i : J n) : I n := Sum.inr (Sum.inl i)
def z : I n := Sum.inr (Sum.inr ())
def Q (x : P k n) := (∑ i : J n, x (e i) * x (f i)) + x z ^ 2
def pol (x y : P k n) := Q (x+y) - Q x - Q y

def grade (n t : ℕ) (i : I n) :=
  Sum.elim (fun j : J n => min j.val t)
    (Sum.elim (fun j : J n => 2*t - min j.val t) (fun _ : Unit => t)) i

def mid (x : P k n) (i : I n) := if grade n n i = n then x i else 0
def Z (L : P k n →ₗ[k] k) := {x : P k n | mid x = x ∧ L x = 0}

def hyper (L : P k n →ₗ[k] k) :=
  ∃ D : ((Fin n → k) × (Fin n → k)) →ₗ[k] P k n,
    Function.Injective D ∧ Set.range D = Z L ∧
    ∀ x, Q (D x) = ∑ i, x.1 i * x.2 i

def model (g : G →* M k n) :=
  ∀ a : M k n, a ∈ Set.range g ↔ a.det = 1 ∧ ∀ x : P k n, Q (a.mulVec x) = Q x

def B (g : G →* M k n) (a : G) :=
  ∀ i j, grade n (2*n) j < grade n (2*n) i → g a i j = 0
def U (g : G →* M k n) (a : G) :=
  ∀ i j, grade n n j ≤ grade n n i → g a i j = if i = j then 1 else 0

def ζ (hn : 2 ≤ n) (g : G →* M k n) (ψ : k → ℂ)
    (L : P k n →ₗ[k] k) (c : A k n) (a : G) :=
  ψ ((∑ i : Fin (n-1), c i * g a (e ⟨i.val, by omega⟩) (e ⟨i.val+1, by omega⟩)) +
    L (mid (fun j => g a j (f ⟨n-1, by omega⟩))))

def Hspec (g : G →* M k n) (L : P k n →ₗ[k] k) (H : Subgroup G) :=
  ∀ a, a ∈ H ↔ (∀ x ∈ Z L, (g a).mulVec x ∈ Z L) ∧
    (∀ x, (∀ y ∈ Z L, pol x y = 0) → (g a).mulVec x = x) ∧
    ((2 : k) = 0 → Even (g a - 1).rank)

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
variable {g : G →* M k n} {a b : G}

def K (g : G →* M k n) (a : G) := ∀ i j, ‖g a i j‖ ≤ 1

theorem md (hg : model g) (a : G) : (g a).det = 1 := ((hg _).mp ⟨a, rfl⟩).1
theorem mq (hg : model g) (a : G) (x : P k n) :
    Q ((g a).mulVec x) = Q x := ((hg _).mp ⟨a, rfl⟩).2 x

theorem ginv (g : G →* M k n) (a : G) : g a⁻¹ = (g a)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem nsum (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (d : ι → k) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i ∈ s, ‖d i‖ ≤ r) : ‖∑ i ∈ s, d i‖ ≤ r := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu _ _).trans (max_le (hd i (Finset.mem_insert_self ..))
      (ih fun j hj => hd j (Finset.mem_insert_of_mem hj)))

theorem nprod {ι : Type} (s : Finset ι) (d : ι → k)
    (hd : ∀ i, ‖d i‖ ≤ 1) : ‖∏ i ∈ s, d i‖ ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (hd i)

theorem ndet (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι k)
    (hX : ∀ i j, ‖X i j‖ ≤ 1) : ‖X.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine nsum hu _ _ zero_le_one ?_
  intro σ _
  have h := nprod Finset.univ (fun i => X (σ i) i) (fun i => hX _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using h

theorem kone (g : G →* M k n) : K g 1 := by
  intro i j
  rw [map_one, Matrix.one_apply]
  split <;> simp

theorem kmul (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (ha : K g a) (hb : K g b) : K g (a*b) := by
  intro i j
  rw [map_mul, Matrix.mul_apply]
  apply nsum hu _ _ zero_le_one
  intro l _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb l j)).trans (ha i l)

theorem kinv (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hg : model g) (ha : K g a) : K g a⁻¹ := by
  have eq : g a⁻¹ = (g a).adjugate := by
    rw [ginv]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_adjugate, md hg, one_smul]
  intro i j
  rw [eq, Matrix.adjugate_apply]
  apply ndet hu
  intro x y
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split <;> simp
  · exact ha _ _

def integral (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hg : model g) : Subgroup G where
  carrier := {a | K g a}
  one_mem' := kone g
  mul_mem' := kmul hu
  inv_mem' := kinv hu hg

theorem grade_inj (n : ℕ) : Function.Injective (grade n (2*n)) := by
  rintro (i|i|⟨⟩) (j|j|⟨⟩) h <;> simp only [grade, Sum.elim_inl, Sum.elim_inr] at h
  all_goals first | rfl | omega | (simp only [Sum.inl.injEq, Sum.inr.injEq]; apply Fin.ext; omega)

theorem btri (ha : B g a) : (g a).BlockTriangular (grade n (2*n)) := by
  intro i j
  exact ha i j

theorem bone (g : G →* M k n) : B g 1 := by
  intro i j h
  rw [map_one, Matrix.one_apply, ite_eq_right (by rintro rfl; exact lt_irrefl _ h)]

theorem bmul (ha : B g a) (hb : B g b) : B g (a*b) := by
  intro i j hij
  rw [map_mul]
  exact ((btri ha).mul (btri hb)) hij

theorem binv (hg : model g) (ha : B g a) : B g a⁻¹ := by
  let _inst := Matrix.invertibleOfIsUnitDet (g a) (by rw [md hg]; exact isUnit_one)
  intro i j h
  rw [ginv]
  exact Matrix.blockTriangular_inv_of_blockTriangular (btri ha) h

theorem bdiag (ha : B g a) (hb : B g b) (i : I n) :
    g (a*b) i i = g a i i * g b i i := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne ((grade_inj n).ne hji) with h | h
    · rw [ha _ _ h, zero_mul]
    · rw [hb _ _ h, mul_zero]
  · simp

theorem bunit (hg : model g) (ha : B g a) (i : I n) :
    g a i i * g a⁻¹ i i = 1 := by
  rw [← bdiag ha (binv hg ha), mul_inv_cancel, map_one, Matrix.one_apply_eq]

theorem bne (hg : model g) (ha : B g a) (i : I n) : g a i i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (bunit hg ha i)

theorem bknorm (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hg : model g) (ha : B g a) (hk : K g a) (i : I n) : ‖g a i i‖ = 1 := by
  apply le_antisymm (hk i i)
  calc
    1 = ‖g a i i‖ * ‖g a⁻¹ i i‖ := by rw [← norm_mul, bunit hg ha, norm_one]
    _ ≤ ‖g a i i‖ := mul_le_of_le_one_right (norm_nonneg _) (kinv hu hg hk _ _)

end Inert
end

noncomputable section
namespace IW
open Module

abbrev Vec (k : Type) (m : ℕ) := Fin m → k

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    {m : ℕ} (B : X →ₗ[k] X →ₗ[k] k)

def polar : X →ₗ[k] X →ₗ[k] k := B + B.flip

theorem polar_apply (x y : X) : polar B x y = B x y + B y x := rfl

theorem polar_swap (x y : X) : polar B x y = polar B y x := add_comm _ _

theorem diag_add (x y : X) :
    B (x+y) (x+y) = B x x + B y y + polar B x y := by
  rw [map_add B,LinearMap.add_apply,map_add,map_add,polar_apply]
  ring

theorem diag_sub (x y : X) :
    B (x-y) (x-y) = B x x + B y y - polar B x y := by
  rw [map_sub B,LinearMap.sub_apply,map_sub,map_sub,polar_apply]
  ring

theorem polar_onto [FiniteDimensional k X]
    (hd : ∀ x : X, (∀ y, polar B x y = 0) → x = 0) : Function.Surjective (polar B) := by
  have hi : Function.Injective (polar B) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    apply (show x = 0 → x ∈ (⊥ : Submodule k X) from fun he => he)
    exact hd x fun y => DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  exact Subspace.dual_finrank_eq.symm

theorem polar_isotropic (E : Vec k m →ₗ[k] X) (he : ∀ x, B (E x) (E x) = 0)
    (x y : Vec k m) : polar B (E x) (E y) = 0 := by
  have eq := he (x+y)
  rwa [map_add,diag_add,he,he,zero_add,zero_add] at eq

theorem dual_isotropic (hs : Function.Surjective (polar B))
    (E : Vec k m →ₗ[k] X) (hi : Function.Injective E) (he : ∀ x, B (E x) (E x) = 0) :
    ∃ F : Vec k m →ₗ[k] X, (∀ y, B (F y) (F y) = 0) ∧
      ∀ x y, polar B (E x) (F y) = x ⬝ᵥ y := by
  let J := dotProductEquiv k (Fin m)
  let T := E.dualMap.comp (polar B)
  have ht : Function.Surjective T :=
    (LinearMap.dualMap_surjective_of_injective hi).comp hs
  obtain ⟨W,hw⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  let U : Vec k m →ₗ[k] X := W.comp J.toLinearMap
  have hu (x y : Vec k m) : polar B (U x) (E y) = x ⬝ᵥ y := by
    have hd : T (U x) = J x := DFunLike.congr_fun hw (J x)
    exact DFunLike.congr_fun hd y
  let C : Vec k m →ₗ[k] Vec k m :=
    J.symm.toLinearMap.comp (U.dualMap.comp (B.comp U))
  have hc (x y : Vec k m) : C x ⬝ᵥ y = B (U x) (U y) := by
    have eq : J (C x) = U.dualMap (B (U x)) := J.apply_symm_apply _
    exact DFunLike.congr_fun eq y
  refine ⟨U - E.comp C,fun y => ?_,fun x y => ?_⟩
  · change B (U y - E (C y)) (U y - E (C y)) = 0
    rw [diag_sub,he,add_zero,hu,dotProduct_comm,hc,sub_self]
  · change polar B (E x) (U y - E (C y)) = _
    rw [map_sub,polar_isotropic B E he,sub_zero,polar_swap,hu,dotProduct_comm]

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k : Type} [Field k] {n : ℕ}

def half : P k n →ₗ[k] P k n →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y : P k n => (∑ i : J n, x (e i) * y (f i)) + x z * y z)
    (by
      intro x y a
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,mul_add])
    (by
      intro x y a
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_left_comm])

theorem half_diag (x : P k n) : half x x = Q x := by
  unfold Q
  rw [pow_two]
  rfl

theorem pol_eq (x y : P k n) : pol x y = polar half x y := by
  rw [pol,← half_diag,← half_diag,← half_diag,diag_add]
  ring

theorem mid_eq (x : P k n) : mid x = x ↔ ∀ i, grade n n i ≠ n → x i = 0 := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simpa only [mid,ite_eq_right hi] using he.symm
  intro h
  funext i
  by_cases hi : grade n n i = n
  · exact ite_eq_left hi
  exact (ite_eq_right hi).trans (h i hi).symm

theorem mid_add (x y : P k n) : mid (x+y) = mid x + mid y := by
  funext i
  by_cases hi : grade n n i = n <;> simp [mid,hi]

theorem mid_sub (x y : P k n) : mid (x-y) = mid x - mid y := by
  funext i
  by_cases hi : grade n n i = n <;> simp [mid,hi]

def middle (k : Type) [Field k] (n : ℕ) : Submodule k (P k n) :=
  { carrier := {x | mid x = x}, add_mem' := fun {x y} hx hy =>
      (mid_add x y).trans (congrArg₂ (· + ·) hx hy)
    zero_mem' := (mid_eq _).mpr fun _ _ => rfl
    smul_mem' := by
      intro c x hx
      apply (mid_eq _).mpr
      intro i hi
      rw [Pi.smul_apply,(mid_eq x).mp hx i hi,smul_zero] }

def space (L : P k n →ₗ[k] k) : Submodule k (P k n) :=
  middle k n ⊓ LinearMap.ker L

theorem mem_space {L : P k n →ₗ[k] k} {x : P k n} : x ∈ space L ↔ x ∈ Z L := Iff.rfl

def form (L : P k n →ₗ[k] k) : space L →ₗ[k] space L →ₗ[k] k :=
  (space L).subtype.dualMap.comp (half.comp (space L).subtype)

theorem form_diag {L : P k n →ₗ[k] k} (x : space L) : form L x x = Q x.val :=
  half_diag _

theorem form_polar {L : P k n →ₗ[k] k} (x y : space L) :
    polar (form L) x y = pol x.val y.val := (pol_eq _ _).symm

theorem form_onto {L : P k n →ₗ[k] k}
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) :
    Function.Surjective (polar (form L)) := by
  apply polar_onto
  intro x hx
  apply Subtype.ext
  apply hZ x.val x.property
  intro y hy
  exact (form_polar x ⟨y,hy⟩).symm.trans (hx _)

theorem split_space {L : P k n →ₗ[k] k}
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (x : P k n) :
    ∃ u ∈ Z L, ∀ y ∈ Z L, pol (x-u) y = 0 := by
  obtain ⟨a,ha⟩ := form_onto hZ ((space L).subtype.dualMap (polar half x))
  refine ⟨a.val,a.property,fun y hy => ?_⟩
  rw [pol_eq,map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact (DFunLike.congr_fun ha (⟨y,hy⟩ : space L)).symm

end IW
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G}

theorem ge (i : J n) : grade n (2*n) (e i) = i.val := min_eq_left i.isLt.le
theorem gf (i : J n) : grade n (2*n) (f i) = 4*n-i.val := by
  simp only [grade,f,Sum.elim_inl,Sum.elim_inr]
  omega
theorem gz (n : ℕ) : grade n (2*n) (z : I n) = 2*n := rfl

theorem bcol (ha : B g a) (i : J n) (l : I n) (hl : i.val < grade n (2*n) l) :
    g a l (e i) = 0 :=
  ha _ _ (by rwa [ge])

theorem ppol (hg : model g) (a : G) (x y : P k n) :
    pol ((g a).mulVec x) ((g a).mulVec y) = pol x y := by
  rw [pol,← Matrix.mulVec_add,mq hg,mq hg,mq hg,pol]

theorem epol (x : P k n) (i : J n) : pol (Pi.single (e i) 1) x = x (f i) := by
  simp [IW.pol_eq,IW.polar_apply,IW.half,e,f,z,Pi.single_apply]

theorem fpol (x : P k n) (i : J n) : pol (Pi.single (f i) 1) x = x (e i) := by
  simp [IW.pol_eq,IW.polar_apply,IW.half,e,f,z,Pi.single_apply]

theorem zpol (x : P k n) : pol (Pi.single z 1) x = x z + x z := by
  simp [IW.pol_eq,IW.polar_apply,IW.half,e,f,z]

theorem padj (hg : model g) (a : G) (i : J n) (l : I n) :
    g a (f i) l = pol (Pi.single l 1) ((g a⁻¹).mulVec (Pi.single (e i) 1)) := by
  rw [← ppol hg a,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec]
  rw [IW.pol_eq,IW.polar_swap,← IW.pol_eq,epol,Matrix.mulVec_single_one]
  rfl

def cap (n : ℕ) (l : I n) := min (grade n (2*n) l) (2*n)

theorem capTri (h : ∀ (i : J n) (l : I n), i.val < grade n (2*n) l → g a l (e i) = 0) :
    (g a).BlockTriangular (cap n) := by
  intro l j hj
  unfold cap at hj
  rcases j with i|i|⟨⟩
  · change min (grade n (2*n) (e i)) _ < _ at hj
    rw [ge] at hj
    exact h i l (by omega)
  · change min (grade n (2*n) (f i)) _ < _ at hj
    rw [gf] at hj
    omega
  · change min (grade n (2*n) (z : I n)) _ < _ at hj
    rw [gz] at hj
    omega

theorem btest (hg : model g)
    (h : ∀ (i : J n) (l : I n), i.val < grade n (2*n) l → g a l (e i) = 0) :
    B g a := by
  have hinv (i : J n) (l : I n) (hi : i.val < grade n (2*n) l) : g a⁻¹ l (e i) = 0 := by
    let _inst := Matrix.invertibleOfIsUnitDet (g a) (by rw [md hg]; exact isUnit_one)
    rw [ginv]
    apply Matrix.blockTriangular_inv_of_blockTriangular (capTri h)
    unfold cap
    rw [ge]
    omega
  intro l j hj
  rcases j with i|i|⟨⟩
  · exact h i l (by change grade n (2*n) (e i) < _ at hj; rwa [ge] at hj)
  · change grade n (2*n) (f i) < _ at hj
    rw [gf] at hj
    rcases l with t|t|⟨⟩
    · change _ < grade n (2*n) (e t) at hj
      rw [ge] at hj
      omega
    · change _ < grade n (2*n) (f t) at hj
      rw [gf] at hj
      change g a (f t) (f i) = 0
      rw [padj hg,fpol,Matrix.mulVec_single_one]
      exact hinv t (e i) (by rw [ge]; omega)
    · change _ < 2*n at hj
      omega
  · change 2*n < _ at hj
    rcases l with t|t|⟨⟩
    · change _ < grade n (2*n) (e t) at hj
      rw [ge] at hj
      omega
    · change g a (f t) z = 0
      rw [padj hg,zpol,Matrix.mulVec_single_one]
      have hz := hinv t z (by rw [gz]; omega)
      change g a⁻¹ z (e t) + g a⁻¹ z (e t) = 0
      rw [hz,add_zero]
    · exact (lt_irrefl _ hj).elim

end Inert
end

noncomputable section
namespace Inert
variable {n : ℕ}

def bar : I n → I n := Sum.elim f (Sum.elim e (fun _ => z))

theorem bar_bar (i : I n) : bar (bar i) = i := by rcases i with i|i|⟨⟩ <;> rfl
theorem bar_inj : Function.Injective (bar (n:=n)) :=
  Function.LeftInverse.injective bar_bar

theorem bar_self {i : I n} : bar i = i ↔ i=z := by
  rcases i with i|i|⟨⟩ <;> simp [bar,e,f,z]

theorem grade_bar (t : ℕ) (i : I n) :
    grade n t i + grade n t (bar i) = 2*t := by
  rcases i with i|i|⟨⟩ <;>
    simp only [grade,bar,Sum.elim_inl,Sum.elim_inr,e,f,z] <;> omega

abbrev grad (n : ℕ) := grade n (2*n)

theorem gres (i : I n) : grad n i + grad n (bar i) = 4*n := by
  have h := grade_bar (2*n) i
  unfold grad
  omega

def Signed (w : Equiv.Perm (I n)) := ∀ i, w (bar i) = bar (w i)

theorem Signed.z {w : Equiv.Perm (I n)} (hw : Signed w) : w z = z :=
  bar_self.mp ((hw Inert.z).symm)

theorem Signed.symm {w : Equiv.Perm (I n)} (hw : Signed w) : Signed w.symm := by
  intro i
  apply w.injective
  rw [hw,w.apply_symm_apply,w.apply_symm_apply]

def Axis (p : I n → ℕ) (m : ℕ) := ∀ i, p i + p (bar i) = 2*m

theorem Axis.z {p : I n → ℕ} {m : ℕ} (hp : Axis p m) : p z = m := by
  have h := hp Inert.z
  change p Inert.z + p Inert.z = 2*m at h
  omega

theorem Axis.comp {p : I n → ℕ} {m : ℕ} (hp : Axis p m)
    {w : Equiv.Perm (I n)} (hw : Signed w) : Axis (p ∘ w) m := by
  intro i
  simp only [Function.comp_apply,hw i,hp (w i)]

end Inert
end

noncomputable section
namespace Inert

variable {k : Type} [Field k] {n m : ℕ} {p : I n → ℕ}

def std (i : I n) : P k n := Pi.single i 1
def Low (p : I n → ℕ) (a : ℕ) (x : P k n) := ∀ j, a < p j → x j = 0
def High (p : I n → ℕ) (a : ℕ) (x : P k n) := ∀ j, p j ≤ a → x j = 0

theorem std_ap (i j : I n) : std (k:=k) i j = if j=i then 1 else 0 := Pi.single_apply _ _ _

theorem std_low (p : I n → ℕ) (i : I n) : Low p (p i) (std (k:=k) i) := by
  intro j hj
  rw [std_ap,ite_eq_right (by rintro rfl;omega)]

theorem half_low (hp : Axis p m) {a b : ℕ} (h : a+b < 2*m) {x y : P k n}
    (hx : Low p a x) (hy : Low p b y) : IW.half x y = 0 := by
  change (∑ i : J n, x (e i) * y (f i)) + x z * y z = 0
  have he (i : I n) : x i * y (bar i) = 0 := by
    by_cases hi : a < p i
    · rw [hx i hi,zero_mul]
    rw [hy _ (by have := hp i;omega),mul_zero]
  rw [Finset.sum_eq_zero (fun i _ => (show x (e i) * y (f i) = 0 from he (e i))),zero_add]
  exact he z

theorem pol_low (hp : Axis p m) {a b : ℕ} (h : a+b < 2*m) {x y : P k n}
    (hx : Low p a x) (hy : Low p b y) : pol x y = 0 := by
  rw [IW.pol_eq,IW.polar_apply,half_low hp h hx hy,half_low hp (by omega) hy hx,zero_add]

theorem Q_low (hp : Axis p m) {a : ℕ} (h : a < m) {x : P k n} (hx : Low p a x) :
    Q x = 0 := by
  rw [← IW.half_diag,half_low hp (by omega) hx hx]

theorem half_high (hp : Axis p m) {a b : ℕ} (h : 2*m ≤ a+b) {x y u v : P k n}
    (hx : High p a (x-u)) (hy : High p b (y-v))
    (hu : ∀ j, p j < a → u j = 0) (hv : ∀ j, p j < b → v j = 0) :
    IW.half x y = IW.half u v := by
  have he (i : I n) : x i * y (bar i) = u i * v (bar i) := by
    have h1 := hp i
    by_cases hi : a < p i
    · have hv' := hv (bar i) (by omega)
      have hh := sub_eq_zero.mp (show y (bar i)-v (bar i) = 0 from hy (bar i) (by omega))
      rw [hh,hv',mul_zero,mul_zero]
    have hh := sub_eq_zero.mp (show x i-u i = 0 from hx i (by omega))
    rw [hh]
    by_cases hj : b < p (bar i)
    · rw [hu i (by omega),zero_mul,zero_mul]
    rw [sub_eq_zero.mp (show y (bar i)-v (bar i) = 0 from hy (bar i) (by omega))]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => he (e i))) (he z)

theorem std_gt (p : I n → ℕ) (i j : I n) (h : p j < p i) : std (k:=k) i j = 0 := by
  rw [std_ap,ite_eq_right (by rintro rfl;omega)]

theorem pol_high (hp : Axis p m) {i j : I n} (h : 2*m ≤ p i + p j) {x y : P k n}
    (hx : High p (p i) (x-std i)) (hy : High p (p j) (y-std j)) :
    pol x y = pol (std (k:=k) i) (std j) := by
  rw [IW.pol_eq,IW.pol_eq,IW.polar_apply,IW.polar_apply,
    half_high hp h hx hy (std_gt p i) (std_gt p j),
    half_high hp (by omega) hy hx (std_gt p j) (std_gt p i)]

theorem Q_high (hp : Axis p m) {i : I n} (h : m ≤ p i) {x : P k n}
    (hx : High p (p i) (x-std i)) :
    Q x = Q (std (k:=k) i) := by
  rw [← IW.half_diag,← IW.half_diag,
    half_high hp (by omega) hx hx (std_gt p i) (std_gt p i)]

theorem pol_tail (hp : Axis p m) {i j : I n} (h : p i + p j ≤ 2*m) {x y : P k n}
    (hx : ∀ l, p i ≤ p l → x l = std i l) (hy : ∀ l, p j ≤ p l → y l = std j l) :
    pol x y = pol (std (k:=k) i) (std j) := by
  let d := fun i => 2*m - p i
  have hd : Axis d m := by intro i;unfold d;have := hp i;omega
  apply pol_high hd (by unfold d;omega)
  · intro l hl
    exact sub_eq_zero.mpr (hx _ (by unfold d at hl;omega))
  intro l hl
  exact sub_eq_zero.mpr (hy _ (by unfold d at hl;omega))

theorem Q_tail (hp : Axis p m) {i : I n} (h : p i ≤ m) {x : P k n}
    (hx : ∀ l, p i ≤ p l → x l = std i l) : Q x = Q (std (k:=k) i) := by
  let d := fun i => 2*m - p i
  have hd : Axis d m := by intro i;unfold d;have := hp i;omega
  apply Q_high hd (by unfold d;omega)
  intro l hl
  exact sub_eq_zero.mpr (hx _ (by unfold d at hl;omega))

end Inert
end

noncomputable section
namespace Inert
variable {k : Type} [Field k] {n : ℕ}

theorem expand_std (x : P k n) : (∑ i, x i • std (k:=k) i) = x := by
  funext j
  simp [Finset.sum_apply,std_ap]

theorem mul_std (a : M k n) (i j : I n) : a.mulVec (std j) i = a i j := by
  rw [std,Matrix.mulVec_single_one]
  rfl

theorem Qsum (x y : P k n) : Q (x+y) = Q x + Q y + pol x y := by
  unfold pol;ring

theorem Qscalar (c : k) (x : P k n) : Q (c • x) = c^2 * Q x := by
  rw [← IW.half_diag,← IW.half_diag,map_smul IW.half,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem gram (a : M k n) (hq : ∀ i : I n, Q (a.mulVec (std i)) = Q (std (k:=k) i))
    (hp : ∀ i j : I n, pol (a.mulVec (std i)) (a.mulVec (std j)) = pol (std (k:=k) i) (std j)) :
    ∀ x, Q (a.mulVec x) = Q x := by
  intro x
  have hsingle (i : I n) (y : P k n) :
      pol (a.mulVec (std i)) (a.mulVec y) = pol (std i) y := by
    rw [← expand_std y,Matrix.mulVec_sum,IW.pol_eq,IW.pol_eq,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mulVec_smul,map_smul,map_smul,← IW.pol_eq,← IW.pol_eq,hp]
  rw [← expand_std x]
  suffices ∀ s : Finset (I n), Q (a.mulVec (∑ i ∈ s, x i • std i)) = Q (∑ i ∈ s, x i • std i) from
    this _
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Matrix.mulVec_zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Matrix.mulVec_add,Qsum,Qsum (x i • std i),ih,Matrix.mulVec_smul,
      Qscalar,Qscalar,hq,IW.pol_eq,IW.pol_eq,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      ← IW.pol_eq,← IW.pol_eq,hsingle]

theorem Qstd (i : I n) : Q (std (k:=k) i) = if i=z then 1 else 0 := by
  rcases i with l|l|⟨⟩ <;> simp [Q,std_ap,e,f,z]

theorem polstd (i : I n) (hi : i ≠ z) : pol (std (k:=k) i) (std (bar i)) = 1 := by
  rcases i with l|l|⟨⟩
  · simp [IW.pol_eq,IW.polar_apply,IW.half,std_ap,bar,e,f,z]
  · simp [IW.pol_eq,IW.polar_apply,IW.half,std_ap,bar,e,f,z]
  exact (hi rfl).elim

theorem rankPair {d : I n → ℕ} {m : ℕ} (hd : Axis d m) (v : I n → P k n)
    (hv : ∀ i j, d i ≤ d j → v i j = if j=i then 1 else 0)
    (i : I n) (hi : i ≠ z) : pol (v i) (v (bar i)) = 1 := by
  apply Eq.trans _ (polstd i hi)
  exact pol_tail hd (hd i).le (fun l h => (hv i l h).trans (std_ap _ _).symm)
    (fun l h => (hv (bar i) l h).trans (std_ap _ _).symm)

end Inert
end

noncomputable section
namespace IFreq
namespace Pivot

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι k} {d : ι → ℕ} {i j : ι}

def hasHead (d : ι → ℕ) (i : ι) (v : ι → k) :=
  ∀ l, d i ≤ d l → v l = if l=i then 1 else 0

def Peak (a : Matrix ι ι k) (d : ι → ℕ) (v : ι → k) (j : ι) :=
  (∀ l, d j < d l → a.mulVec v l = 0) ∧ a.mulVec v j ≠ 0

theorem peak_exists (ha : a.det ≠ 0) {v : ι → k} (hv : hasHead d i v) :
    ∃ j, Peak a d v j := by
  classical
  have he : a.mulVec v ≠ 0 := by
    intro h
    have hz := Matrix.mulVec_injective_of_det_ne_zero ha (h.trans a.mulVec_zero.symm)
    have h0 := hv i le_rfl
    simp [hz] at h0
  let s := Finset.univ.filter fun j => a.mulVec v j ≠ 0
  have hn : s.Nonempty := by
    by_contra hs
    apply he
    funext j
    by_contra h
    exact hs ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s d hn
  refine ⟨j,fun l hl => ?_,(Finset.mem_filter.mp hj).2⟩
  by_contra h
  exact hl.not_ge (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem head_min (ha : a.det ≠ 0) (d : ι → ℕ) (i : ι) :
    ∃ j v, hasHead d i v ∧ Peak a d v j ∧
      ∀ l w, hasHead d i w → Peak a d w l → d j ≤ d l := by
  classical
  let s := Finset.univ.filter fun j => ∃ v, hasHead d i v ∧ Peak a d v j
  have hv : hasHead d i (Pi.single i (1:k)) := fun l _ => Pi.single_apply _ _ _
  obtain ⟨j,hj⟩ := peak_exists ha hv
  obtain ⟨l,hl,hm⟩ := Finset.exists_min_image s d
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hv,hj⟩⟩
  obtain ⟨v,hv',hv''⟩ := (Finset.mem_filter.mp hl).2
  exact ⟨l,v,hv',hv'',fun r w hw hp =>
    hm r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hp⟩)⟩

theorem separate (ha : a.det ≠ 0) (hd : Function.Injective d)
    {v w : ι → k} {l : ι} (hi : hasHead d i v) (hj : hasHead d j w)
    (hvi : Peak a d v l) (hwj : Peak a d w l)
    (hmin : ∀ r u, hasHead d j u → Peak a d u r → d l ≤ d r) (hij : d i < d j) :
    False := by
  let c := a.mulVec w l / a.mulVec v l
  let u := w - c • v
  have hu : hasHead d j u := by
    intro r hr
    have hri : r ≠ i := fun e => (hij.trans_le hr).ne (congrArg d e.symm)
    simp [u,hj r hr,hi r (hij.le.trans hr),hri]
  obtain ⟨r,hr⟩ := peak_exists ha hu
  have hle := hmin r u hu hr
  apply hr.2
  rw [show u = w - c • v from rfl,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  rcases hle.eq_or_lt with he|he
  · rw [← hd he]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hvi.2).symm
  rw [hvi.1 r he,hwj.1 r he,mul_zero,sub_zero]

end Pivot

theorem pivots {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι k) (ha : a.det ≠ 0) (d : ι → ℕ) (hd : Function.Injective d) :
    ∃ (w : Equiv.Perm ι) (v : ι → ι → k),
      (∀ i j, d i ≤ d j → v i j = if j=i then 1 else 0) ∧
      (∀ i j, d (w i) < d j → a.mulVec (v i) j = 0) ∧
      ∀ i, a.mulVec (v i) (w i) ≠ 0 := by
  choose w v h h' hm using Pivot.head_min ha d
  have hi : Function.Injective w := by
    intro i j he
    rcases lt_trichotomy (d i) (d j) with hlt|hEq|hgt
    · exact (Pivot.separate ha hd (h i) (h j) (he ▸ h' i) (h' j) (hm j) hlt).elim
    · exact hd hEq
    exact (Pivot.separate ha hd (h j) (h i) (he.symm ▸ h' j) (h' i) (hm i) hgt).elim
  exact ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.mp hi),v,h,
    fun i => (h' i).1,fun i => (h' i).2⟩

end IFreq
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G} {w : Equiv.Perm (I n)}

theorem pivot_pair (hg : model g) {v : I n → P k n}
    (hv : ∀ i j, grad n i ≤ grad n j → v i j = if j=i then 1 else 0)
    (hcol : ∀ i, Low (grad n) (grad n (w i)) ((g a).mulVec (v i))) (i : I n) :
    2*(2*n) ≤ grad n (w i) + grad n (w (bar i)) := by
  have hd : Axis (grad n) (2*n) := grade_bar _
  by_cases hi : i=z
  · subst i
    have hq : Q (v z) = 1 := by
      rw [Q_tail hd hd.z.le (fun l h => (hv z l h).trans (std_ap _ _).symm),Qstd,ite_eq_left rfl]
    have hle : 2*n ≤ grad n (w z) := by
      by_contra! hlt
      have hh := Q_low hd hlt (hcol z)
      rw [mq hg,hq] at hh
      exact one_ne_zero hh
    change 2*(2*n) ≤ grad n (w z) + grad n (w z)
    omega
  by_contra! hlt
  have hzero := pol_low hd hlt (hcol i) (hcol (bar i))
  rw [ppol hg,rankPair hd v hv i hi] at hzero
  exact one_ne_zero hzero

theorem signed_pivot (hg : model g) {v : I n → P k n}
    (hv : ∀ i j, grad n i ≤ grad n j → v i j = if j=i then 1 else 0)
    (hcol : ∀ i, Low (grad n) (grad n (w i)) ((g a).mulVec (v i))) : Signed w := by
  let e : Equiv.Perm (I n) := ⟨bar,bar,bar_bar,bar_bar⟩
  have h (i : I n) : grad n (bar (w i)) ≤ grad n (w (bar i)) := by
    have he := pivot_pair hg hv hcol i
    have := gres (w i)
    omega
  have heq : (∑ i, grad n (bar (w i))) = ∑ i, grad n (w (bar i)) :=
    (Equiv.sum_comp (w.trans e) (grad n)).trans (Equiv.sum_comp (e.trans w) (grad n)).symm
  intro i
  apply grade_inj n
  change grad n (w (bar i)) = grad n (bar (w i))
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp heq i (Finset.mem_univ _)).symm

theorem has_pivots (hg : model g) (a : G) :
    ∃ (w : Equiv.Perm (I n)) (v : I n → P k n), Signed w ∧
      (∀ i j, grad n i ≤ grad n j → v i j = if j=i then 1 else 0) ∧
      ∀ i, Low (grad n) (grad n (w i)) ((g a).mulVec (v i)) := by
  obtain ⟨w,v,hv,hy,_⟩ := IFreq.pivots (g a) (by rw [md hg];exact one_ne_zero)
    (grad n) (grade_inj n)
  exact ⟨w,v,signed_pivot hg hv hy,hv,hy⟩

def MonoRep (g : G →* M k n) (w : Equiv.Perm (I n)) (r : G) :=
  ∀ i : I n, ∃ c : k, c ≠ 0 ∧ (i ≠ z → c = 1) ∧
    (g r).mulVec (Pi.single i 1) = Pi.single (w i) c

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a r : G} {w : Equiv.Perm (I n)}

def coeff (g : G →* M k n) (w : Equiv.Perm (I n)) (r : G) (i : I n) :=
  g r (w i) i

theorem MonoRep.eval (hr : MonoRep g w r) (i j : I n) :
    g r (w j) i = if j=i then coeff g w r i else 0 := by
  obtain ⟨c,_,_,hc⟩ := hr i
  change (g r).mulVec (std i) = Pi.single (w i) c at hc
  by_cases he : j=i
  · subst j;exact (ite_eq_left rfl).symm
  rw [← mul_std (g r),hc,Pi.single_apply,ite_eq_right (w.injective.ne he),ite_eq_right he]

theorem MonoRep.coeff_eq (hr : MonoRep g w r) (i : I n) : coeff g w r i ≠ 0 ∧
    (i ≠ z → coeff g w r i = 1) := by
  obtain ⟨c,hc,he,h⟩ := hr i
  change (g r).mulVec (std i) = Pi.single (w i) c at h
  rw [coeff,← mul_std (g r),h,Pi.single_eq_same]
  exact ⟨hc,he⟩

theorem MonoRep.apply (hr : MonoRep g w r) (x : P k n) (i : I n) :
    (g r).mulVec x (w i) = coeff g w r i * x i := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
  · rfl
  · intro l _ hl
    rw [hr.eval,ite_eq_right (Ne.symm hl),zero_mul]
  simp

theorem MonoRep.back (hr : MonoRep g w r) (x : P k n) (i : I n) :
    (g r⁻¹).mulVec x i = (coeff g w r i)⁻¹ * x (w i) := by
  rw [← inv_mul_cancel_left₀ (hr.coeff_eq i).1 ((g r⁻¹).mulVec x i),
    ← hr.apply,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec]

theorem MonoRep.right (hr : MonoRep g w r) (a : G) (l i : I n) :
    g (a*r) l i = g a l (w i) * coeff g w r i := by
  obtain ⟨c,_,_,hc⟩ := hr i
  change (g r).mulVec (std i) = Pi.single (w i) c at hc
  have he : coeff g w r i = c := by rw [coeff,← mul_std (g r),hc,Pi.single_eq_same]
  rw [← mul_std (g (a*r)),map_mul,← Matrix.mulVec_mulVec,hc,Matrix.mulVec_single,he]
  rfl

theorem MonoRep.conj (hr : MonoRep g w r) (a : G) (i j : I n) :
    g (r⁻¹*a*r) i j = (coeff g w r i)⁻¹ * (g a (w i) (w j) * coeff g w r j) := by
  rw [mul_assoc,← mul_std (g (r⁻¹*(a*r))),map_mul,← Matrix.mulVec_mulVec,hr.back,mul_std,hr.right]

theorem MonoRep.off (hr : MonoRep g w r) (a : G) (i j : I n) :
    g (r⁻¹*a*r) i j = 0 ↔ g a (w i) (w j) = 0 := by
  rw [hr.conj]
  simp [mul_eq_zero,(hr.coeff_eq i).1,(hr.coeff_eq j).1]

theorem MonoRep.diag (hr : MonoRep g w r) (a : G) (i : I n) :
    g (r⁻¹*a*r) i i = g a (w i) (w i) := by
  rw [hr.conj,mul_comm (g a _ _),inv_mul_cancel_left₀ (hr.coeff_eq i).1]

theorem MonoRep.forward (hr : MonoRep g w r) (a : G) (i j : I n) :
    g (r*a*r⁻¹) (w i) (w j) = 0 ↔ g a i j = 0 := by
  have hh := hr.off (r*a*r⁻¹) i j
  rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at hh
  exact hh.symm

theorem MonoRep.fdiag (hr : MonoRep g w r) (a : G) (i : I n) :
    g (r*a*r⁻¹) (w i) (w i) = g a i i := by
  have hh := hr.diag (r*a*r⁻¹) i
  rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at hh
  exact hh.symm

theorem MonoRep.tri (hr : MonoRep g w r) (a : G) (p : I n → ℕ) :
    (g (r⁻¹*a*r)).BlockTriangular (p ∘ w) ↔ (g a).BlockTriangular p := by
  constructor
  · intro h i j hij
    obtain ⟨u,rfl⟩ := w.surjective i
    obtain ⟨v,rfl⟩ := w.surjective j
    exact (hr.off _ u v).mp (h hij)
  intro h i j hij
  exact (hr.off _ i j).mpr (h hij)

theorem MonoRep.ftri (hr : MonoRep g w r) (a : G) (p : I n → ℕ) :
    (g (r*a*r⁻¹)).BlockTriangular p ↔ (g a).BlockTriangular (p ∘ w) := by
  have hh := hr.tri (r*a*r⁻¹) p
  rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at hh
  exact hh.symm

end Inert
end

noncomputable section
namespace IFreq

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

def Fit (p d : ι → ℕ) (a : Matrix ι ι k) :=
  ∀ i, ∃ v : ι → k, (∀ j, p i < p j → v j = 0) ∧
    ∀ j, d i ≤ d j → a.mulVec v j = if j=i then 1 else 0

namespace Minor

variable {p d : ι → ℕ} {x u v : Matrix ι ι k}

def Upper (d : ι → ℕ) (u : Matrix ι ι k) :=
  ∀ i j, d i ≤ d j → u j i = if j=i then 1 else 0

omit [Fintype ι] in
theorem Upper.tri (h : Upper d u) : u.BlockTriangular d := by
  intro i j hij
  rw [h j i hij.le,ite_eq_right (fun he => hij.ne (congrArg d he.symm))]

theorem Upper.det (h : Upper d u) : u.det = 1 := by
  rw [h.tri.det]
  apply Finset.prod_eq_one
  intro n _
  have e : u.toSquareBlock d n = 1 := by
    ext i j
    change u i.val j.val = _
    rw [h _ _ (by rw [i.property,j.property]),Matrix.one_apply]
    congr 1
    exact propext Subtype.ext_iff.symm
  rw [e,Matrix.det_one]

theorem factor (h : Fit p d x) :
    ∃ u v : Matrix ι ι k, x = u*v ∧ Upper d u ∧ v.BlockTriangular p := by
  choose w hw he using h
  let V : Matrix ι ι k := Matrix.of fun j i => w i j
  have hv : V.BlockTriangular p := fun j i hij => hw i j hij
  have hu : Upper d (x*V) := fun i j hij => he i j hij
  have e := hu.det
  rw [Matrix.det_mul] at e
  let _ := Matrix.invertibleOfIsUnitDet V (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one e))
  exact ⟨x*V,V⁻¹,by rw [Matrix.mul_assoc,Matrix.mul_inv_of_invertible,Matrix.mul_one],hu,
    Matrix.blockTriangular_inv_of_blockTriangular hv⟩

abbrev Rows (p d : ι → ℕ) (i : ι) := {j : ι // d i ≤ d j ∧ p j ≤ p i}

def key (p d : ι → ℕ) (i : ι) : Rows p d i := ⟨i,le_rfl,le_rfl⟩

variable {i : ι} {A L : Matrix (Rows p d i) ι k} {B : Matrix ι (Rows p d i) k}

def After (A : Matrix (Rows p d i) ι k) := ∀ r t, d t < d i → A r t = 0

def Before (B : Matrix ι (Rows p d i) k) := ∀ t r, p i < p t → B t r = 0

omit [DecidableEq ι] in
theorem After.mul (ha : After A) (hu : u.BlockTriangular d) : After (A*u) := by
  intro r t ht
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_or_ge (d j) (d i) with h|h
  · rw [ha _ _ h,zero_mul]
  rw [hu (ht.trans_le h),mul_zero]

omit [DecidableEq ι] in
theorem Before.mul (hb : Before B) (hv : v.BlockTriangular p) : Before (v*B) := by
  intro t r ht
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_or_ge (p i) (p j) with h|h
  · rw [hb _ _ h,mul_zero]
  rw [hv (h.trans_lt ht),zero_mul]

def cols (A : Matrix (Rows p d i) ι k) : Matrix (Rows p d i) (Rows p d i) k :=
  A.submatrix id Subtype.val

def rows (B : Matrix ι (Rows p d i) k) : Matrix (Rows p d i) (Rows p d i) k :=
  B.submatrix Subtype.val id

omit [DecidableEq ι] in
theorem restrict_prod (ha : After A) (hb : Before B) : A*B = cols A * rows B := by
  ext r s
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let S := Finset.univ.filter fun t => d i ≤ d t ∧ p t ≤ p i
  have hh (j : ι) : j ∈ S ↔ d i ≤ d j ∧ p j ≤ p i := by simp [S]
  rw [← Finset.sum_subset (Finset.subset_univ S) (f:=fun t => A r t * B t s) ?_,
    Finset.sum_subtype (p:=fun t => d i ≤ d t ∧ p t ≤ p i) S hh]
  · rfl
  intro t _ ht
  by_cases h : d i ≤ d t
  · rw [hb t s (lt_of_not_ge (fun he => ht ((hh _).mpr ⟨h,he⟩))),mul_zero]
  rw [ha r t (lt_of_not_ge h),zero_mul]

theorem restrict_col (ha : After A) (hu : Upper d u) :
    (cols (A*u)).col (key p d i) = A.col i := by
  funext r
  change (A*u) r i = A r i
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [hu _ _ le_rfl,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rcases lt_or_ge (d j) (d i) with h|h
    · rw [ha _ _ h,zero_mul]
    rw [hu _ _ h,ite_eq_right hj,mul_zero]
  · simp

end Minor
end IFreq
end

noncomputable section
namespace Inert
variable {k : Type} [Field k] {n : ℕ} {p d : I n → ℕ} {a : M k n}

theorem normalize_fit (hf : IFreq.Fit p d a) (m : ℕ) (i : I n) (hi : p i ≤ m) :
    ∃ v : P k n, Low p m v ∧ (∀ j, d i ≤ d j → a.mulVec v j = std i j) ∧
      High p m (a.mulVec v-std i) := by
  classical
  induction i using WellFounded.induction (measure d).wf with
  | h i ih =>
    let T := {j : I n // p j ≤ m ∧ d j < d i}
    let _ : Fintype T := inferInstanceAs (Fintype {j : I n // p j ≤ m ∧ d j < d i})
    choose w hw hu hv using fun j : T => ih j.val j.property.2 j.property.1
    obtain ⟨v,hv₀,h₀⟩ := hf i
    let y := ∑ j : T, a.mulVec v j.val • w j
    have hy (l : I n) : a.mulVec y l = ∑ j : T, a.mulVec v j.val * a.mulVec (w j) l := by
      unfold y
      simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hhigh (l : I n) (hl : d i ≤ d l) : a.mulVec y l = 0 := by
      rw [hy]
      apply Finset.sum_eq_zero
      intro j _
      have he := j.property.2.trans_le hl
      rw [hu j _ he.le,std_ap,ite_eq_right (fun h => he.ne (congrArg d h.symm)),mul_zero]
    refine ⟨v-y,?_,?_,?_⟩
    · intro j hj
      rw [Pi.sub_apply,hv₀ j (hi.trans_lt hj)]
      dsimp only [y]
      rw [Finset.sum_apply,Finset.sum_eq_zero,sub_zero]
      intro l _
      rw [Pi.smul_apply,hw l j hj,smul_zero]
    · intro j hj
      rw [Matrix.mulVec_sub,Pi.sub_apply,hhigh j hj,sub_zero,h₀ j hj,std_ap]
    intro l hl
    rw [Pi.sub_apply,Matrix.mulVec_sub,Pi.sub_apply]
    rcases le_or_gt (d i) (d l) with hd|hd
    · rw [hhigh l hd,sub_zero,h₀ l hd,std_ap,sub_self]
    let t : T := ⟨l,hl,hd⟩
    have e (j : T) : a.mulVec (w j) l = if t=j then 1 else 0 := by
      have h := sub_eq_zero.mp (show a.mulVec (w j) l - std j.val l = 0 from hv j l hl)
      rw [h,std_ap]
      have eh : l = j.val ↔ t=j := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [eh]
    have ht : a.mulVec y l = a.mulVec v l := by
      rw [hy]
      simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rfl
    rw [ht,sub_self,std_ap,ite_eq_right (fun e => hd.ne (congrArg d e)),sub_zero]

theorem reduce_fit (hf : IFreq.Fit p d a) :
    ∃ v : I n → P k n, (∀ i, Low p (p i) (v i)) ∧
      (∀ i j, d i ≤ d j → a.mulVec (v i) j = std i j) ∧
      ∀ i, High p (p i) (a.mulVec (v i) - std i) := by
  choose v hv h h' using fun i => normalize_fit hf (p i) i le_rfl
  exact ⟨v,hv,h,h'⟩

end Inert
end

noncomputable section
namespace Inert
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
    {p d : I n → ℕ} {g : G →* M k n} {a b : G}

abbrev Up (d : I n → ℕ) (g : G →* M k n) (a : G) := IFreq.Minor.Upper d (g a)

theorem fit_lift (hg : model g) (hp : Axis p m) (hf : IFreq.Fit p d (g a)) :
    ∃ u : G, Up d g u ∧ (g (a⁻¹*u)).BlockTriangular p := by
  obtain ⟨v,hv,hu,hp'⟩ := reduce_fit hf
  let t : M k n := Matrix.of fun j i => (g a).mulVec (v i) j
  have hut : IFreq.Minor.Upper d t := fun i j hij => (hu i j hij).trans (std_ap i j)
  have ht (i) : t.mulVec (std i) = (g a).mulVec (v i) := by
    funext j
    exact mul_std t j i
  have hq (i) : Q (t.mulVec (std i)) = Q (std (k:=k) i) := by
    rw [ht]
    rcases lt_or_ge (p i) m with h|h
    · rw [mq hg,Q_low hp h (hv i),Q_low hp h (std_low p i)]
    exact Q_high hp h (hp' i)
  have hpol (i j) : pol (t.mulVec (std i)) (t.mulVec (std j)) =
      pol (std (k:=k) i) (std j) := by
    rw [ht,ht]
    rcases lt_or_ge (p i+p j) (2*m) with h|h
    · rw [ppol hg,pol_low hp h (hv i) (hv j),pol_low hp h (std_low p i) (std_low p j)]
    exact pol_high hp h (hp' i) (hp' j)
  obtain ⟨u,he⟩ := (hg t).mpr ⟨hut.det,gram _ hq hpol⟩
  refine ⟨u,by rw [Up,he];exact hut,?_⟩
  intro i j hij
  rw [← mul_std (g (a⁻¹*u)),map_mul,he,← Matrix.mulVec_mulVec,ht,Matrix.mulVec_mulVec,
    ← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
  exact hv j i hij

theorem tri_inv (hg : model g) (ha : (g a).BlockTriangular p) :
    (g a⁻¹).BlockTriangular p := by
  let _inst := Matrix.invertibleOfIsUnitDet (g a) (by rw [md hg]; exact isUnit_one)
  rw [ginv]
  exact Matrix.blockTriangular_inv_of_blockTriangular ha

theorem tri_mul (ha : (g a).BlockTriangular p) (hb : (g b).BlockTriangular p) :
    (g (a*b)).BlockTriangular p := by
  rw [map_mul]
  exact ha.mul hb

theorem fit_mul (hg : model g) (ha : Up d g a) (hb : (g b).BlockTriangular p) :
    IFreq.Fit p d (g (a*b)) := by
  intro i
  refine ⟨(g b⁻¹).mulVec (std i),fun j hj => ?_,fun j hj => ?_⟩
  · rw [mul_std]
    exact tri_inv hg hb hj
  rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel_right,mul_std]
  exact ha i j hj

def triSub (p : I n → ℕ) (hg : model g) : Subgroup G where
  carrier := {a | (g a).BlockTriangular p}
  one_mem' := by change (g 1).BlockTriangular p;rw [map_one];exact Matrix.blockTriangular_one
  mul_mem' := tri_mul
  inv_mem' := tri_inv hg

theorem fit_iff (hg : model g) (hp : Axis p m) :
    IFreq.Fit p d (g a) ↔ ∃ u b : G, Up d g u ∧ b ∈ triSub p hg ∧ a=u*b := by
  constructor
  · intro h
    obtain ⟨u,hu,hb⟩ := fit_lift hg hp h
    exact ⟨u,(a⁻¹*u)⁻¹,hu,tri_inv hg hb,by rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]⟩
  rintro ⟨u,b,hu,hb,rfl⟩
  exact fit_mul hg hu hb

end Inert
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [Field k] [Group G] {n : ℕ} {w : Equiv.Perm (I n)}

theorem signed_pairs (hw : Signed w) : ∃ p : Equiv.Perm (J n), ∀ i,
    (w (e i) = e (p i) ∧ w (f i) = f (p i)) ∨
    (w (e i) = f (p i) ∧ w (f i) = e (p i)) := by
  have ha (i : J n) : ∃ j : J n, (w (e i) = e j ∧ w (f i) = f j) ∨
      (w (e i) = f j ∧ w (f i) = e j) := by
    have he : w (f i) = bar (w (e i)) := hw (e i)
    rcases h : w (e i) with j|j|⟨⟩
    · exact ⟨j,Or.inl ⟨rfl,by rw [he,h];rfl⟩⟩
    · exact ⟨j,Or.inr ⟨rfl,by rw [he,h];rfl⟩⟩
    have hf : e i = z := w.injective (h.trans hw.z.symm)
    cases hf
  choose p hp using ha
  have hi : Function.Injective p := by
    intro i j hij
    rcases hp i with ⟨ie,_⟩|⟨ie,_⟩ <;> rcases hp j with ⟨je,jf⟩|⟨je,jf⟩
    · rw [hij] at ie
      exact Sum.inl.inj (w.injective (ie.trans je.symm))
    · rw [hij] at ie
      cases w.injective (ie.trans jf.symm)
    · rw [hij] at ie
      cases w.injective (ie.trans jf.symm)
    rw [hij] at ie
    exact Sum.inl.inj (w.injective (ie.trans je.symm))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩

theorem signed_Q (hw : Signed w) {a : M k n} {s : k} (hs : s*s=1)
    (ha : ∀ (x : P k n) i, a.mulVec x (w i) = (if i = z then s else 1) * x i)
    (x : P k n) : Q (a.mulVec x) = Q x := by
  obtain ⟨p,hp⟩ := signed_pairs hw
  have he (i : J n) : a.mulVec x (w (e i)) = x (e i) := by
    rw [ha,ite_eq_right (show e i ≠ z by intro h;cases h),one_mul]
  have hf (i : J n) : a.mulVec x (w (f i)) = x (f i) := by
    rw [ha,ite_eq_right (show f i ≠ z by intro h;cases h),one_mul]
  have hz := ha x z
  rw [hw.z,ite_eq_left rfl] at hz
  rw [Q,Q,hz,mul_pow,pow_two s,hs,one_mul]
  congr 1
  rw [← Equiv.sum_comp p (fun i => a.mulVec x (e i) * a.mulVec x (f i))]
  apply Finset.sum_congr rfl
  intro i _
  rcases hp i with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [← h1,← h2,he,hf]
  rw [← h1,← h2,he,hf,mul_comm]

theorem represent (g : G →* M k n) (hg : model g) (w : Equiv.Perm (I n)) (hw : Signed w) :
    ∃ a : G, ∀ i : I n, ∃ c : k, c ≠ 0 ∧ (i ≠ z → c = 1) ∧
      (g a).mulVec (Pi.single i 1) = Pi.single (w i) c := by
  let s : k := Equiv.Perm.sign w
  have hs : s*s = 1 := by
    unfold s
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h|h <;> simp [h]
  let d : I n → k := fun i => if i = z then s else 1
  let A := (Matrix.diagonal d).submatrix id w
  have hd (i) : d (w i) = d i := by
    have hz : w i = z ↔ i = z := by
      constructor
      · intro h
        exact w.injective (h.trans hw.z.symm)
      rintro rfl
      exact hw.z
    simp only [d,hz]
  have he (x : P k n) (i) : A.mulVec x (w i) = d i * x i := by
    simp only [A,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id_eq,Matrix.diagonal_apply,
      EmbeddingLike.apply_eq_iff_eq,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,hd]
  have hdet : A.det = 1 := by
    rw [show A = (Matrix.diagonal d).submatrix id w from rfl,Matrix.det_permute',
      Matrix.det_diagonal]
    have hprod : ∏ i, d i = s := by simp [d]
    rw [hprod]
    exact hs
  obtain ⟨a,ha⟩ := (hg _).mpr ⟨hdet,signed_Q hw hs he⟩
  refine ⟨a,fun i => ⟨d i,?_,fun hi => ite_eq_right hi,?_⟩⟩
  · by_cases h : i = z
    · rw [show d i = s from ite_eq_left h]
      exact left_ne_zero_of_mul_eq_one hs
    rw [show d i = 1 from ite_eq_right h]
    exact one_ne_zero
  funext j
  obtain ⟨l,rfl⟩ := w.surjective j
  rw [ha,he]
  by_cases h : l = i
  · subst l
    simp
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne (w.injective.ne h),mul_zero]

end IW
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a r : G} {w : Equiv.Perm (I n)}

theorem up_borel (h : Up (grad n) g a) : B g a := by
  intro i j hij
  exact h.tri hij

theorem pivot_fit (hr : MonoRep g w r) {v : I n → P k n}
    (hv : ∀ i j, grad n i ≤ grad n j → v i j = if j=i then 1 else 0)
    (hcol : ∀ i, Low (grad n) (grad n (w i)) ((g a).mulVec (v i))) :
    IFreq.Fit (grad n ∘ w) (grad n) (g (a⁻¹*r)) := by
  intro i
  refine ⟨(g r⁻¹).mulVec ((g a).mulVec (v i)),?_,?_⟩
  · intro j hj
    rw [hr.back,hcol i _ hj,mul_zero]
  intro j hj
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← map_mul,← map_mul,mul_inv_cancel_right,
    inv_mul_cancel,map_one,Matrix.one_mulVec,hv i _ hj]

theorem bruhat (hg : model g) (a : G) :
    ∃ (w : Equiv.Perm (I n)) (r b c : G),
      Signed w ∧ MonoRep g w r ∧ B g b ∧ B g c ∧ a=b*r*c := by
  obtain ⟨w,v,hw,hv,hy⟩ := has_pivots hg a
  obtain ⟨r,hr⟩ := IW.represent g hg w hw
  change MonoRep g w r at hr
  have hd : Axis (grad n) (2*n) := grade_bar _
  obtain ⟨u,hu,hb⟩ := fit_lift hg (hd.comp hw) (pivot_fit hr hv hy)
  rw [mul_inv_rev,inv_inv] at hb
  have hc : (g (a*u*r⁻¹)).BlockTriangular (grad n) := by
    apply (hr.tri (a*u*r⁻¹) _).mp
    rw [mul_assoc r⁻¹, inv_mul_cancel_right]
    simpa only [mul_assoc] using hb
  refine ⟨w,r,a*u*r⁻¹,u⁻¹,hw,hr,?_,binv hg (up_borel hu),?_⟩
  · exact fun _ _ h => hc h
  rw [inv_mul_cancel_right,mul_inv_cancel_right]

end Inert
end

noncomputable section
namespace IT

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b : G}

theorem uone (g : G →* M k n) : U g 1 := by
  intro i j _
  rw [map_one,Matrix.one_apply]

theorem umul (ha : U g a) (hb : U g b) : U g (a*b) := by
  intro i j hij
  rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [ha _ _ le_rfl,ite_eq_left rfl,one_mul,hb _ _ hij]
  · intro l _ hli
    by_cases h : grade n n l ≤ grade n n i
    · rw [ha _ _ h,ite_eq_right (Ne.symm hli),zero_mul]
    · have hlj : l ≠ j := by rintro rfl; exact h hij
      rw [hb l j (by omega),ite_eq_right hlj,mul_zero]
  · simp

theorem inv_entry (ha : U g a) (i j : I n) :
    g a⁻¹ i j + ∑ l ∈ Finset.univ.erase j, g a⁻¹ i l * g a l j =
      if i = j then 1 else 0 := by
  have h : (g a⁻¹ * g a) i j = (1 : M k n) i j := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ j),ha _ _ le_rfl,
    ite_eq_left rfl,mul_one,Matrix.one_apply] at h
  exact h

theorem uinv (ha : U g a) : U g a⁻¹ := by
  intro i j
  induction j using WellFounded.induction (measure (grade n n)).wf with
  | h j ih =>
    intro hij
    have he := inv_entry ha i j
    have hz : ∑ l ∈ Finset.univ.erase j, g a⁻¹ i l * g a l j = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      by_cases h : grade n n l < grade n n j
      · have hil : i ≠ l := by rintro rfl; omega
        rw [ih l h (h.le.trans hij),ite_eq_right hil,zero_mul]
      · rw [ha _ _ (le_of_not_gt h),ite_eq_right (Finset.ne_of_mem_erase hl),mul_zero]
    rw [hz,add_zero] at he
    exact he

def unip (g : G →* M k n) : Subgroup G where
  carrier := {a | U g a}
  one_mem' := uone g
  mul_mem' := umul
  inv_mem' := uinv

theorem adjacent (ha : U g a) (hb : U g b) (i j : I n)
    (hij : grade n n j = grade n n i + 1) :
    g (a*b) i j = g a i j + g b i j := by
  have hne : i ≠ j := by rintro rfl; omega
  have h (l : I n) : g a i l * g b l j =
      (if j = l then g a i j else 0) + (if i = l then g b i j else 0) := by
    by_cases hli : i = l
    · subst l
      rw [ha _ _ le_rfl,ite_eq_left rfl,ite_eq_right (Ne.symm hne),ite_eq_left rfl,one_mul,zero_add]
    by_cases hlj : j = l
    · subst l
      rw [hb _ _ le_rfl,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right hne,mul_one,add_zero]
    rw [ite_eq_right hli,ite_eq_right hlj,add_zero]
    by_cases hl : grade n n l ≤ grade n n i
    · rw [ha _ _ hl,ite_eq_right hli,zero_mul]
    · rw [hb _ _ (by omega),ite_eq_right (Ne.symm hlj),mul_zero]
  rw [map_mul,Matrix.mul_apply]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem adjacent_mid (hn : 2 ≤ n) (ha : U g a) (hb : U g b) :
    mid (fun j => g (a*b) j (f ⟨n-1,by omega⟩)) =
      mid (fun j => g a j (f ⟨n-1,by omega⟩)) + mid (fun j => g b j (f ⟨n-1,by omega⟩)) := by
  funext j
  simp only [mid,Pi.add_apply]
  split
  · apply adjacent ha hb
    simp only [grade,f,Sum.elim_inr,Sum.elim_inl] at *
    omega
  · exact (zero_add _).symm

theorem zeta_one (hn : 2 ≤ n) (g : G →* M k n) (ψ : k → ℂ)
    (L : P k n →ₗ[k] k) (c : A k n) (h0 : ψ 0 = 1) : ζ hn g ψ L c 1 = 1 := by
  have h2 : mid (fun j => g 1 j (f ⟨n-1,by omega⟩)) = 0 := by
    funext j
    rw [mid,Pi.zero_apply,map_one,Matrix.one_apply]
    split
    · apply ite_eq_right
      intro he
      subst j
      simp only [grade,f,Sum.elim_inr,Sum.elim_inl] at *
      omega
    · rfl
  unfold ζ
  rw [h2,map_zero,add_zero,Finset.sum_eq_zero,h0]
  intro i _
  rw [map_one,Matrix.one_apply,ite_eq_right,mul_zero]
  intro he
  simp only [e,Sum.inl.injEq] at he
  have := congrArg Fin.val he
  simp at this

theorem zeta_mul (hn : 2 ≤ n) (g : G →* M k n) (ψ : k → ℂ)
    (L : P k n →ₗ[k] k) (c : A k n) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (a : G) (ha : U g a) (b : G) (hb : U g b) :
    ζ hn g ψ L c (a*b) = ζ hn g ψ L c a * ζ hn g ψ L c b := by
  unfold ζ
  rw [← hψ,adjacent_mid hn ha hb,map_add]
  apply congrArg ψ
  rw [add_add_add_comm _ (L _) _ (L _),← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  apply adjacent ha hb
  simp only [grade,e,Sum.elim_inl]
  omega

end IT
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b : G} {d : I n → ℕ}

abbrev lev (n : ℕ) := grade n n

theorem coarse_le {t : ℕ} (ht : t ≤ 2*n) {i j : I n} (h : grad n i ≤ grad n j) :
    grade n t i ≤ grade n t j := by
  rcases i with i|i|⟨⟩ <;> rcases j with j|j|⟨⟩ <;>
    simp only [grad,grade,Sum.elim_inl,Sum.elim_inr] at * <;> omega

theorem b_lev (ha : B g a) : (g a).BlockTriangular (lev n) := by
  intro i j h
  exact ha i j (lt_of_not_ge (fun he => h.not_ge (coarse_le (by omega) he)))

theorem u_lev (ha : U g a) : (g a).BlockTriangular (lev n) :=
  IFreq.Minor.Upper.tri (show Up (lev n) g a from fun i j h => ha j i h)

theorem conjugate_up (hg : model g) (hb : (g b).BlockTriangular d)
    (ha : Up d g a) : Up d g (b*a*b⁻¹) := by
  intro j i hij
  have he (l : I n) (hl : d l ≤ d i) : g (b*a) i l = g b i l := by
    rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single l,ha _ _ le_rfl,ite_eq_left rfl,mul_one]
    · intro v _ hv
      by_cases hv' : d v < d i
      · rw [hb hv', zero_mul]
      rw [ha l v (by omega),ite_eq_right hv,mul_zero]
    simp
  have hs : g (b*a*b⁻¹) i j = g (b*b⁻¹) i j := by
    rw [map_mul,Matrix.mul_apply,map_mul g b b⁻¹,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rcases le_or_gt (d l) (d i) with hl|hl
    · rw [he l hl]
    rw [tri_inv hg hb (hij.trans_lt hl),mul_zero,mul_zero]
  rw [hs,mul_inv_cancel,map_one,Matrix.one_apply]

theorem normalize_U (hg : model g) (hb : (g b).BlockTriangular (lev n))
    (ha : U g a) : U g (b*a*b⁻¹) :=
  fun i j h => conjugate_up hg hb (fun i j h => ha j i h) j i h

theorem left_u_iff (hg : model g) (hb : (g b).BlockTriangular (lev n)) :
    U g (b*a*b⁻¹) ↔ U g a := by
  refine ⟨fun h => ?_,normalize_U hg hb⟩
  have he := normalize_U hg (tri_inv hg hb) h
  simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using he

end Inert
end

noncomputable section
namespace IFreq.Minor

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    {p d : ι → ℕ} {i : ι} {x u v : Matrix ι ι k}
    {A L : Matrix (Rows p d i) ι k} {B : Matrix ι (Rows p d i) k}

theorem restrict_three (ha : After A) (hb : Before B)
    (hu : Upper d u) (hv : v.BlockTriangular p) :
    A*(u*v)*B = cols (A*u)*rows (v*B) := by
  rw [← Matrix.mul_assoc A,Matrix.mul_assoc (A*u)]
  exact restrict_prod (ha.mul hu.tri) (hb.mul hv)

theorem adj_cancel (E C D : Matrix ι ι k) :
    E*D * (C*D).adjugate * C = (C*D).det • E := by
  rw [Matrix.adjugate_mul_distrib,Matrix.mul_assoc E,← Matrix.mul_assoc D,
    Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc E, Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.det_mul, smul_smul, mul_comm D.det]

theorem test_eq (ha : After A) (hb : Before B) (hl : After L) (h : Fit p d x) :
    (L*x*B * (A*x*B).adjugate * A).col i = (A*x*B).det • L.col i := by
  obtain ⟨u,v,rfl,hu,hv⟩ := factor h
  rw [restrict_three ha hb hu hv,restrict_three hl hb hu hv,Matrix.col_mul_eq_mulVec_col,
    ← restrict_col ha hu,← Matrix.col_mul_eq_mulVec_col,adj_cancel]
  rw [← restrict_col hl hu]
  rfl

def probe (k : Type) [Field k] (p d : ι → ℕ) (i j : ι) : Matrix (Rows p d i) ι k :=
  Matrix.of fun _ l => if l=j then 1 else 0

omit [Fintype ι] in
theorem probe_after {j : ι} (hj : d i ≤ d j) : After (probe k p d i j) := by
  intro _ l hl
  exact ite_eq_right (fun e => (hl.trans_le hj).ne (congrArg d e))

theorem probe_mul (j : ι) (x : Matrix ι ι k) (r : Rows p d i) (l : ι) :
    (probe k p d i j*x) r l = x j l := by
  simp [Matrix.mul_apply,probe]

theorem solve (hb : Before B) (hdet : (A*x*B).det ≠ 0)
    (h : ∀ L : Matrix (Rows p d i) ι k, After L →
      (L*x*B * (A*x*B).adjugate * A).col i = (A*x*B).det • L.col i) :
    ∃ v : ι → k, (∀ j, p i < p j → v j = 0) ∧
      ∀ j, d i ≤ d j → x.mulVec v j = if j=i then 1 else 0 := by
  let M := A*x*B
  refine ⟨M.det⁻¹ • (B * (M.adjugate * A)).col i,fun j hj => ?_,fun j hj => ?_⟩
  · rw [Pi.smul_apply]
    change M.det⁻¹ • (B * (M.adjugate * A)) j i = 0
    rw [Matrix.mul_apply]
    simp [fun t => hb j t hj]
  · let L := probe k p d i j
    have he := congrFun (h L (probe_after hj)) (key p d i)
    change (L*x*B*M.adjugate*A) (key p d i) i = M.det • L (key p d i) i at he
    simp only [Matrix.mul_assoc] at he
    dsimp only [L] at he
    rw [probe_mul] at he
    rw [Matrix.mulVec_smul,← Matrix.col_mul_eq_mulVec_col,Pi.smul_apply]
    change M.det⁻¹ • (x*(B*(M.adjugate*A))) j i = _
    rw [he,inv_smul_smul₀ hdet]
    simp [probe,eq_comm]

end IFreq.Minor
end

noncomputable section
namespace IFreq

variable {k ι : Type} [NontriviallyNormedField k] [Fintype ι] [DecidableEq ι]
    {p d : ι → ℕ} {i : ι} {a b x : Matrix ι ι k}

namespace Minor

def Bad (p d : ι → ℕ) (i : ι) (x : Matrix ι ι k) :=
  ∀ (A : Matrix (Rows p d i) ι k) (B : Matrix ι (Rows p d i) k),
    After A → Before B → (A*x*B).det = 0

theorem bad_mul (h : Bad p d i x) (ha : a.BlockTriangular d) (hb : b.BlockTriangular p) :
    Bad p d i (a*x*b) := by
  intro A B hA hB
  have he := h (A*a) (b*B) (hA.mul ha) (hB.mul hb)
  simpa only [Matrix.mul_assoc] using he

theorem good_one (p d : ι → ℕ) (i : ι) : ¬Bad p d i (1 : Matrix ι ι k) := by
  let A : Matrix (Rows p d i) ι k := Matrix.of fun r j => if j=r.val then 1 else 0
  let B : Matrix ι (Rows p d i) k := Matrix.of fun j r => if j=r.val then 1 else 0
  have ha : After A := by
    intro r j hj
    exact ite_eq_right (fun e => (hj.trans_le r.property.1).ne (congrArg d e))
  have hb : Before B := by
    intro j r hj
    exact ite_eq_right (fun e => (r.property.2.trans_lt hj).ne (congrArg p e.symm))
  have he : A*(1 : Matrix ι ι k)*B = 1 := by
    rw [Matrix.mul_one]
    ext r t
    simp [A,B,Matrix.mul_apply,Matrix.one_apply,Subtype.ext_iff,eq_comm]
  intro h
  have hv := h A B ha hb
  rw [he,Matrix.det_one] at hv
  exact one_ne_zero hv

theorem closed_bad (p d : ι → ℕ) (i : ι) :
    IsClosed {x : Matrix ι ι k | Bad p d i x} := by
  simp only [Bad,Set.ofPred_forall]
  refine isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ?_
  have h : Continuous (fun x : Matrix ι ι k => A*x*B) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact isClosed_eq h.matrix_det continuous_const

theorem limit_test {A L : Matrix (Rows p d i) ι k} {B : Matrix ι (Rows p d i) k}
    (ha : After A) (hb : Before B) (hl : After L)
    (hx : x ∈ closure {y | Fit p d y}) :
    (L*x*B * (A*x*B).adjugate * A).col i = (A*x*B).det • L.col i := by
  have h0 : Continuous (fun y : Matrix ι ι k => A*y*B) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h1 : Continuous (fun y : Matrix ι ι k => L*y*B) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h2 := (h1.matrix_mul h0.matrix_adjugate).matrix_mul
    (show Continuous (fun _ : Matrix ι ι k => A) from continuous_const)
  funext r
  have hcl : IsClosed {y : Matrix ι ι k |
      (L*y*B * (A*y*B).adjugate * A) r i = (A*y*B).det * L r i} :=
    isClosed_eq (h2.matrix_elem r i) (h0.matrix_det.mul continuous_const)
  exact closure_minimal (fun y hy => congrFun (test_eq ha hb hl hy) r) hcl hx

end Minor

open Minor

theorem fit_closed (p d : ι → ℕ) :
    ∃ S : Set (Matrix ι ι k), IsClosed S ∧
      (∀ a b : Matrix ι ι k, a.det ≠ 0 → b.det ≠ 0 →
        a.BlockTriangular d → b.BlockTriangular p → ∀ x ∈ S, a*x*b ∈ S) ∧
      (1 : Matrix ι ι k) ∉ S ∧ ∀ x ∈ closure {a | Fit p d a}, x ∉ S → Fit p d x := by
  classical
  refine ⟨⋃ i, {x | Bad p d i x},isClosed_iUnion_of_finite (closed_bad p d),
    fun a b _ _ ha hb x hx => ?_,fun h => ?_,fun x hx hn i => ?_⟩
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,bad_mul hi ha hb⟩
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact good_one p d i hi
  have hi : ¬Bad p d i x := fun h => hn (Set.mem_iUnion.mpr ⟨i,h⟩)
  unfold Bad at hi
  push Not at hi
  obtain ⟨A,B,ha,hb,hdet⟩ := hi
  exact solve hb hdet (fun L hl => limit_test ha hb hl hx)

end IFreq
end

namespace IT

variable {D : Type} [Group D]

def orbit (P U : Subgroup D) (x : D) : Set D :=
  {y | ∃ p ∈ P, ∃ u ∈ U, y = p*x*u}

def Stable (P U : Subgroup D) (S : Set D) : Prop :=
  ∀ x ∈ S, ∀ p ∈ P, ∀ u ∈ U, p*x*u ∈ S

def hits (P U : Subgroup D) (O : Set D) : Set D :=
  {x | ∃ p ∈ P, ∃ u ∈ U, p*x*u ∈ O}

variable {P U : Subgroup D} {O Y T K : Set D} {x : D}

theorem self_orbit (P U : Subgroup D) (x : D) : x ∈ orbit P U x :=
  ⟨1,P.one_mem,1,U.one_mem,by rw [one_mul,mul_one]⟩

theorem Stable.orbit_subset (hY : Stable P U Y) (hx : x ∈ Y) : orbit P U x ⊆ Y := by
  rintro _ ⟨p,hp,u,hu,rfl⟩
  exact hY x hx p hp u hu

theorem hits_mem (P U : Subgroup D) (hx : x ∈ O) : x ∈ hits P U O :=
  ⟨1,P.one_mem,1,U.one_mem,by simpa only [one_mul,mul_one] using hx⟩

theorem hits_stable (P U : Subgroup D) (O : Set D) : Stable P U (hits P U O) := by
  rintro x ⟨p,hp,u,hu,h⟩ l hl r hr
  exact ⟨p*l⁻¹,P.mul_mem hp (P.inv_mem hl),r⁻¹*u,U.mul_mem (U.inv_mem hr) hu,
    by simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using h⟩

theorem Stable.diff (hY : Stable P U Y) (hO : Stable P U O) : Stable P U (Y \ O) := by
  intro x hx p hp u hu
  refine ⟨hY _ hx.1 _ hp _ hu,fun h => hx.2 ?_⟩
  have h' := hO _ h _ (P.inv_mem hp) _ (U.inv_mem hu)
  simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel_left,mul_one] using h'

variable [TopologicalSpace D] {f : ℕ → D → ℂ}

structure Persistent (P U : Subgroup D) (f : ℕ → D → ℂ) (Y : Set D) : Prop where
  closed : IsClosed Y
  stable : Stable P U Y
  witness : ∀ m, ∃ x ∈ Y, f m x ≠ 0

theorem minimal_persistent [T2Space D] (P U : Subgroup D) (K T : Set D)
    (f : ℕ → D → ℂ) (hK : IsCompact K) (hPK : ∀ x, ∃ p ∈ P, ∃ k ∈ K, x = p*k)
    (hclosed : ∀ m, IsClosed {x | f m x ≠ 0})
    (hleft : ∀ m, ∀ p ∈ P, ∀ x, f m x = 0 → f m (p*x) = 0)
    (hT : Persistent P U f T) :
    ∃ Y, Y ⊆ T ∧ Persistent P U f Y ∧ ∀ Z ⊆ Y, Persistent P U f Z → Y ⊆ Z := by
  let E := {Z | Z ⊆ T ∧ Persistent P U f Z}
  have lower (c : Set (Set D)) (hc : c ⊆ E) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
      ∃ Z ∈ E, ∀ W ∈ c, Z ⊆ W := by
    let _ : Nonempty ↥c := hne.to_subtype
    let Z := ⋂ W : ↥c, W.val
    have hsub (W) (hw : W ∈ c) : Z ⊆ W := Set.iInter_subset (fun A : ↥c => A.val) ⟨W,hw⟩
    obtain ⟨W,hw⟩ := hne
    refine ⟨Z,⟨(hsub W hw).trans (hc hw).1,?_,?_,?_⟩,hsub⟩
    · exact isClosed_iInter fun i => (hc i.property).2.closed
    · intro x hx p hp u hu
      exact Set.mem_iInter.mpr fun i =>
        (hc i.property).2.stable _ (Set.mem_iInter.mp hx i) _ hp _ hu
    · intro m
      let F (i : ↥c) := K ∩ (i.val ∩ {x | f m x ≠ 0})
      have hdir : Directed (· ⊇ ·) F := by
        intro i j
        rcases hchain.total i.property j.property with h|h
        · exact ⟨i,Set.Subset.rfl,fun _ hx => ⟨hx.1,h hx.2.1,hx.2.2⟩⟩
        · exact ⟨j,fun _ hx => ⟨hx.1,h hx.2.1,hx.2.2⟩,Set.Subset.rfl⟩
      have hnon (i : ↥c) : (F i).Nonempty := by
        obtain ⟨x,hx,hn⟩ := (hc i.property).2.witness m
        obtain ⟨p,hp,k,hk,rfl⟩ := hPK x
        have h := (hc i.property).2.stable _ hx _ (P.inv_mem hp) _ U.one_mem
        rw [inv_mul_cancel_left,mul_one] at h
        exact ⟨k,hk,h,fun h0 => hn (hleft m _ hp _ h0)⟩
      have hcp (i : ↥c) : IsCompact (F i) :=
        hK.inter_right ((hc i.property).2.closed.inter (hclosed m))
      obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F hdir hnon hcp (fun i => (hcp i).isClosed)
      exact ⟨x,Set.mem_iInter.mpr (fun i => (Set.mem_iInter.mp hx i).2.1),
        (Set.mem_iInter.mp hx ⟨W,hw⟩).2.2⟩
  obtain ⟨Y,hs,hmin⟩ := zorn_superset_nonempty E lower T ⟨Set.Subset.rfl,hT⟩
  exact ⟨Y,hs,hmin.prop.2,fun Z hZ hp => hmin.2 ⟨hZ.trans hs,hp⟩ hZ⟩

variable [IsTopologicalGroup D]

theorem hits_open (P U : Subgroup D) (ho : IsOpen O) : IsOpen (hits P U O) := by
  have he : hits P U O = ⋃ p ∈ P, ⋃ u ∈ U, (fun x => p*x*u) ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨p,hp,u,hu,h⟩
      exact Set.mem_iUnion₂.mpr ⟨p,hp,Set.mem_iUnion₂.mpr ⟨u,hu,h⟩⟩
    · intro h
      obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp h
      exact ⟨p,hp,u,hu,h⟩
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem late_hits (hY : Persistent P U f Y)
    (hmin : ∀ Z ⊆ Y, Persistent P U f Z → Y ⊆ Z)
    (habs : ∀ m l, m ≤ l → ∀ x, (∀ u ∈ U, f m (x*u) = 0) → f l x = 0)
    (ho : IsOpen O) (hne : (Y ∩ O).Nonempty) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x ∈ Y, f m x ≠ 0 → x ∈ hits P U O := by
  let Z := Y \ hits P U O
  have hs : Stable P U Z := hY.stable.diff (hits_stable _ _ _)
  have hz : ∃ m : ℕ, ∀ x ∈ Z, f m x = 0 := by
    by_contra! hn
    obtain ⟨x,hx,hxo⟩ := hne
    exact (hmin Z Set.sdiff_subset ⟨hY.closed.inter (hits_open _ _ ho).isClosed_compl,hs,hn⟩ hx).2
      (hits_mem _ _ hxo)
  obtain ⟨m₀,hm⟩ := hz
  refine ⟨m₀,fun m hl x hx hn => ?_⟩
  by_contra he
  apply hn
  apply habs m₀ m hl
  intro u hu
  exact hm _ (by simpa only [one_mul] using hs x ⟨hx,he⟩ _ P.one_mem u hu)

end IT

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
    {g : G →* M k n} {r c : G} {w : Equiv.Perm (I n)} {p : I n → ℕ}

theorem fit_double (hg : model g) (hp : Axis p m) (hw : Signed w)
    (hr : MonoRep g w r) (hc : (g c).BlockTriangular (lev n)) (x : G) :
    x ∈ IT.orbit (triSub p hg) (IT.unip g) (r*c) ↔
      IFreq.Fit (p ∘ w) (lev n) (g (c*x⁻¹*r)) := by
  rw [fit_iff hg (hp.comp hw)]
  constructor
  · rintro ⟨a,ha,u,hu,rfl⟩
    have hv := normalize_U hg hc (IT.uinv (show U g u from hu))
    refine ⟨_,r⁻¹*a⁻¹*r,show Up (lev n) g (c*u⁻¹*c⁻¹) from fun i j h => hv j i h,
      (hr.tri _ p).mpr ((triSub p hg).inv_mem ha),?_⟩
    simp only [mul_inv_rev,mul_assoc]
  rintro ⟨u,b,hu,hb,he⟩
  have hu' : U g u := fun i j h => hu j i h
  refine ⟨r*b⁻¹*r⁻¹,(hr.ftri _ p).mpr (tri_inv hg hb),
    c⁻¹*u⁻¹*c,?_,?_⟩
  · have h := normalize_U hg (tri_inv hg hc) (IT.uinv hu')
    rw [inv_inv] at h
    exact h
  have hh := congrArg (fun z => r*z⁻¹*c) he
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,
    mul_inv_cancel,inv_mul_cancel,mul_one] using hh

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem cell_boundary (hg : model g) (cg : Continuous g) (hp : Axis p m)
    (hw : Signed w) (hr : MonoRep g w r) :
    ∃ T : Set G, IsClosed T ∧ IT.Stable (triSub p hg) (triSub (lev n) hg) T ∧
      r ∉ T ∧ ∀ c : G, (g c).BlockTriangular (lev n) →
        closure (IT.orbit (triSub p hg) (IT.unip g) (r*c)) \
          IT.orbit (triSub p hg) (IT.unip g) (r*c) ⊆ T := by
  obtain ⟨S,hS,hstab,h1,ht⟩ := IFreq.fit_closed (k:=k) (p ∘ w) (lev n)
  have hdet (a : G) : (g a).det ≠ 0 := by rw [md hg];exact one_ne_zero
  let T := {x : G | g (x⁻¹*r) ∈ S}
  refine ⟨T,hS.preimage (cg.comp (continuous_inv.mul continuous_const)),?_,?_,?_⟩
  · intro x hx a ha u hu
    have H := hstab _ _ (hdet u⁻¹) (hdet (r⁻¹*a⁻¹*r)) (tri_inv hg hu)
      ((hr.tri _ p).mpr ((triSub p hg).inv_mem ha)) _ hx
    change g ((a*x*u)⁻¹*r) ∈ S
    rw [← map_mul,← map_mul] at H
    simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left] using H
  · intro he
    change g (r⁻¹*r) ∈ S at he
    rw [inv_mul_cancel,map_one] at he
    exact h1 he
  intro c hc x hx
  by_contra hn
  have hh : Continuous (fun x : G => g (c*x⁻¹*r)) :=
    cg.comp ((continuous_const.mul continuous_inv).mul continuous_const)
  have hcl : g (c*x⁻¹*r) ∈ closure {a | IFreq.Fit (p ∘ w) (lev n) a} := by
    apply closure_minimal (s:=IT.orbit (triSub p hg) (IT.unip g) (r*c))
      (t:=(fun x : G => g (c*x⁻¹*r)) ⁻¹' closure {a | IFreq.Fit (p ∘ w) (lev n) a}) _
      (isClosed_closure.preimage hh) hx.1
    exact fun y hy => subset_closure ((fit_double hg hp hw hr hc y).mp hy)
  apply hx.2
  apply (fit_double hg hp hw hr hc x).mpr
  apply ht _ hcl
  intro hcx
  have e := hstab _ _ (hdet c⁻¹) (hdet 1) (tri_inv hg hc)
    (show (g 1).BlockTriangular (p ∘ w) by rw [map_one];exact Matrix.blockTriangular_one) _ hcx
  apply hn
  rw [map_one,mul_one,← map_mul,← mul_assoc,inv_mul_cancel_left] at e
  exact e

end Inert
end

end LiuInert

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul

/- 张量位置的重标记、行对称与列交替、成对插入与收缩，以及相应的等变性。 -/

-- 标准杨表的坐标定义。
section
namespace OW

abbrev Box {r : ℕ} (l : Fin r → ℕ) := Sigma (fun i : Fin r => Fin (l i))
abbrev Tableau {r : ℕ} (l : Fin r → ℕ) :=
  {e : Box l ≃ Fin (∑ i, l i) //
    (∀ a b : Box l, a.1 = b.1 → a.2.val < b.2.val → e a < e b) ∧
    (∀ a b : Box l, a.2.val = b.2.val → a.1 < b.1 → e a < e b)}

end OW
end

-- 冻结声明中的群代数系数与左理想维数。
section
namespace OW

noncomputable def y (E : Type) [Field E] {r : ℕ} (l : Fin r → ℕ) (g : Equiv.Perm (Box l)) : E := by
  classical
  exact ∑ s : Equiv.Perm (Box l), ∑ t : Equiv.Perm (Box l),
    if (∀ b, (s b).1 = b.1) ∧ (∀ b, (t b).2.val = b.2.val) ∧ s * t = g
    then (((Equiv.Perm.sign t : ℤˣ) : ℤ) : E) else 0

noncomputable def dimSpecht (E : Type) [Field E] {r : ℕ} (l : Fin r → ℕ) : ℕ :=
  Module.finrank E (Submodule.span E (Set.range (fun s : Equiv.Perm (Box l) =>
    fun t : Equiv.Perm (Box l) => y E l (s⁻¹ * t))))

end OW
end

-- 位置置换和分块算子。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

abbrev Mat (E I A B : Type) := Matrix (A → I) (B → I) E

variable {A B C D J K : Type} {E : Type} [Field E] {I : Type} [Fintype I] [DecidableEq I]

def permM (E : Type) [Field E] (I : Type) [DecidableEq I] {A B : Type}
    [Fintype A] (e : A ≃ B) : Mat E I B A :=
  Matrix.of fun i j => if i ∘ e = j then 1 else 0

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [Fintype I] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem permM_apply (e : A ≃ B) (i : B → I) (j : A → I) :
    permM E I e i j = if i ∘ e = j then 1 else 0 := rfl

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem permM_mul (e : A ≃ B) (X : Mat E I A C) (i : B → I) (j : C → I) :
    (permM E I e * X) i j = X (i ∘ e) j := by
  simp [Matrix.mul_apply, permM_apply]

omit [Fintype C] [DecidableEq C] in
theorem mul_permM (X : Mat E I C B) (e : A ≃ B) (i : C → I) (j : A → I) :
    (X * permM E I e) i j = X i (j ∘ e.symm) := by
  rw [Matrix.mul_apply, sum_eq_single_of_mem (j ∘ e.symm) (mem_univ _)]
  · have : (j ∘ e.symm) ∘ e = j := by funext x; simp
    rw [permM_apply, ite_eq_left this, mul_one]
  · intro k _ hk
    rw [permM_apply, ite_eq_right, mul_zero]
    exact fun h => hk (by rw [← h]; funext x; simp)

theorem permM_comp (e : A ≃ B) (f : B ≃ C) :
    permM E I f * permM E I e = permM E I (e.trans f) := by
  ext i j
  rw [permM_mul]
  rfl

theorem permM_prod (s t : Perm A) :
    permM E I s * permM E I t = permM E I (s * t) := permM_comp t s

@[simp] theorem permM_refl : permM E I (Equiv.refl A) = 1 := by
  ext i j
  rw [permM_apply, Matrix.one_apply]
  rfl

@[simp] theorem permM_one : permM E I (1 : Perm A) = 1 := permM_refl

theorem permM_transpose (e : A ≃ B) :
    (permM E I e).transpose = permM E I e.symm := by
  ext i j
  rw [Matrix.transpose_apply, permM_apply, permM_apply]
  congr 1
  apply propext
  constructor
  · intro h
    rw [← h]
    funext x
    simp
  · intro h
    rw [← h]
    funext x
    simp

def blocks (a : A → J) : Finset (Perm A) :=
  univ.filter (fun s => ∀ x, a (s x) = a x)

@[simp] theorem mem_blocks (a : A → J) (s : Perm A) :
    s ∈ blocks a ↔ ∀ x, a (s x) = a x := by simp [blocks]

theorem blocks_mul {a : A → J} {s t : Perm A} (hs : s ∈ blocks a) (ht : t ∈ blocks a) :
    s * t ∈ blocks a := by
  rw [mem_blocks] at *
  intro x
  rw [Perm.mul_apply, hs, ht]

theorem blocks_inv {a : A → J} {s : Perm A} (hs : s ∈ blocks a) : s⁻¹ ∈ blocks a := by
  rw [mem_blocks] at *
  intro x
  simpa using (hs (s⁻¹ x)).symm

@[simp] theorem blocks_one (a : A → J) : (1 : Perm A) ∈ blocks a :=
  (mem_blocks _ _).mpr fun _ => rfl

def sgn (E : Type) [Field E] (s : Perm A) : E := (((Perm.sign s : ℤˣ) : ℤ) : E)

theorem sgn_mul (s t : Perm A) : sgn E (s * t) = sgn E s * sgn E t := by
  simp [sgn, Perm.sign_mul]

theorem sgn_sq (s : Perm A) : sgn E s * sgn E s = 1 := by
  rw [← show sgn E s⁻¹ = sgn E s by simp [sgn, Perm.sign_inv], ← sgn_mul]
  simp [sgn, Perm.sign_mul, Perm.sign_inv, Int.units_mul_self]

def rows (E : Type) [Field E] (I : Type) [DecidableEq I] (a : A → J) : Mat E I A A :=
  ∑ s ∈ blocks a, permM E I s

def cols (E : Type) [Field E] (I : Type) [DecidableEq I] (b : A → J) : Mat E I A A :=
  ∑ t ∈ blocks b, sgn E t • permM E I t

def Y (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I] {r : ℕ}
    (l : Fin r → ℕ) : Mat E I (Box l) (Box l) :=
  rows E I (fun x : Box l => x.1) * cols E I (fun x : Box l => x.2.val)

theorem rows_transpose (a : A → J) : (rows E I a).transpose = rows E I a := by
  rw [rows, Matrix.transpose_sum]
  refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹)
    (fun _ h => blocks_inv h) (fun _ h => blocks_inv h)
    (fun s _ => inv_inv s) (fun s _ => inv_inv s) ?_
  intro s _
  exact permM_transpose s

theorem cols_transpose (a : A → J) : (cols E I a).transpose = cols E I a := by
  rw [cols, Matrix.transpose_sum]
  refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹)
    (fun _ h => blocks_inv h) (fun _ h => blocks_inv h)
    (fun s _ => inv_inv s) (fun s _ => inv_inv s) ?_
  intro s _
  rw [Matrix.transpose_smul, permM_transpose]
  simp only [sgn, Perm.sign_inv]
  rfl

theorem permM_rows {a : A → J} {s : Perm A} (h : s ∈ blocks a) :
    permM E I s * rows E I a = rows E I a := by
  rw [rows, Matrix.mul_sum]
  refine sum_bij' (fun t _ => s * t) (fun t _ => s⁻¹ * t)
    (fun _ ht => blocks_mul h ht) (fun _ ht => blocks_mul (blocks_inv h) ht)
    (fun t _ => inv_mul_cancel_left s t) (fun t _ => mul_inv_cancel_left s t) ?_
  intro t _
  exact permM_prod s t

theorem rows_permM {a : A → J} {s : Perm A} (h : s ∈ blocks a) :
    rows E I a * permM E I s = rows E I a := by
  rw [rows, Matrix.sum_mul]
  refine sum_bij' (fun t _ => t * s) (fun t _ => t * s⁻¹)
    (fun _ ht => blocks_mul ht h) (fun _ ht => blocks_mul ht (blocks_inv h))
    (fun t _ => mul_inv_cancel_right t s) (fun t _ => inv_mul_cancel_right t s) ?_
  intro t _
  exact permM_prod t s

theorem permM_cols {a : A → J} {s : Perm A} (h : s ∈ blocks a) :
    permM E I s * cols E I a = sgn E s • cols E I a := by
  rw [cols, Matrix.mul_sum, Finset.smul_sum]
  refine sum_bij' (fun t _ => s * t) (fun t _ => s⁻¹ * t)
    (fun _ ht => blocks_mul h ht) (fun _ ht => blocks_mul (blocks_inv h) ht)
    (fun t _ => inv_mul_cancel_left s t) (fun t _ => mul_inv_cancel_left s t) ?_
  intro t _
  rw [Matrix.mul_smul, permM_prod, smul_smul, sgn_mul, ← mul_assoc, sgn_sq, one_mul]

theorem cols_permM {a : A → J} {s : Perm A} (h : s ∈ blocks a) :
    cols E I a * permM E I s = sgn E s • cols E I a := by
  rw [cols, Matrix.sum_mul, Finset.smul_sum]
  refine sum_bij' (fun t _ => t * s) (fun t _ => t * s⁻¹)
    (fun _ ht => blocks_mul ht h) (fun _ ht => blocks_mul ht (blocks_inv h))
    (fun t _ => mul_inv_cancel_right t s) (fun t _ => inv_mul_cancel_right t s) ?_
  intro t _
  rw [Matrix.smul_mul, permM_prod, smul_smul, sgn_mul, mul_left_comm, sgn_sq, mul_one]

end OW
end
end

-- 一次插入全部新格。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {A B P : Type} {E : Type} [Field E] {I : Type} [DecidableEq I]

def cup [Fintype A] [Fintype P] (H : Matrix I I E) (e : (A ⊕ (P ⊕ P)) ≃ B) :
    Mat E I B A :=
  Matrix.of fun v u =>
    (if (fun z => v (e (.inl z))) = u then (1 : E) else 0) *
      ∏ p : P, H (v (e (.inr (.inl p)))) (v (e (.inr (.inr p))))

def hyp (r : ℕ) : Matrix (Fin r × Bool) (Fin r × Bool) ℚ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then (1 : ℚ) else 0

theorem Y_expand [Fintype I] {r : ℕ} (l : Fin r → ℕ) :
    Y E I l =
      ∑ s ∈ blocks (fun x : Box l => x.1), ∑ t ∈ blocks (fun x : Box l => x.2.val),
        sgn E t • permM E I (s * t) := by
  rw [Y, rows, cols, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, permM_prod]

end OW
end
end

-- 单对插入的矩阵元。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {A B C : Type} {E : Type} [Field E] {I : Type} [DecidableEq I]

def plug [Fintype A] (H : Matrix I I E) (e : (A ⊕ Bool) ≃ B) : Mat E I B A :=
  Matrix.of fun v u =>
    (if (fun z => v (e (.inl z))) = u then (1 : E) else 0) *
      H (v (e (.inr false))) (v (e (.inr true)))

def joinWord (e : (A ⊕ Bool) ≃ B) (u : A → I) (x y : I) : B → I :=
  (Sum.elim u (fun b => if b then y else x)) ∘ e.symm

omit [DecidableEq I] in
@[simp] theorem join_old (e : (A ⊕ Bool) ≃ B) (u : A → I) (x y : I) (a : A) :
    joinWord e u x y (e (.inl a)) = u a := by simp [joinWord]

omit [DecidableEq I] in
@[simp] theorem join_F (e : (A ⊕ Bool) ≃ B) (u : A → I) (x y : I) :
    joinWord e u x y (e (.inr false)) = x := by simp [joinWord]

omit [DecidableEq I] in
@[simp] theorem join_T (e : (A ⊕ Bool) ≃ B) (u : A → I) (x y : I) :
    joinWord e u x y (e (.inr true)) = y := by simp [joinWord]

def wordEquiv (I : Type) (e : (A ⊕ Bool) ≃ B) :
    ((A → I) × I × I) ≃ (B → I) where
  toFun v := joinWord e v.1 v.2.1 v.2.2
  invFun t := (fun a => t (e (.inl a)), t (e (.inr false)), t (e (.inr true)))
  left_inv := by
    rintro ⟨u,x,y⟩
    simp
  right_inv := by
    intro t
    funext b
    obtain ⟨a,rfl⟩ := e.surjective b
    rcases a with a | (_|_)
    · exact join_old _ _ _ _ _
    · exact join_F _ _ _ _
    · exact join_T _ _ _ _

theorem plug_mul [Fintype A] [DecidableEq A] (H : Matrix I I E) (e : (A ⊕ Bool) ≃ B)
    [Fintype I] (X : Mat E I A C) (v : B → I) (u : C → I) :
    (plug H e * X) v u = H (v (e (.inr false))) (v (e (.inr true))) *
      X (fun z => v (e (.inl z))) u := by
  simp [Matrix.mul_apply, plug, ite_mul]

omit [DecidableEq I] in
theorem sum_join [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]
    (e : (A ⊕ Bool) ≃ B) (f : (B → I) → E) :
    (∑ v, f v) = ∑ u : A → I, ∑ x : I, ∑ y : I, f (joinWord e u x y) := by
  rw [← Equiv.sum_comp (wordEquiv I e) f, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, wordEquiv, Equiv.coe_fn_mk]

theorem cap_mul [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]
    (H : Matrix I I E) (e : (A ⊕ Bool) ≃ B) (X : Mat E I B C) (v : A → I) (u : C → I) :
    ((plug H e).transpose * X) v u =
      ∑ x : I, ∑ y : I, H x y * X (joinWord e v x y) u := by
  rw [Matrix.mul_apply, sum_join e]
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · simp [plug]
  · intro k _ hk
    simp [plug, hk]

end OW
end
end

-- 与张量幂作用的相容性。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {A B C J P G : Type} {E : Type} [Field E] {I : Type} [Fintype I] [DecidableEq I]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]

def tensorM (A : Type) [Fintype A] (g : Matrix I I E) : Mat E I A A :=
  Matrix.of fun v u => ∏ z, g (v z) (u z)

def Maps (ρ : G → Matrix I I E) (X : Mat E I A B) : Prop :=
  ∀ g, tensorM A (ρ g) * X = X * tensorM B (ρ g)

variable {ρ : G → Matrix I I E}

omit [DecidableEq I] in
theorem Maps.mul {X : Mat E I A B} {Z : Mat E I B C} (hx : Maps ρ X) (hz : Maps ρ Z) :
    Maps ρ (X * Z) := by
  intro g
  rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hz, Matrix.mul_assoc]

omit [DecidableEq I] in
theorem Maps.smul {X : Mat E I A B} (hx : Maps ρ X) (a : E) :
    Maps ρ (a • X) := by
  intro g
  rw [Matrix.mul_smul, Matrix.smul_mul, hx]

omit [DecidableEq I] in
theorem Maps.sum {s : Finset J} {X : J → Mat E I A B} (hx : ∀ j ∈ s, Maps ρ (X j)) :
    Maps ρ (∑ j ∈ s, X j) := by
  intro g
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun j hj => hx j hj g

theorem Maps.one : Maps ρ (1 : Mat E I A A) := by
  intro g
  rw [Matrix.mul_one, Matrix.one_mul]

theorem Maps.perm (e : A ≃ B) : Maps ρ (permM E I e) := by
  intro g
  ext v u
  rw [mul_permM, permM_mul]
  apply Fintype.prod_equiv e.symm
  intro b
  simp

theorem Maps.rows (a : A → J) : Maps ρ (OW.rows E I a) := by
  exact Maps.sum fun s _ => Maps.perm s

theorem Maps.cols (a : A → J) : Maps ρ (OW.cols E I a) := by
  exact Maps.sum fun s _ => (Maps.perm s).smul _

theorem Maps.young {r : ℕ} (l : Fin r → ℕ) : Maps ρ (Y E I l) :=
  (Maps.rows _).mul (Maps.cols _)

theorem Maps.youngT {r : ℕ} (l : Fin r → ℕ) : Maps ρ (Y E I l).transpose := by
  rw [Y, Matrix.transpose_mul, rows_transpose, cols_transpose]
  exact (Maps.cols _).mul (Maps.rows _)

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem tensorM_transpose (M : Matrix I I E) :
    (tensorM A M).transpose = tensorM A M.transpose := rfl

omit [DecidableEq I] in
theorem Maps.transpose {X : Mat E I A B} (h : Maps (fun g => (ρ g).transpose) X) :
    Maps ρ X.transpose := by
  intro g
  have hz := congrArg Matrix.transpose (h g).symm
  simpa only [Matrix.transpose_mul, tensorM_transpose, Matrix.transpose_transpose] using hz

omit [Fintype I] [DecidableEq A] [DecidableEq B] in
theorem tensorM_join (M : Matrix I I E) (e : (A ⊕ Bool) ≃ B) (v : A → I)
    (x y : I) (u : B → I) :
    tensorM B M (joinWord e v x y) u =
      tensorM A M v (fun z => u (e (.inl z))) *
        (M x (u (e (.inr false))) * M y (u (e (.inr true)))) := by
  unfold tensorM
  simp only [Matrix.of_apply]
  rw [← Equiv.prod_comp e (fun b => M (joinWord e v x y b) (u b)), Fintype.prod_sum_type]
  simp only [join_old, Fintype.prod_bool, join_T, join_F]
  rw [mul_comm (M y _)]

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem mul_cap (D : Matrix I I E) (e : (A ⊕ Bool) ≃ B)
    (X : Mat E I C A) (v : C → I) (u : B → I) :
    (X * (plug D e).transpose) v u = D (u (e (.inr false))) (u (e (.inr true))) *
      X v (fun z => u (e (.inl z))) := by
  have h := plug_mul D e X.transpose u v
  change (X * (plug D e).transpose).transpose u v = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, h]
  rfl

theorem Maps.cap {D : Matrix I I E} (hd : ∀ g, (ρ g).transpose * D * ρ g = D)
    (e : (A ⊕ Bool) ≃ B) : Maps ρ (plug D e).transpose := by
  intro g
  ext v u
  rw [mul_cap, cap_mul]
  let a := u (e (.inr false))
  let b := u (e (.inr true))
  let z := tensorM A (ρ g) v (fun t => u (e (.inl t)))
  have h : D a b = ∑ x, ∑ y, ρ g x a * (D x y * ρ g y b) := by
    have h' := congrArg (fun T : Matrix I I E => T a b) (hd g).symm
    rw [Matrix.mul_assoc] at h'
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum] using h'
  change D a b * z = _
  rw [h, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [tensorM_join]
  change _ = D x y * (z * (ρ g x a * ρ g y b))
  ac_rfl

theorem Maps.plug {H : Matrix I I E} (hh : ∀ g, ρ g * H * (ρ g).transpose = H)
    (e : (A ⊕ Bool) ≃ B) : Maps ρ (OW.plug H e) := by
  have h : Maps (fun g => (ρ g).transpose) (OW.plug H e).transpose := by
    refine Maps.cap ?_ _
    intro g
    rw [Matrix.transpose_transpose, hh]
  simpa only [Matrix.transpose_transpose] using Maps.transpose (ρ := ρ) h

end OW
end
end

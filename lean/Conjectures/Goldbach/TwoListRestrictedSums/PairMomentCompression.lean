import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-!
把成对列的行列式展开压缩成阶数减半的积和式。
先利用总权重守恒排掉不互补的列，再合并每对内部的两种定向。
-/

open Equiv Equiv.Perm Matrix Finset
noncomputable section
namespace TwoListRestrictedSumsPairMoment

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

abbrev Slot (I : Type) := I × Bool

/-- 只对一个二点块翻面。 -/
def turn (b : Bool) : Perm Bool := if b then swap false true else 1

theorem turn_false (b : Bool) : turn b false = b := by cases b <;> decide
theorem turn_true (b : Bool) : turn b true = !b := by cases b <;> decide

/-- 先在每个块内调换，再整体搬移整块。 -/
def transport (p : Perm I × (I → Bool)) : Perm (Slot I) :=
  (prodCongrLeft (fun _ : Bool => p.1)) *
  (prodCongrRight (fun i => turn (p.2 i)))

omit [Fintype I] [DecidableEq I] in
theorem transport_left (p : Perm I × (I → Bool)) (i : I) :
    transport p (i,false) = (p.1 i, p.2 i) := by
  simp [transport, mul_apply, turn_false]

omit [Fintype I] [DecidableEq I] in
theorem transport_right (p : Perm I × (I → Bool)) (i : I) :
    transport p (i,true) = (p.1 i, !p.2 i) := by
  simp [transport, mul_apply, turn_true]

omit [Fintype I] [DecidableEq I] in
theorem transport_injective : Function.Injective (transport (I := I)) := by
  intro p q h
  have he (i : I) := congrArg (fun (π : Perm (Slot I)) => π (i,false)) h
  simp only [transport_left, Prod.mk.injEq] at he
  exact Prod.ext (Perm.ext fun i => (he i).1) (funext fun i => (he i).2)

theorem transport_sign (p : Perm I × (I → Bool)) :
    sign (transport p) = ∏ i, sign (turn (p.2 i)) := by
  rw [transport, sign_mul, sign_prodCongrLeft, sign_prodCongrRight, Fintype.prod_bool,
    Int.units_mul_self, one_mul]

omit [DecidableEq I] in
/-- 恰好取到互补权重的置换必须整块搬移。 -/
theorem transport_range (π : Perm (Slot I))
    (h : ∀ i, π (i,true) = ((π (i,false)).1, !(π (i,false)).2)) :
    ∃ p, transport p = π := by
  let f := fun i : I => (π (i,false)).1
  have hin : Function.Injective f := by
    intro i j hij
    change (π (i,false)).1 = (π (j,false)).1 at hij
    by_cases hb : (π (i,false)).2 = (π (j,false)).2
    · exact congrArg Prod.fst (π.injective (Prod.ext hij hb))
    · have he : π (i,false) = π (j,true) := by
        rw [h]
        refine Prod.ext hij ?_
        change (π (i,false)).2 = !(π (j,false)).2
        grind
      exact congrArg Prod.fst (π.injective he)
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),
    fun i => (π (i,false)).2), ?_⟩
  apply Perm.ext
  rintro ⟨i,b⟩
  cases b
  · rw [transport_left]
    rfl
  · rw [transport_right, h]
    rfl

def alt (M : I → Slot I → Slot I → R) (π : Perm (Slot I)) : R :=
  ((sign π : ℤ) : R) * ∏ i, M i (π (i,false)) (π (i,true))

/-- 每一列对应一张候选表，每一行对应一对互补次数。 -/
def block (M : I → Slot I → Slot I → R) : Matrix I I R :=
  Matrix.of fun j i => M i (j,false) (j,true) - M i (j,true) (j,false)

theorem sum_turns (M : I → Slot I → Slot I → R) (σ : Perm I) :
    (∑ b : I → Bool, alt M (transport (σ,b))) = ∏ i, block M (σ i) i := by
  let A := fun i (b : Bool) =>
    ((sign (turn b) : ℤ) : R) * M i (σ i,b) (σ i,!b)
  have hA (i : I) : block M (σ i) i = ∑ b, A i b := by
    rw [Fintype.sum_bool]
    simp [block, A, turn, sign_swap (show false ≠ true by decide), sub_eq_add_neg, add_comm]
  simp_rw [hA]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  simp only [alt, A, transport_sign, transport_left, transport_right, prod_mul_distrib]
  congr 1
  rw [← Int.cast_prod]
  exact congrArg (fun z : ℤ => (z : R)) (map_prod (Units.coeHom ℤ)
    (fun i => sign (turn (b i))) univ)

/-- 欠权的局部矩为零时，全部存活项都是成对搬移。无需除以二或任何阶乘。 -/
theorem compression (M : I → Slot I → Slot I → R) (w : Slot I → ℕ) (k : ℕ)
    (hpair : ∀ i, w (i,false) + w (i,true) = k)
    (hunique : ∀ a b, w a + w b = k → b = (a.1,!a.2))
    (hzero : ∀ i a b, w a + w b < k → M i a b = 0) :
    (∑ π, alt M π) = (block M).permanent := by
  let S := (univ : Finset (Perm I × (I → Bool))).image transport
  have hrest (π : Perm (Slot I)) (_ : π ∈ univ) (hπ : π ∉ S) : alt M π = 0 := by
    by_contra hne
    have hge (i : I) (_ : i ∈ univ) : k ≤ w (π (i,false)) + w (π (i,true)) := by
      by_contra! hlt
      exact hne (by
        unfold alt
        rw [prod_eq_zero (mem_univ i) (hzero i _ _ hlt), mul_zero])
    have he : (∑ _ : I, k) = ∑ i : I, (w (π (i,false)) + w (π (i,true))) := by
      have hs := Equiv.sum_comp π w
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
      simp only [Fintype.sum_bool, add_comm (w (_,true)) (w (_,false)), hpair] at hs
      rw [← hs]
      exact sum_congr rfl fun i _ => add_comm _ _
    have hall := (sum_eq_sum_iff_of_le hge).mp he
    obtain ⟨p, hp⟩ := transport_range π (fun i => hunique _ _ (hall i (mem_univ _)).symm)
    exact hπ (mem_image.mpr ⟨p, mem_univ _, hp⟩)
  rw [← sum_subset (subset_univ S) hrest]
  dsimp only [S]
  rw [sum_image transport_injective.injOn, Fintype.sum_prod_type]
  exact sum_congr rfl fun σ _ => sum_turns M σ

end TwoListRestrictedSumsPairMoment

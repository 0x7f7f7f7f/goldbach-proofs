import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type} [DecidableEq A]

namespace Paths

private abbrev Tails (J : Finset A) (n : ℕ) :=
  {w : List.Vector A n // only J w.val}

private abbrev emptyUnique (J : Finset A) : Unique (Tails J 0) where
  default := ⟨⟨[], rfl⟩, by simp [only]⟩
  uniq w := Subtype.ext (Subtype.ext (List.length_eq_zero_iff.mp w.val.property))

private def consEquiv (J : Finset A) (n : ℕ) : (↥J × Tails J n) ≃ Tails J (n + 1) where
  toFun v := ⟨⟨v.1.val :: v.2.val.val, by rw [List.length_cons, v.2.val.property]⟩, by
    change only J (v.1.val :: v.2.val.val)
    rw [only, List.toFinset_cons, Finset.insert_subset_iff]
    exact ⟨v.1.property, v.2.property⟩⟩
  invFun := by
    rintro ⟨⟨w, hw⟩, hJ⟩
    change only J w at hJ
    cases w with
    | nil => simp at hw
    | cons a w =>
      rw [only, List.toFinset_cons, Finset.insert_subset_iff] at hJ
      exact (⟨a, hJ.1⟩, ⟨⟨w, Nat.succ.inj hw⟩, hJ.2⟩)
  left_inv := by
    rintro ⟨⟨a, ha⟩, ⟨⟨w, hw⟩, hJ⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨w, hw⟩, hJ⟩
    cases w with
    | nil => simp at hw
    | cons => rfl

omit [DecidableEq A] in
private theorem normal_append (N : A → A → Prop) {w : List A} (hw : w ≠ []) (a : A) :
    normal N (w ++ [a]) ↔ normal N w ∧ ¬ N (w.getLast hw) a := by
  simp [normal, List.isChain_append, List.getLast?_eq_some_getLast hw]

omit [DecidableEq A] in
private theorem closed_cons (N : A → A → Prop) (a : A) (w : List A) (hw : w ≠ []) :
    closed N (a :: w) ↔ normal N (a :: w) ∧ ¬ N ((a :: w).getLast (by simp)) a := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    rw [List.rotate_zero] at h₀
    rw [List.rotate_cons_succ, List.rotate_zero] at h₁
    rw [List.getLast_cons hw]
    exact ⟨h₀, ((normal_append N hw a).mp h₁).2⟩
  · rintro ⟨hn, he⟩ m
    induction m generalizing a w with
    | zero => rwa [List.rotate_zero]
    | succ m ih =>
      cases w with
      | nil => exact (hw rfl).elim
      | cons b t =>
        rw [List.rotate_cons_succ, List.cons_append]
        have hh := List.isChain_cons_cons.mp hn
        rw [List.getLast_cons_cons] at he
        have hb : normal N ((b :: t) ++ [a]) :=
          (normal_append N (by simp) a).mpr ⟨hh.2, he⟩
        refine ih b (t ++ [a]) (by simp) hb ?_
        rw [List.getLast_cons (by simp : t ++ [a] ≠ []), List.getLast_append_singleton]
        exact hh.1

variable [Fintype A]

private theorem card_as_sum (J : Finset A) (n : ℕ) (P : List A → Prop) :
    (Nat.card {w : List A // w.length = n ∧ only J w ∧ P w} : ℝ) =
      ∑ w : Tails J n, if P w.val.val then 1 else 0 := by
  let e : {w : Tails J n // P w.val.val} ≃
      {w : List A // w.length = n ∧ only J w ∧ P w} :=
    { toFun := fun w => ⟨w.val.val.val, w.val.val.property, w.val.property, w.property⟩
      invFun := fun w => ⟨⟨⟨w.val, w.property.1⟩, w.property.2.1⟩, w.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

private theorem card_succ (J : Finset A) (n : ℕ) (P : List A → Prop) :
    (Nat.card {w : List A // w.length = n + 1 ∧ only J w ∧ P w} : ℝ) =
      ∑ i : J, ∑ w : Tails J n, if P (i.val :: w.val.val) then 1 else 0 := by
  rw [card_as_sum, ← (consEquiv J n).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem weighted (N : A → A → Prop) (J : Finset A) (n : ℕ) (q : A → ℝ) (i : J) :
    (∑ w : Tails J n, if normal N (i.val :: w.val.val)
      then q ((i.val :: w.val.val).getLast (by simp)) else 0) =
        ∑ j : J, (matN N J ^ n) i j * q j.val := by
  induction n generalizing i with
  | zero =>
    let _ := emptyUnique J
    rw [Fintype.sum_unique, pow_zero]
    change (if normal N [i.val] then q i.val else 0) = _
    simp [normal, Matrix.one_apply]
  | succ n ih =>
    rw [← (consEquiv J n).sum_comp, Fintype.sum_prod_type, pow_succ']
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, ← ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (if normal N (i.val :: k.val :: w.val.val)
        then q ((i.val :: k.val :: w.val.val).getLast (by simp)) else 0) = _
    by_cases h : N i.val k.val <;>
      simp [normal, List.isChain_cons_cons, matN, h]
    split_ifs with hx
    · exact (ite_eq_left hx).symm
    · exact (ite_eq_right hx).symm

end Paths

open Paths
variable [Fintype A]

theorem numN_zero (N : A → A → Prop) (J : Finset A) : numN N J 0 = 1 := by
  have h := card_as_sum J 0 (normal N)
  let _ := emptyUnique J
  rw [Fintype.sum_unique] at h
  change (numN N J 0 : ℝ) = (if normal N [] then 1 else 0) at h
  simp [normal] at h
  exact h

theorem numN_eq (N : A → A → Prop) (J : Finset A) (n : ℕ) :
    (numN N J (n + 1) : ℝ) = ∑ i, ∑ j, (matN N J ^ n) i j := by
  rw [numN, card_succ]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_one] using weighted N J n (fun _ => 1) i

theorem numC_eq (N : A → A → Prop) (J : Finset A) {n : ℕ} (hn : 2 ≤ n) :
    (numC N J n : ℝ) = Matrix.trace (matN N J ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [numC, card_succ, Matrix.trace, pow_succ]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (weighted N J n (fun a => if N a i.val then 0 else 1) i)
    apply Finset.sum_congr rfl
    intro w _
    have hw : w.val.val ≠ [] := by
      intro h
      have hl := w.val.property
      rw [h, List.length_nil] at hl
      omega
    rw [closed_cons N i.val _ hw]
    by_cases h : normal N (i.val :: w.val.val) <;> simp [h]

end ACG

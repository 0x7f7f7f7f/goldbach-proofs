import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.ByContra



theorem Conjectures.AiFoundations.ConflictFreeZeroSumBox :
  (by
  classical
  exact ∀ (V E J : Type) [Fintype V] (s t : E → V) (D : E → Finset J)
    (l u : V → ℝ) (X Y : Bool → E → J → ℝ) (H : Bool → E → ℝ)
    (C : Bool → (E → ℕ) → (E → ℕ) → Prop),
    let q := fun b : Bool => if b then (fun i => -u i) else l
    let A := fun b e => ((D e).filter fun j => X b e j < q b (s e)).card
    let B := fun b e => ((D e).filter fun j => Y b e j < q b (t e)).card
    (∀ i, l i ≤ u i) →
    (∀ b e, ∀ j ∈ D e, X b e j + Y b e j = H b e) →
    (∀ b e, (∑ i, q b i) - q b (s e) - q b (t e) ≤ -H b e) →
    (∀ b a c a' c', C b a c → a' ≤ a → c' ≤ c → C b a' c') →
    (∀ b, C b (A b) (B b)) →
    (∀ b a c, C b a c → ¬ (∀ e, a e + c e = (D e).card)) →
    ∃ z : V → ℝ, (∑ i, z i) = 0 ∧ ∀ i, l i ≤ z i ∧ z i ≤ u i) := by
  classical
  intro V E J _ s t D l u X Y H C q A B lu pair outside down good nocover
  have bound (b : Bool) : ∑ i, q b i ≤ 0 := by
    by_contra! bad
    let f := fun e j => X b e j < q b (s e)
    let rest := fun e => ((D e).filter fun j => ¬ f e j).card
    have small : rest ≤ B b := by
      intro e
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨hj,?_⟩
      have hx' : q b (s e) ≤ X b e j := le_of_not_gt hx
      linarith [pair b e j hj, outside b e]
    apply nocover b (A b) rest (down b _ _ _ _ (good b) le_rfl small)
    intro e
    exact Finset.card_filter_add_card_filter_not (s:=D e) (p:=f e)
  have lo : ∑ i, l i ≤ 0 := by simpa [q] using bound false
  have hi : 0 ≤ ∑ i, u i := by simpa [q,Finset.sum_neg_distrib] using bound true
  by_cases h : (∑ i, l i) = 0
  · exact ⟨l,h,fun i => ⟨le_rfl,lu i⟩⟩
  let d := (∑ i, u i) - ∑ i, l i
  have hd : 0 < d := sub_pos.mpr ((lt_of_le_of_ne lo h).trans_le hi)
  let a := -(∑ i, l i) / d
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr lo) hd.le
  have hb : a ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    unfold d
    linarith
  refine ⟨fun i => l i + a * (u i - l i), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change (∑ i, l i) + (-(∑ i, l i) / d) * d = 0
    rw [div_mul_cancel₀ _ hd.ne',add_neg_cancel]
  · intro i
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr (lu i)))
    · linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (lu i))]

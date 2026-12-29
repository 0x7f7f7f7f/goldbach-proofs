import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTBase

open Finset
open scoped Classical

/-!
# The ordinary two-child induction and its lower boundary

In the normal case the residual, if present, belongs to exactly one
child. Both children have the same physical width.
-/
namespace HT01.Lift

open Finset
open scoped Classical

theorem P_normal {δ A B : ℕ} (hd : PDomain δ A B) (hba : B < A) (hb : 0 < B)
    (hn : normal A B) (hz : P δ A (B-1)) (ho : P δ (A-1) B) : P δ A B := by
  let n := A+B-δ-1
  have hδ : δ ≤ A := by unfold PDomain at hd; omega
  have hz' : A+(B-1)-δ = n := by unfold n; omega
  have ho' : (A-1)+B-δ = n := by unfold n; omega
  have hx : A+B-δ = n+1 := by unfold n; omega
  have ha : ((A-1 : ℕ) : ℤ)-δ = (A : ℤ)-δ-1 := by omega
  have hbar : δ = 0 ∨ 0 < 2*((A : ℤ)-δ) - (n+1 : ℕ) + δ := Or.inr (by omega)
  unfold P at hz ho ⊢
  dsimp only at hz ho ⊢
  rw [hz'] at hz
  rw [ho',ha] at ho
  rw [hx,pool_step hbar]
  by_cases he : A &&& (B-1) = 0
  · have hne : (A-1) &&& B ≠ 0 := fun h => hn.2 ⟨he,h⟩
    rw [ite_eq_left he] at hz
    rw [ite_eq_right hne] at ho
    rw [ite_eq_left (hn.1.mpr (Or.inl he)),word,ite_eq_left (And.intro hb he)]
    exact hz.merge_left ho
  · rw [ite_eq_right he] at hz
    by_cases he' : (A-1) &&& B = 0
    · rw [ite_eq_left he'] at ho
      rw [ite_eq_left (hn.1.mpr (Or.inr he')),word,
        ite_eq_right (fun h => he h.2)]
      exact hz.merge_right ho
    · have hne : A &&& B ≠ 0 := fun h => he' ((hn.1.mp h).resolve_left he)
      rw [ite_eq_right he'] at ho
      rw [ite_eq_right hne]
      exact hz.merge_none ho

/-- At equality the restricted pool has barrier zero, and A overlaps itself. -/
theorem P_wall {A : ℕ} (ha : 4 ≤ A) : P 4 A A := by
  have hne : A &&& A ≠ 0 := by rw [Nat.and_self]; omega
  unfold P
  dsimp only
  rw [pool_empty (by decide : (4 : ℕ) ≠ 0) (by omega),ite_eq_right hne]
  exact Sol.zero _ _

/-- The first three positive cases agree with the complete pools at A = 7.
The next six are supplied as finite inputs, and the last uses the wall. -/
theorem P_eleven (hc : Paired 0) (hs : Seven) {B : ℕ} (hb : B < 11) : P 4 11 B := by
  rcases eq_or_ne B 0 with rfl | hn
  · exact P_zero (Or.inr ⟨rfl,by decide,by decide⟩)
  have hp : 1 ≤ B := by omega
  by_cases hlo : B ≤ 3
  · have hc' := hc.1 7 B (Or.inl ⟨rfl,by omega⟩)
    have h7 : 7 &&& B ≠ 0 := by interval_cases B <;> decide
    have h11 : 11 &&& B ≠ 0 := by interval_cases B <;> decide
    unfold P at hc' ⊢
    dsimp only at hc' ⊢
    rw [pool_complete (Or.inl rfl),ite_eq_right h7] at hc'
    rw [pool_complete (Or.inr (by omega)),ite_eq_right h11,
      show 11+B-4 = 7+B-0 by omega]
    exact hc'
  by_cases hu : B ≤ 9
  · exact hs.1 B (by omega) hu
  have he : B = 10 := by omega
  subst B
  exact P_normal (Or.inr ⟨rfl,by decide,by decide⟩) (by decide) (by decide)
    (by unfold normal; decide) (hs.1 9 (by decide) (by decide)) (P_wall (by decide))


end HT01.Lift

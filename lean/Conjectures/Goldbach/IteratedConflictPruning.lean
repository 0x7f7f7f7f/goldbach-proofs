import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi

section
open Finset
open scoped Classical

namespace QuotaRisk

noncomputable section

variable {ι : Type*} [DecidableEq ι]
variable {A S : Finset ι} {cap : Finset ι → ι → ℚ} {q : ℚ}

def Decreasing (cap : Finset ι → ι → ℚ) :=
  ∀ ⦃S A⦄, S ⊆ A → ∀ i ∈ S, cap A i ≤ cap S i

def Pass (cap : Finset ι → ι → ℚ) (q : ℚ) (A : Finset ι) :=
  ∀ S ⊆ A, S.Nonempty → ∃ i ∈ S, q ≤ cap S i

inductive Order (cap : Finset ι → ι → ℚ) (q : ℚ) : Finset ι → Prop
| done : Order cap q ∅
| step {A : Finset ι} (i : ι) (hi : i ∈ A) (ok : q ≤ cap A i) (tail : Order cap q (A.erase i)) :
    Order cap q A

theorem Order.pass (anti : Decreasing cap) (ok : Order cap q A) : Pass cap q A := by
  induction ok with
  | done =>
    intro S hS ne
    rw [subset_empty.mp hS] at ne
    exact (not_nonempty_empty ne).elim
  | @step A i _ enough _ ih =>
    intro S hS ne
    by_cases hi : i ∈ S
    · exact ⟨i,hi,enough.trans (anti hS i hi)⟩
    · exact ih S (fun x hx => mem_erase.mpr ⟨fun e => hi (e ▸ hx),hS hx⟩) ne

theorem Pass.order (ok : Pass cap q A) : Order cap q A := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    rcases A.eq_empty_or_nonempty with e|ne
    · rw [e]
      exact Order.done
    obtain ⟨i,hi,p⟩ := ok A Subset.rfl ne
    exact Order.step i hi p (ih _ (erase_ssubset hi)
      fun S hS => ok S (hS.trans (erase_subset _ _)))

theorem peel {i : ι} (anti : Decreasing cap) (hi : i ∈ A)
    (most : ∀ j ∈ A, cap A j ≤ cap A i) :
    Order cap q A ↔ q ≤ cap A i ∧ Order cap q (A.erase i) := by
  constructor
  · intro good
    have p := Order.pass anti good
    obtain ⟨j,hj,e⟩ := p A Subset.rfl ⟨i,hi⟩
    exact ⟨e.trans (most j hj),Pass.order (fun S sub => p S (sub.trans (erase_subset _ _)))⟩
  · exact fun h => Order.step i hi h.1 h.2

variable {α : Type*}

def kept (U : ι → Finset α) (hit : α → α → Prop) (A : Finset ι) (i : ι) :=
  (U i).filter fun x => ∀ j ∈ A, j ≠ i → ∀ y ∈ U j, ¬ hit x y

def proportion (U : ι → Finset α) (hit : α → α → Prop) (a : ι → ℕ)
    (A : Finset ι) (i : ι) : ℚ :=
  ((kept U hit A i).card : ℚ) / a i

theorem available_anti (U : ι → Finset α) (hit : α → α → Prop) (a : ι → ℕ) :
    Decreasing (proportion U hit a) := by
  intro S A sub i _
  have le : kept U hit A i ⊆ kept U hit S i := by
    intro x hx
    obtain ⟨hu,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hu,fun j hj => h j (sub hj)⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card le) (Nat.cast_nonneg _)

theorem prune {U : ι → Finset α} {hit : α → α → Prop} {a : ι → ℕ}
    (sym : ∀ x y, hit x y → hit y x)
    (good : Order (proportion U hit a) q A) :
    ∃ B : ι → Finset α, (∀ i ∈ A, B i ⊆ U i ∧ q ≤ ((B i).card : ℚ) / a i) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ hit x y := by
  induction good with
  | done => exact ⟨U,by simp⟩
  | @step A i _ score _ ih =>
    obtain ⟨V,hv,sep⟩ := ih
    let W := fun j => if j = i then kept U hit A i else V j
    have inside (j : ι) (hj : j ∈ A) : W j ⊆ U j ∧ q ≤ ((W j).card : ℚ) / a j := by
      by_cases eq : j = i
      · subst j
        simp only [W,ite_eq_left (rfl : i = i)]
        exact ⟨filter_subset _ _,score⟩
      · simp only [W,ite_eq_right eq]
        exact hv _ (mem_erase.mpr ⟨eq,hj⟩)
    refine ⟨W,inside,?_⟩
    intro u hu v hv' ne x hx y hy
    by_cases eq : u = i
    · subst u
      simp only [W,ite_eq_left (rfl : i = i)] at hx
      exact (mem_filter.mp hx).2 v hv' (Ne.symm ne) y ((inside v hv').1 hy)
    by_cases ev : v = i
    · subst v
      simp only [W,ite_eq_left (rfl : i = i)] at hy
      exact fun h => (mem_filter.mp hy).2 u hu ne x ((inside u hu).1 hx) (sym x y h)
    simp only [W,ite_eq_right eq,ite_eq_right ev] at hx hy
    exact sep u (mem_erase.mpr ⟨eq,hu⟩) v (mem_erase.mpr ⟨ev,hv'⟩) ne x hx y hy

end

end QuotaRisk
end

theorem Conjectures.Goldbach.IteratedConflictPruning :
  (by
  classical
  exact ∀ (ι α : Type) [DecidableEq ι] (A : Finset ι) (U : ι → Finset α)
    (R : α → α → Prop) (a : ι → ℕ) (q : ℚ),
    let B := fun (S : Finset ι) i =>
      (U i).filter fun x => ∀ j ∈ S, j ≠ i → ∀ y ∈ U j, ¬ R x y
    (∀ x y, R x y → R y x) →
    (∀ S ⊆ A, S.Nonempty → ∃ i ∈ S, q ≤ ((B S i).card:ℚ) / a i) →
    ∃ T : ι → Finset α, (∀ i ∈ A, T i ⊆ U i ∧ q ≤ ((T i).card:ℚ) / a i) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, ¬R x y) := by
  classical
  intro ι α _ A U R a q B sym tests
  exact QuotaRisk.prune (U:=U) (hit:=R) (a:=a) (q:=q) (A:=A) sym
    (QuotaRisk.Pass.order tests)

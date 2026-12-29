import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.ParityProfileSelection : (by
  classical
  exact ∀ (ι : Type) (k : ℕ) (s : Finset ι) (u : ι → Fin 8) (v : ι → ℕ → ℤ),
    (∀ a b, u a = u b → ∀ i, v a i % 2 = v b i % 2) →
    2*k+8 ≤ s.card →
    ∃ t : Finset ι, t ⊆ s ∧ t.card = 2*k ∧ ∀ i, (∑ x ∈ t, v x i) % 2 = 0) := by
  intro ι k s u v h
  classical
  induction k generalizing s with
  | zero => intro _; exact ⟨∅, by simp, by simp, fun i => by simp⟩
  | succ k ih =>
    intro hs
    have hc : (Finset.univ : Finset (Fin 8)).card < s.card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := u) (fun x _ => Finset.mem_univ _)
    have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
    have h1 : 2*k+8 ≤ ((s.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
    obtain ⟨t, ht, htc, hte⟩ := ih _ h1
    have hbt : b ∉ t := fun x => by simpa using ht x
    have hat : a ∉ insert b t := by
      intro x
      rcases Finset.mem_insert.1 x with x | x
      · exact hab x
      · have := ht x; simp at this
    refine ⟨insert a (insert b t), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact ha
      · exact hb
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (ht hx))
    · first
        | rw [Finset.card_insert_of_notMem hat, Finset.card_insert_of_notMem hbt, htc]; ring
        | rw [Finset.card_insert_of_not_mem hat, Finset.card_insert_of_not_mem hbt, htc]; ring
    · intro i
      rw [Finset.sum_insert hat, Finset.sum_insert hbt]
      have h2 := h a b he i
      have h3 := hte i
      omega

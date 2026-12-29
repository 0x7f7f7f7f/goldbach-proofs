import Mathlib

theorem Conjectures.Goldbach.InteriorDivisorCancellation : (by
  classical
  exact ∀ (ι : Type) (s : Finset ι) (p : ι → Prop), (∃ i ∈ s, ¬ p i) →
    let r := fun u : Finset ι => (u.filter p).card
    (∀ z : ℝ, (∑ u ∈ s.powerset, (-1:ℝ)^u.card * z^(r u)) = 0) ∧
    (r s ≤ 2 → (∑ u ∈ s.powerset, (-1:ℝ)^u.card *
      (1+938/2187*r u+((r u).choose 2:ℝ))) = 0)) := by
  classical
  intro ι s p h
  obtain ⟨i, hi, hn⟩ := h
  let r := fun u : Finset ι => (u.filter p).card
  have cancel (f : ℕ → ℝ) :
      (∑ u ∈ s.powerset, (-1:ℝ)^u.card * f (r u)) = 0 := by
    conv_lhs => arg 1; rw [← Finset.insert_erase hi]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase i s), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t ht
    have ni : i ∉ t := fun h => Finset.notMem_erase _ _ ((Finset.mem_powerset.mp ht) h)
    have e : r (insert i t) = r t := by simp [r, Finset.filter_insert, hn]
    rw [e, Finset.card_insert_of_notMem ni, pow_succ]
    ring
  exact ⟨fun z => cancel (fun k => z^k),
    fun _ => cancel (fun k => 1 + 938/2187*k + (k.choose 2:ℝ))⟩

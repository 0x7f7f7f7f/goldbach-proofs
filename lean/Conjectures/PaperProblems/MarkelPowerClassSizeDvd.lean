import Mathlib

theorem Conjectures.PaperProblems.MarkelPowerClassSizeDvd : (∀ (G : Type) [Group G] [Fintype G] (z : G) (k : ℕ), Nat.card (ConjClasses.mk (z ^ k)).carrier ∣ Nat.card (ConjClasses.mk z).carrier) := by
  intro G _ _ z k
  change (conjugatesOf (z^k)).ncard ∣ (conjugatesOf z).ncard
  rw [← Subgroup.index_centralizer_eq_ncard,← Subgroup.index_centralizer_eq_ncard]
  apply Subgroup.index_dvd_of_le
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at *
  intro y h
  rw [Set.mem_singleton_iff] at h
  subst y
  exact (show Commute z x from hx z rfl).pow_left k

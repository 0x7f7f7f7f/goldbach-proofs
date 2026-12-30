import Mathlib

theorem Conjectures.LanglandsBridges.V217Part9FiniteThickeningTests : (by
  classical
  exact
    ∀ (A M I : Type) [Ring A] [AddCommGroup M] [Module A M] [IsArtinian A M]
      (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
      (f : ∀ i, M →ₗ[A] N i),
      (∀ m : M, m ≠ 0 → ∃ i, f i m ≠ 0) →
      ∃ S : Finset I, Function.Injective (fun m : M => fun i : S => f i.val m) ∧
        ∀ i ∈ S, ∃ m : M, f i m ≠ 0 ∧ ∀ j ∈ S, j ≠ i → f j m = 0) := by
  classical
  intro A M I _ _ _ _ N _ _ f hf
  let K : Finset I → Submodule A M := fun S => ⨅ i ∈ S, LinearMap.ker (f i)
  have hK : ∀ S m, m ∈ K S ↔ ∀ i ∈ S, f i m = 0 := by
    intro S m
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have ex : ∃ S : Finset I, ∀ m, (∀ i ∈ S, f i m = 0) → m = 0 := by
    obtain ⟨_, ⟨S, rfl⟩, hmin⟩ := (wellFounded_lt : WellFounded ((· < ·) : Submodule A M → _ → Prop)).has_min
      (Set.range K) ⟨_, ∅, rfl⟩
    refine ⟨S, fun m hm => ?_⟩
    by_contra h0
    obtain ⟨i, hi⟩ := hf m h0
    refine hmin (K (insert i S)) ⟨_, rfl⟩ (lt_of_le_of_ne ?_ ?_)
    · intro x hx
      exact (hK S x).mpr fun j hj => (hK _ x).mp hx j (Finset.mem_insert_of_mem hj)
    · intro h
      have h1 : m ∈ K (insert i S) := by rw [h]; exact (hK S m).mpr hm
      exact hi ((hK _ m).mp h1 i (Finset.mem_insert_self i S))
  obtain ⟨S, hS, hmin⟩ := (InvImage.wf Finset.card Nat.lt_wfRel.wf).has_min
    {S : Finset I | ∀ m, (∀ i ∈ S, f i m = 0) → m = 0} ex
  refine ⟨S, ?_, ?_⟩
  · intro x y hxy
    refine sub_eq_zero.mp (hS _ fun i hi => ?_)
    rw [map_sub, sub_eq_zero]
    exact congrFun hxy ⟨i, hi⟩
  · intro i hi
    have h1 := hmin (S.erase i)
    have h2 : ¬ ∀ m, (∀ j ∈ S.erase i, f j m = 0) → m = 0 := fun h =>
      h1 h (Finset.card_erase_lt_of_mem hi)
    push Not at h2
    obtain ⟨m, hm, hm0⟩ := h2
    refine ⟨m, fun h => hm0 (hS m fun j hj => ?_), fun j hj hji =>
      hm j (Finset.mem_erase.mpr ⟨hji, hj⟩)⟩
    by_cases hji : j = i
    · rw [hji]; exact h
    · exact hm j (Finset.mem_erase.mpr ⟨hji, hj⟩)

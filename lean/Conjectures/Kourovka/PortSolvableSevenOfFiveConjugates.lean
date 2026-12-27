import Mathlib

theorem Conjectures.Kourovka.PortSolvableSevenOfFiveConjugates : (by
  classical
  exact
    (∀ (G : Type) [Group G], Finite G →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ S : Subgroup G, Group.IsSolvable S →
        ∃ g : Fin 5 → G,
          (⨅ i, S.map (MulAut.conj (g i)).toMonoidHom) = ⊥) →
    (∀ (G : Type) [Group G], Finite G →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ S : Subgroup G, Group.IsSolvable S →
        ∃ g : Fin 7 → G,
          (⨅ i, S.map (MulAut.conj (g i)).toMonoidHom) = ⊥)) := by
  intro h G _ f a S b
  obtain ⟨g,e⟩ := h G f a S b
  refine ⟨fun i => g ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩,bot_unique ?_⟩
  rw [← e]
  apply le_iInf
  intro i
  exact iInf_le_of_le (⟨i.val,by omega⟩ : Fin 7) (by simp [Nat.mod_eq_of_lt i.isLt])

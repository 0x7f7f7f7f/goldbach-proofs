import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

section

end

section
namespace Handle78

theorem obstruct {G I : Type} [Group G] {s b : G} {a c : I → G}
    (hb : b = 1) (ht : Subgroup.closure ({s,b} ∪ Set.range a ∪ Set.range c) = ⊤)
    (hs : Subgroup.closure ({s} : Set G) ≠ ⊤) : ∃ i, a i ≠ 1 ∨ c i ≠ 1 := by
  by_contra h
  apply hs
  apply top_unique
  rw [← ht]
  apply (Subgroup.closure_le _).mpr
  rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Subgroup.subset_closure (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff.mp hx, hb]
      exact Subgroup.one_mem _
  · have ha : a i = 1 := by
      by_contra hn
      exact h ⟨i, Or.inl hn⟩
    rw [ha]
    exact Subgroup.one_mem _
  · have hc : c i = 1 := by
      by_contra hn
      exact h ⟨i, Or.inr hn⟩
    rw [hc]
    exact Subgroup.one_mem _

end Handle78
end

theorem Conjectures.LanglandsBridges.DanusTrialityHandleObstruction : (by
  classical
  exact
    ∀ (G I : Type) [Group G] [Fintype I] (H : Subgroup G) (s b : G) (a c : I → G),
      (∀ x ∈ H, ∀ y ∈ H, Commute x y) →
      (∀ x ∈ H, Commute s x → x = 1) →
      b ∈ H → (∀ i, a i ∈ H ∧ c i ∈ H) →
      (s*b*s⁻¹*b⁻¹) * ((Finset.univ.toList.map
        (fun i : I => a i*c i*(a i)⁻¹*(c i)⁻¹)).prod) = 1 →
      Subgroup.closure ({s,b} ∪ Set.range a ∪ Set.range c) = ⊤ →
      Subgroup.closure ({s} : Set G) ≠ ⊤ →
      b = 1 ∧ ∃ i, a i ≠ 1 ∨ c i ≠ 1) := by
  classical
  intro G I _ _ H s b a c hab hfix hb hmem hrel htop hs
  have tail (l : List I) :
      (l.map (fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹)).prod = 1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, mul_one, mul_inv_eq_one,
        (hab _ (hmem i).1 _ (hmem i).2).eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [tail, mul_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hrel
  have hb1 := hfix b hb hrel
  exact ⟨hb1, Handle78.obstruct hb1 htop hs⟩

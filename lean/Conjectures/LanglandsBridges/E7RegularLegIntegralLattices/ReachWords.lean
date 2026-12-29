import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Translation

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [Field K]

theorem action_mem {w : List (L × K)} (hw : valid w) : action w ∈ words K Rt := by
  unfold action
  apply Submonoid.list_prod_mem
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  exact Submonoid.subset_closure ⟨p.1, hw p (List.mem_reverse.mp hp), p.2, rfl⟩

theorem action_exists {g : Op K} (hg : g ∈ words K Rt) :
    ∃ w, valid w ∧ action w = g := by
  unfold words at hg
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, z, rfl⟩ := hg
    exact ⟨[(a,z)], by simpa [valid] using ha, by simp [action]⟩
  | one => exact ⟨[], by simp [valid], by simp [action]⟩
  | mul g h _ _ hg hh =>
    obtain ⟨v, hv, rfl⟩ := hg
    obtain ⟨w, hw, rfl⟩ := hh
    refine ⟨w ++ v, ?_, ?_⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (hw p) (hv p)
    · simp only [action, List.reverse_append, List.map_append, List.prod_append]

end ERL

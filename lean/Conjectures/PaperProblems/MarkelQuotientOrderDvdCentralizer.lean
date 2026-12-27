import Mathlib

theorem Conjectures.PaperProblems.MarkelQuotientOrderDvdCentralizer : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (g : G), orderOf (QuotientGroup.mk' N g) ∣ Nat.card (Subgroup.centralizer ({g} : Set G))) := by
  intro G _ _ N _ g
  let C := Subgroup.centralizer ({g} : Set G)
  let z : C := ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  exact (orderOf_map_dvd ((QuotientGroup.mk' N).comp C.subtype) z).trans
    (orderOf_dvd_natCard z)

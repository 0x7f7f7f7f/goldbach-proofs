import Mathlib

open scoped commutatorElement

theorem Conjectures.Kourovka.UniformLogClassBoundAbelianizationCardLe : (∀ (G : Type) [Group G] [Fintype G], Nat.card (G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) ≤ Nat.card (ConjClasses G)) := by
  intro G _ _
  classical
  set N := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ with hN
  have hcomm : ∀ x y : G ⧸ N, x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_mul, ← map_mul]
    have hmem : (a * b)⁻¹ * (b * a) ∈ N := by
      have heq : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
        rw [commutatorElement_def]
        group
      rw [heq, hN]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h1 : QuotientGroup.mk' N ((a * b)⁻¹ * (b * a)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    rw [map_mul, map_inv] at h1
    exact eq_of_inv_mul_eq_one h1
  have habel : Nat.card (ConjClasses (G ⧸ N)) = Nat.card (G ⧸ N) := by
    have hinj : Function.Injective (ConjClasses.mk : G ⧸ N → ConjClasses (G ⧸ N)) := by
      intro x y hxy
      have hconj : IsConj x y := ConjClasses.mk_eq_mk_iff_isConj.mp hxy
      obtain ⟨c, hc⟩ := hconj
      have heq : (c : G ⧸ N) * x = (c : G ⧸ N) * y := by
        rw [hc.eq, hcomm y (c : G ⧸ N)]
      exact mul_left_cancel heq
    have hbij : Function.Bijective (ConjClasses.mk : G ⧸ N → ConjClasses (G ⧸ N)) :=
      ⟨hinj, ConjClasses.mk_surjective⟩
    exact Nat.card_congr (Equiv.ofBijective _ hbij).symm
  have hquot : Nat.card (ConjClasses (G ⧸ N)) ≤ Nat.card (ConjClasses G) := by
    have hex : ∀ c : ConjClasses G, ∃ x : G, ConjClasses.mk x = c :=
      fun c => ConjClasses.exists_rep c
    choose rep hrep using hex
    have hsurj : Function.Surjective
        (fun c : ConjClasses G => ConjClasses.mk (QuotientGroup.mk' N (rep c))) := by
      intro d
      obtain ⟨y, rfl⟩ := ConjClasses.exists_rep d
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N y
      refine ⟨ConjClasses.mk x, ?_⟩
      rw [← hx]
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      have hconj : IsConj (rep (ConjClasses.mk x)) x :=
        ConjClasses.mk_eq_mk_iff_isConj.mp (hrep _)
      obtain ⟨c, hc⟩ := hconj
      refine ⟨Units.map (QuotientGroup.mk' N) c, ?_⟩
      show (Units.map (QuotientGroup.mk' N) c : G ⧸ N) * QuotientGroup.mk' N (rep (ConjClasses.mk x))
          = QuotientGroup.mk' N x * (Units.map (QuotientGroup.mk' N) c : G ⧸ N)
      rw [Units.coe_map, ← map_mul, ← map_mul, hc.eq]
    have hle := Fintype.card_le_of_surjective _ hsurj
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [← habel]
  exact hquot

import Mathlib

theorem Conjectures.Bsd.LocalFactorFiniteReductionPreimageApi : (∀ (ι : Type) (G : ι → Type) [∀ v, AddCommGroup (G v)] (H : ι → Type) [∀ v, AddCommGroup (H v)] [∀ v, Finite (H v)] (φ : ∀ v, G v →+ H v) (T : ∀ v, Set (H v)), ∀ v, Finite ↥(Set.range fun P : G v => Set.image (P + ·) ((φ v) ⁻¹' (T v))) ∧ Nat.card (Set.range fun P : G v => Set.image (P + ·) ((φ v) ⁻¹' (T v))) ≤ Nat.card (H v)) := by
  intro ι G _ H _ _ φ T v
  have key : ∀ P : G v, Set.image (P + ·) ((φ v) ⁻¹' (T v)) =
      (φ v) ⁻¹' (Set.image ((φ v) P + ·) (T v)) := by
    intro P
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(φ v) s, hs, by rw [map_add]⟩
    · rintro ⟨t, ht, htx⟩
      refine ⟨x - P, ?_, by abel⟩
      show (φ v) (x - P) ∈ T v
      rw [map_sub]
      have h : t = (φ v) x - (φ v) P := by
        rw [← htx]
        exact (add_sub_cancel_left ((φ v) P) t).symm
      rw [← h]
      exact ht
  have hsub : (Set.range fun P : G v => Set.image (P + ·) ((φ v) ⁻¹' (T v))) ⊆
      Set.range fun h : H v => (φ v) ⁻¹' (Set.image (h + ·) (T v)) := by
    rintro _ ⟨P, rfl⟩
    exact ⟨(φ v) P, (key P).symm⟩
  have hfinH : (Set.range fun h : H v =>
      (φ v) ⁻¹' (Set.image (h + ·) (T v))).Finite :=
    Set.toFinite _
  have hfin : (Set.range fun P : G v =>
      Set.image (P + ·) ((φ v) ⁻¹' (T v))).Finite :=
    hfinH.subset hsub
  refine ⟨hfin.to_subtype, ?_⟩
  haveI := hfin.fintype
  haveI := hfinH.fintype
  haveI := Fintype.ofFinite (H v)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card ↥(Set.range fun P : G v =>
          Set.image (P + ·) ((φ v) ⁻¹' (T v)))
      ≤ Fintype.card ↥(Set.range fun h : H v =>
          (φ v) ⁻¹' (Set.image (h + ·) (T v))) := by
        apply Fintype.card_le_of_injective
          (fun x => ⟨x.1, hsub x.2⟩)
        intro a b hab
        exact Subtype.ext (Subtype.mk.injEq .. |>.mp hab)
    _ ≤ Fintype.card (H v) := by
        apply Fintype.card_le_of_surjective
          (fun h : H v => ⟨(φ v) ⁻¹' (Set.image (h + ·) (T v)), ⟨h, rfl⟩⟩)
        rintro ⟨y, hy⟩
        obtain ⟨h, rfl⟩ := hy
        exact ⟨h, rfl⟩

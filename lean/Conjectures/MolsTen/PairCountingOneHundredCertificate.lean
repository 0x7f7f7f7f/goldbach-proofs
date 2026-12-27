import Mathlib

theorem Conjectures.MolsTen.PairCountingOneHundredCertificate : ∀ (A B : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Bijective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) ∧ (∀ s t : Fin 10, ∃! p : Fin 10 × Fin 10, A p.1 p.2 = s ∧ B p.1 p.2 = t) ∧ Fintype.card (Fin 10 × Fin 10) = 100 ∧ (∀ s : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = s).card = 10) ∧ (∀ s : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = s).card = 10) := by
  intro A B hArow _hAcol hBrow _hBcol hinj
  have hbij : Function.Bijective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  have hfiber : ∀ (F : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (F i)) →
      ∀ s : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => F p.1 p.2 = s).card = 10 := by
    intro F hF s
    have hcard : Fintype.card {p : Fin 10 × Fin 10 // F p.1 p.2 = s} = 10 := by
      have e : {p : Fin 10 × Fin 10 // F p.1 p.2 = s} ≃ Fin 10 := by
        refine ⟨fun p => p.1.1,
          fun i => ⟨(i, Classical.choose ((hF i).surjective s)),
            Classical.choose_spec ((hF i).surjective s)⟩, ?_, fun _ => rfl⟩
        rintro ⟨⟨i, j⟩, hj⟩
        apply Subtype.ext
        show (i, Classical.choose ((hF i).surjective s)) = (i, j)
        congr 1
        apply (hF i).injective
        rw [Classical.choose_spec ((hF i).surjective s)]
        exact hj.symm
      exact (Fintype.card_congr e).trans (Fintype.card_fin 10)
    exact (Fintype.card_subtype _).symm.trans hcard
  refine ⟨hbij, ?_, by simp, hfiber A hArow, hfiber B hBrow⟩
  intro s t
  obtain ⟨p, hp⟩ := hbij.surjective (s, t)
  refine ⟨p, ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, ?_⟩
  intro q hq
  apply hbij.injective
  show (A q.1 q.2, B q.1 q.2) = (A p.1 p.2, B p.1 p.2)
  rw [hq.1, hq.2]
  exact Prod.ext (congrArg Prod.fst hp).symm (congrArg Prod.snd hp).symm

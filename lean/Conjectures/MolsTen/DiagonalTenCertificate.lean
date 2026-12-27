import Mathlib

theorem Conjectures.MolsTen.DiagonalTenCertificate : (∀ (A B : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → (∀ s : Fin 10, ∃! p : Fin 10 × Fin 10, A p.1 p.2 = s ∧ B p.1 p.2 = s) ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = B p.1 p.2).card = 10 ∧ Fintype.card (Fin 10 × Fin 10) = 100) := by
  intro A B _ _ _ _ hi
  have h := Finite.injective_iff_bijective.mp hi
  refine ⟨?_,?_,by decide⟩
  · intro s
    obtain ⟨x,hx⟩ := h.2 (s,s)
    exact ⟨x, Prod.mk.inj hx, fun y hy => hi ((Prod.ext hy.1 hy.2).trans hx.symm)⟩
  · have ten : (Finset.univ : Finset (Fin 10)).card = 10 := by decide
    refine Eq.trans ?_ ten
    refine Finset.card_bij (fun x _ => A x.1 x.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy e
      exact hi (Prod.ext e ((Finset.mem_filter.mp hx).2.symm.trans (e.trans (Finset.mem_filter.mp hy).2)))
    · intro s _
      obtain ⟨x,hx⟩ := h.2 (s,s)
      obtain ⟨ha,hb⟩ := Prod.mk.inj hx
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.trans hb.symm⟩,ha⟩

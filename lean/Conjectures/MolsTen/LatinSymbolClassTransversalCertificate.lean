import Mathlib

theorem Conjectures.MolsTen.LatinSymbolClassTransversalCertificate : (∀ (n : ℕ) (A B : Fin n → Fin n → Fin n), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → ∀ a, (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = a).card = n ∧ (∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = a), ∀ q ∈ Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = a), B p.1 p.2 = B q.1 q.2 → p = q) ∧ (∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = a), ∀ q ∈ Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = a), p.1 = q.1 → p = q) ∧ (∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = a), ∀ q ∈ Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = a), p.2 = q.2 → p = q) ∧ (∀ b, ∃! p : Fin n × Fin n, A p.1 p.2 = a ∧ B p.1 p.2 = b)) := by
  classical
  intro n A B hr hc _ _ hi a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have r : ∀ p q : Fin n × Fin n, A p.1 p.2 = a → A q.1 q.2 = a → p.1 = q.1 → p=q := by
    rintro ⟨x,y⟩ ⟨u,v⟩ hy hv (e : x=u)
    subst u
    exact Prod.ext rfl ((hr x).1 (hy.trans hv.symm))
  refine ⟨?_,?_,fun p hp q hq => r p q hp hq,?_,?_⟩
  · refine Eq.trans (b := (Finset.univ : Finset (Fin n)).card) ?_ (by simp)
    apply Finset.card_bij (fun p _ => p.1)
    · intros; exact Finset.mem_univ _
    · intro p hp q hq
      exact r p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    · intro i _
      obtain ⟨j,hj⟩ := (hr i).2 a
      exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  · exact fun p hp q hq e => hi (Prod.ext (hp.trans hq.symm) e)
  · rintro ⟨x,y⟩ hy ⟨u,v⟩ hv (e : y=v)
    subst v
    exact Prod.ext ((hc y).1 (hy.trans hv.symm)) rfl
  · intro b
    obtain ⟨p,hp⟩ := (Finite.injective_iff_surjective.mp hi) (a,b)
    exact ⟨p,⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩,
      fun q hq => hi ((Prod.ext hq.1 hq.2).trans hp.symm)⟩

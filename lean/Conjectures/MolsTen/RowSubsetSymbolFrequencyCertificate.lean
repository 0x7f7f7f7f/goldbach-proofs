import Mathlib

theorem Conjectures.MolsTen.RowSubsetSymbolFrequencyCertificate : (∀ (n : ℕ) (A B : Fin n → Fin n → Fin n), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → ∀ (R : Finset (Fin n)) (a b : Fin n), (∑ i ∈ R, (Finset.univ.filter fun j => A i j = a).card) = R.card ∧ (∑ i ∈ R, (Finset.univ.filter fun j => B i j = b).card) = R.card ∧ ((R ×ˢ Finset.univ).image fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)).card = R.card * n ∧ ∀ p ∈ R ×ˢ Finset.univ, ∀ q ∈ R ×ˢ Finset.univ, (A p.1 p.2, B p.1 p.2) = (A q.1 q.2, B q.1 q.2) → p = q) := by
  intro n A B ar _ br _ h R a b
  have one (f : Fin n → Fin n) (hf : Function.Bijective f) (x : Fin n) :
      (Finset.univ.filter fun j => f j = x).card = 1 := by
    obtain ⟨u,rfl⟩ := hf.2 x
    apply Finset.card_eq_one.mpr
    exact ⟨u,by ext; simp [hf.1.eq_iff]⟩
  refine ⟨?_,?_,?_,fun _ _ _ _ e => h e⟩
  · simp_rw [one _ (ar _) a]
    simp
  · simp_rw [one _ (br _) b]
    simp
  · rw [Finset.card_image_of_injective _ h,Finset.card_product,Finset.card_univ,Fintype.card_fin]

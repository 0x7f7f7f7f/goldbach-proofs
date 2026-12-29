import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.EighteenColourSize : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 18 → ∀ L : Finset (Finset (Fin 21)), L ⊆ Y.powersetCard 4 →
      L.card = 540 → ∀ c : Finset (Fin 21) → Fin 3,
      (∀ e ∈ Y.powersetCard 2, ∀ i : Fin 3,
        3 * (L.filter (fun Q => e ⊆ Q ∧ c Q = i)).card = (L.filter (fun Q => e ⊆ Q)).card) →
      ∀ i : Fin 3, (L.filter (fun Q => c Q = i)).card = 180) := by
  classical
  intro Y _ L hL hs c hc i
  have dbl (A : Finset (Finset (Fin 21))) (ha : A ⊆ L) :
      (∑ e ∈ Y.powersetCard 2, (A.filter (fun Q => e ⊆ Q)).card) = A.card * 6 := by
    have hj (Q : Finset (Fin 21)) (hQ : Q ∈ A) :
        ((Y.powersetCard 2).filter (fun e => e ⊆ Q)).card = 6 := by
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp (hL (ha hQ))
      have eq : (Y.powersetCard 2).filter (fun e => e ⊆ Q) = Q.powersetCard 2 := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans h1,h.2⟩,h.1⟩⟩
      rw [eq, Finset.card_powersetCard, h2]
      decide
    simp only [Finset.card_filter] at hj ⊢
    rw [Finset.sum_comm, Finset.sum_congr rfl hj]
    simp
  have e := dbl (L.filter (fun Q => c Q = i)) (Finset.filter_subset _ _)
  have hr := Finset.sum_congr (s₁ := Y.powersetCard 2) rfl (fun j hj => hc j hj i)
  simp only [Finset.filter_filter, and_comm] at e hr
  rw [← Finset.mul_sum, e, dbl L (Finset.Subset.refl _), hs] at hr
  omega


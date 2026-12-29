import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.ThirdPointColour : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), ∀ x : Fin 21, x ∉ Y →
      let X := insert x Y
      ∀ P : Finset (Finset (Fin 21)),
      (∀ B ∈ P, B ⊆ X ∧ B.card = 5) →
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
      let M := (X.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B)
      (∃ b : Finset (Fin 21) → Bool, ∀ Q ∈ M, ∀ W ∈ M, (Q ∩ W).card = 3 → b Q ≠ b W) →
      let D := P.filter (fun B => x ∉ B)
      let L := (Y.powersetCard 4).filter (fun Q => ∀ B ∈ D, ¬ Q ⊆ B)
      ∃ c : Finset (Fin 21) → Fin 3, ∀ Q ∈ L, ∀ W ∈ L, (Q ∩ W).card = 3 → c Q ≠ c W) := by
  classical
  intro Y x hx X P hp hi M hb D L
  obtain ⟨b, hb⟩ := hb
  have aux (Q) (hq : Q ∈ L) (hn : Q ∉ M) : insert x Q ∈ P := by
    obtain ⟨hq',hqd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hq'
    have hxq : x ∉ Q := fun h => hx (hs h)
    have hcov : ¬ ∀ B ∈ P, ¬ Q ⊆ B := fun h => hn
      (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hs.trans (Finset.subset_insert x Y),hc⟩,h⟩)
    simp only [not_forall,not_not] at hcov
    obtain ⟨B, hB, sub⟩ := hcov
    have hxB : x ∈ B := by
      by_contra hh
      exact hqd B (Finset.mem_filter.mpr ⟨hB,hh⟩) sub
    have he : insert x Q = B := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hxB sub) (by rw [Finset.card_insert_of_notMem hxq,hc,(hp B hB).2])
    rwa [he]
  refine ⟨fun Q => if Q ∈ M then (if b Q then 1 else 2) else 0, ?_⟩
  intro Q hQ W hW h
  by_cases q : Q ∈ M
  · by_cases w : W ∈ M
    · have e := hb Q q W w h
      simp only [ite_eq_left q, ite_eq_left w]
      cases hq : b Q <;> cases hw : b W <;> simp_all only [ne_eq, not_true_eq_false] <;> decide
    · simp only [ite_eq_left q,ite_eq_right w]
      cases b Q <;> decide
  · by_cases w : W ∈ M
    · simp only [ite_eq_right q,ite_eq_left w]
      cases b W <;> decide
    have hq := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1
    have hw := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1
    have xq : x ∉ Q := fun y => hx (hq.1 y)
    have xw : x ∉ W := fun y => hx (hw.1 y)
    have hne : insert x Q ≠ insert x W := by
      intro he
      have e := congrArg (fun U : Finset (Fin 21) => U.erase x) he
      simp only [Finset.erase_insert xq,Finset.erase_insert xw] at e
      rw [← e,Finset.inter_self,hq.2] at h
      omega
    have le := hi _ (aux Q hQ q) _ (aux W hW w) hne
    have sub : insert x (Q ∩ W) ⊆ insert x Q ∩ insert x W := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_inter] at hy ⊢
      exact hy.elim (fun e => ⟨.inl e,.inl e⟩) (fun e => ⟨.inr e.1,.inr e.2⟩)
    have he := (Finset.card_le_card sub).trans le
    rw [Finset.card_insert_of_notMem (fun hy => xq (Finset.mem_inter.mp hy).1),h] at he
    omega


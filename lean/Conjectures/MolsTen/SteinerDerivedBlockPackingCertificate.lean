import Mathlib

theorem Conjectures.MolsTen.SteinerDerivedBlockPackingCertificate : (∀ (α : Type) [DecidableEq α] (P : Finset (Finset α)) (x : α), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → ((P.filter fun B => x ∈ B).biUnion fun B => (B.erase x).powersetCard 3).card = 4 * (P.filter fun B => x ∈ B).card ∧ (∀ Q ∈ (P.filter fun B => x ∈ B).biUnion fun B => (B.erase x).powersetCard 3, ∃! B, B ∈ P ∧ x ∈ B ∧ Q ⊆ B.erase x) ∧ ∑ B ∈ P.filter (fun B => x ∈ B), ((B.erase x).powersetCard 2).card = 6 * (P.filter fun B => x ∈ B).card) := by
  intro α _ P x hs hi
  have uniq {B C Q : Finset α} (hB : B ∈ P) (hC : C ∈ P) (hb : x ∈ B) (hc : x ∈ C)
      (he : Q.card = 3) (hQ : Q ⊆ B.erase x) (hR : Q ⊆ C.erase x) : B = C := by
    by_contra hn
    have hx : x ∉ Q := fun h => Finset.notMem_erase x B (hQ h)
    have hsub : insert x Q ⊆ B ∩ C := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_inter.mpr ⟨hb,hc⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp (hQ hy)).2,(Finset.mem_erase.mp (hR hy)).2⟩
    have hh := (Finset.card_le_card hsub).trans (hi B hB C hC hn)
    rw [Finset.card_insert_of_notMem hx, he] at hh
    omega
  have hm (B : Finset α) (hB : B ∈ P.filter (fun b => x ∈ b)) : (B.erase x).card = 4 := by
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hB
    rw [Finset.card_erase_of_mem k, hs _ h]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.card_biUnion]
    · calc
        _ = ∑ _B ∈ P.filter (fun b => x ∈ b), (4 : ℕ) := by
          refine Finset.sum_congr rfl fun B h => ?_
          rw [Finset.card_powersetCard,hm B h]
          decide
        _ = _ := by simp [Nat.mul_comm]
    · intro B hB C hC hne
      obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hB
      obtain ⟨hc,hy⟩ := Finset.mem_filter.mp hC
      apply Finset.disjoint_left.mpr
      intro Q hf hg
      obtain ⟨hf',hq⟩ := Finset.mem_powersetCard.mp hf
      exact hne (uniq hb hc hx hy hq hf' (Finset.mem_powersetCard.mp hg).1)
  · intro Q h
    obtain ⟨B,hB,hb⟩ := Finset.mem_biUnion.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hB
    obtain ⟨hb',hq⟩ := Finset.mem_powersetCard.mp hb
    exact ⟨B, ⟨h1,h2,hb'⟩, fun C hc => uniq hc.1 h1 hc.2.1 h2 hq hc.2.2 hb'⟩
  · calc
      _ = ∑ _B ∈ P.filter (fun b => x ∈ b), (6 : ℕ) := by
        refine Finset.sum_congr rfl fun B h => ?_
        rw [Finset.card_powersetCard,hm B h]
        decide
      _ = _ := by simp [Nat.mul_comm]

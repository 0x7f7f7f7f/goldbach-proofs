import Mathlib

theorem Conjectures.PaperProblems.MarkelConjugacySizesClassCountTriangularLe : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Nat.card (ConjClasses G) * (Nat.card (ConjClasses G) + 1) ≤ 2 * Nat.card G := by
  intro G _ _ _ hdist
  classical
  have aux : ∀ S : Finset ℕ, (∀ v ∈ S, 0 < v) →
      S.card * (S.card + 1) ≤ 2 * ∑ v ∈ S, v := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a s hlt ih =>
      intro hpos
      have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
      have hapos : 0 < a := hpos a (Finset.mem_insert_self a s)
      have ih' := ih (fun v hv => hpos v (Finset.mem_insert_of_mem hv))
      have hsub : s ⊆ Finset.Icc 1 (a - 1) := by
        intro v hv
        rw [Finset.mem_Icc]
        have hvpos := hpos v (Finset.mem_insert_of_mem hv)
        have hvlt := hlt v hv
        omega
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      have e : (s.card + 1) * (s.card + 1 + 1) =
          s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
      rw [e]
      omega
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  set f : ConjClasses G → ℕ := fun c => Nat.card c.carrier with hf
  have hinj : Function.Injective f := fun c d h => hdist c d h
  have hpos : ∀ v ∈ Finset.univ.image f, 0 < v := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨c, _, rfl⟩ := hv
    obtain ⟨g, hg⟩ := ConjClasses.mk_surjective c
    have hmem : g ∈ c.carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq]
      exact hg
    haveI : Nonempty c.carrier := ⟨⟨g, hmem⟩⟩
    exact Nat.card_pos
  have hmain := aux (Finset.univ.image f) hpos
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hmain
  have hsum : ∑ v ∈ Finset.univ.image f, v = Nat.card G := by
    rw [Finset.sum_image]
    · have h := sum_conjClasses_card_eq_card G
      rw [Nat.card_eq_fintype_card, ← h]
      apply Finset.sum_congr rfl
      intro c _
      show f c = c.carrier.toFinset.card
      rw [hf]
      exact Nat.card_eq_fintype_card.trans (Set.toFinset_card c.carrier).symm
    · intro c _ d _ h
      exact hinj h
  rw [hsum] at hmain
  exact hmain

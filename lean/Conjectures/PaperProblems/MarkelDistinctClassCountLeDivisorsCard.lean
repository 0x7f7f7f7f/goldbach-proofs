import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctClassCountLeDivisorsCard : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Nat.card (ConjClasses G) ≤ (Nat.divisors (Nat.card G)).card) := by
  intro G _ _ hdist
  classical
  have hne : Nonempty G := ⟨1⟩
  have hdvd : ∀ c : ConjClasses G, Nat.card c.carrier ∣ Nat.card G := by
    intro c
    obtain ⟨z, hz⟩ := ConjClasses.exists_rep c
    rw [← hz]
    have horbit : (ConjClasses.mk z).carrier = MulAction.orbit (ConjAct G) z := by
      ext y
      constructor
      · intro hy
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hy
        obtain ⟨g, hg⟩ := isConj_iff.mp hy.symm
        exact ⟨ConjAct.toConjAct g, by simpa [ConjAct.smul_def] using hg⟩
      · rintro ⟨g, hg⟩
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        apply IsConj.symm
        rw [isConj_iff]
        exact ⟨ConjAct.ofConjAct g, by simpa [ConjAct.smul_def] using hg⟩
    rw [horbit]
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) z
    have h' : Nat.card (MulAction.orbit (ConjAct G) z) *
        Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card (ConjAct G) := by
      simpa [Nat.card_eq_fintype_card] using h
    refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) z), ?_⟩
    calc Nat.card G = Nat.card (ConjAct G) :=
          Nat.card_congr ConjAct.toConjAct.toEquiv
      _ = Nat.card (MulAction.orbit (ConjAct G) z) *
          Nat.card (MulAction.stabilizer (ConjAct G) z) := h'.symm
  rw [Nat.card_eq_fintype_card, Fintype.card]
  apply Finset.card_le_card_of_injOn (fun c : ConjClasses G => Nat.card c.carrier)
  · intro c _
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨hdvd c, Nat.card_pos.ne'⟩
  · intro c _ d _ h
    exact hdist c d h

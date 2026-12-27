import Mathlib

-- Counting lemmas adapted from MarkelDistinctEleventhSeventhCommutingNeOneEven.
private lemma parity64 {α : Type} [Fintype α] (f : α → α) (hf : ∀ a, f (f a) = a) :
    Nat.card α % 2 = Nat.card {a // f a = a} % 2 := by
  classical
  have hsum : (∑ a ∈ Finset.univ.filter (fun a => f a ≠ a), (1 : ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun a _ => f a)
    · intro a _ha
      decide
    · intro a ha _hne heq
      exact (Finset.mem_filter.mp ha).2 heq
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, fun h => ha.2 ?_⟩
      have h2 : a = f a := by
        calc a = f (f a) := (hf a).symm
          _ = f a := h
      exact h2.symm
    · intro a _ha
      exact hf a
  have heven : Even (Finset.univ.filter (fun a => f a ≠ a)).card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp hsum)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcompl : Fintype.card {a // f a ≠ a} =
      Fintype.card α - Fintype.card {a // f a = a} :=
    Fintype.card_subtype_compl (fun a => f a = a)
  have hle := Fintype.card_subtype_le (fun a => f a = a)
  have hnf : Fintype.card {a // f a ≠ a} =
      (Finset.univ.filter (fun a => f a ≠ a)).card :=
    Fintype.card_subtype _
  obtain ⟨k, hk⟩ := heven
  omega

private lemma even_card_invol64 {α : Type} [Fintype α] (f : α → α)
    (hf : ∀ a, f (f a) = a) (hfix : ∀ a, f a ≠ a) : Even (Nat.card α) := by
  classical
  have hpar := parity64 f hf
  haveI : IsEmpty {a // f a = a} := ⟨fun a => hfix a.1 a.2⟩
  rw [Nat.card_eq_fintype_card (α := {a // f a = a}),
    Fintype.card_of_isEmpty (α := {a // f a = a})] at hpar
  exact Nat.even_iff.mpr (by simpa using hpar)

private lemma sq_eq_one_of_inv_eq64 {G : Type} [Group G] {x : G}
    (hx : x⁻¹ = x) : x ^ 2 = 1 := by
  rw [pow_two]
  nth_rewrite 1 [← hx]
  exact inv_mul_cancel x

private lemma pow_odd_of_sq64 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
    x ^ 3 = x ∧ x ^ 5 = x ∧ x ^ 7 = x := by
  have h3 : x ^ 3 = x := by
    show x ^ (2 + 1) = x
    rw [pow_succ, h2, one_mul]
  have h5 : x ^ 5 = x := by
    calc x ^ 5 = x ^ 3 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [h3, h2, mul_one]
  have h7 : x ^ 7 = x := by
    calc x ^ 7 = x ^ 5 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [h5, h2, mul_one]
  exact ⟨h3, h5, h7⟩

private lemma pow_odd_extra64 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
    x ^ 9 = x ∧ x ^ 11 = x := by
  have h9 : x ^ 9 = x := by
    calc x ^ 9 = x ^ 7 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [(pow_odd_of_sq64 h2).2.2, h2, mul_one]
  have h11 : x ^ 11 = x := by
    calc x ^ 11 = x ^ 9 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [h9, h2, mul_one]
  exact ⟨h9, h11⟩



theorem Conjectures.PaperProblems.MarkelDistinctThirteenthNinthCommutingNeOneEven : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1 ^ 13 = 1 ∧ p.2 ^ 9 = 1 ∧ p.1 * p.2 = p.2 * p.1 ∧ p.1 * p.2 ≠ 1})) := by
  intro G _ _ _ h
  classical
  refine even_card_invol64
    (fun p : {p : G × G // p.1 ^ 13 = 1 ∧ p.2 ^ 9 = 1 ∧
        p.1 * p.2 = p.2 * p.1 ∧ p.1 * p.2 ≠ 1} =>
      ⟨(p.1.1⁻¹, p.1.2⁻¹), by
        refine ⟨by rw [inv_pow, p.2.1, inv_one],
          by rw [inv_pow, p.2.2.1, inv_one], ?_, ?_⟩
        · have hcomm := congrArg Inv.inv p.2.2.2.1
          simpa [mul_inv_rev] using hcomm.symm
        · intro heq
          apply p.2.2.2.2
          have h2 := congrArg Inv.inv heq
          have h3 : p.1.2 * p.1.1 = 1 := by
            simpa [mul_inv_rev] using h2
          rw [p.2.2.2.1]
          exact h3⟩) ?_ ?_
  · intro p
    apply Subtype.ext
    simp
  · intro p heq
    have h1 : p.1.1⁻¹ = p.1.1 :=
      congrArg (fun q : G × G => q.1) (congrArg Subtype.val heq)
    have h2 : p.1.2⁻¹ = p.1.2 :=
      congrArg (fun q : G × G => q.2) (congrArg Subtype.val heq)
    have hx : p.1.1 = 1 := by
      have hs : p.1.1 ^ 2 = 1 := sq_eq_one_of_inv_eq64 h1
      have hk : p.1.1 ^ 13 = p.1.1 := by
        change p.1.1 ^ (2 * 6 + 1 : ℕ) = _
        rw [pow_succ, pow_mul, hs, one_pow, one_mul]
      rw [p.2.1] at hk
      exact hk.symm
    have hy : p.1.2 = 1 := by
      have hs : p.1.2 ^ 2 = 1 := sq_eq_one_of_inv_eq64 h2
      have hk := (pow_odd_extra64 hs).1
      rw [p.2.2.1] at hk
      exact hk.symm
    exact p.2.2.2.2 (by rw [hx, hy, mul_one])


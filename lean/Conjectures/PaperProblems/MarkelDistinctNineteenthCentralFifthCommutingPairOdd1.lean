import Mathlib

private lemma parity63 {α : Type} [Fintype α] (f : α → α) (hf : ∀ a, f (f a) = a) :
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

private lemma odd_card_invol63 {α : Type} [Fintype α] (f : α → α)
    (hf : ∀ a, f (f a) = a) (a0 : α) (ha0 : f a0 = a0)
    (hfix : ∀ a, f a = a → a = a0) : Odd (Nat.card α) := by
  classical
  have hpar := parity63 f hf
  haveI : Unique {a // f a = a} :=
    { default := ⟨a0, ha0⟩
      uniq := fun a => Subtype.ext (hfix a.1 a.2) }
  rw [Nat.card_unique (α := {a // f a = a})] at hpar
  exact Nat.odd_iff.mpr hpar

private lemma carrier_card63 {G : Type} [Group G] {z : G}
    (hz : ∀ y : G, z * y = y * z) :
    Nat.card (ConjClasses.mk z).carrier = 1 := by
  classical
  have hset : (ConjClasses.mk z).carrier = {z} := by
    ext y
    constructor
    · intro hy
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hy
      have hconj : IsConj y z := ConjClasses.mk_eq_mk_iff_isConj.mp hy
      obtain ⟨c, hc⟩ := hconj
      have heq : (c : G) * y = (c : G) * z := by
        rw [hc.eq, hz (c : G)]
      have hyz : y = z := mul_left_cancel heq
      simp [hyz]
    · intro hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      rw [ConjClasses.mem_carrier_iff_mk_eq]
  rw [hset, Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype]

private lemma center63 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {x : G} (hx : ∀ y : G, x * y = y * x) : x = 1 := by
  have h1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    carrier_card63 (fun y => by simp)
  have hx1 : Nat.card (ConjClasses.mk x).carrier = 1 := carrier_card63 hx
  have hmk : ConjClasses.mk x = ConjClasses.mk (1 : G) :=
    h _ _ (by rw [hx1, h1])
  have hconj : IsConj x (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := hconj
  have heq : (c : G) * x = (c : G) * 1 := by
    rw [hc.eq]
    simp
  exact mul_left_cancel heq

private lemma sq_eq_one_of_inv_eq63 {G : Type} [Group G] {x : G}
    (hx : x⁻¹ = x) : x ^ 2 = 1 := by
  rw [pow_two]
  nth_rewrite 1 [← hx]
  exact inv_mul_cancel x

private lemma pow_odd_of_sq63 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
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

private lemma pow_odd_extra63 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
    x ^ 9 = x ∧ x ^ 11 = x := by
  have h9 : x ^ 9 = x := by
    calc x ^ 9 = x ^ 7 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [(pow_odd_of_sq63 h2).2.2, h2, mul_one]
  have h11 : x ^ 11 = x := by
    calc x ^ 11 = x ^ 9 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [h9, h2, mul_one]
  exact ⟨h9, h11⟩

private lemma pow_thirteen_of_sq63 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 13 = x := by
  calc x ^ 13 = x ^ 11 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [(pow_odd_extra63 h2).2, h2, mul_one]

private lemma pow_fifteenth_of_sq63 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 15 = x := by
  calc x ^ 15 = x ^ 13 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [pow_thirteen_of_sq63 h2, h2, mul_one]

private lemma pow_seventeenth_of_sq63 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 17 = x := by
  calc x ^ 17 = x ^ 15 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [pow_fifteenth_of_sq63 h2, h2, mul_one]

private lemma pow_nineteenth_of_sq63 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 19 = x := by
  calc x ^ 19 = x ^ 17 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [pow_seventeenth_of_sq63 h2, h2, mul_one]

theorem Conjectures.PaperProblems.MarkelDistinctNineteenthCentralFifthCommutingPairOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G // (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧ p.2 ^ 5 = 1 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 1 ≤ Nat.card {p : G × G // (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧ p.2 ^ 5 = 1 ∧ p.1 * p.2 = p.2 * p.1}) := by
  intro G _ _ _ h
  classical
  have hodd : Odd (Nat.card {p : G × G //
      (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧ p.2 ^ 5 = 1 ∧
      p.1 * p.2 = p.2 * p.1}) := by
    refine odd_card_invol63
      (fun p : {p : G × G // (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧
          p.2 ^ 5 = 1 ∧ p.1 * p.2 = p.2 * p.1} =>
        ⟨(p.1.1⁻¹, p.1.2⁻¹), by
          refine ⟨fun y => ?_, by rw [inv_pow, p.2.2.1, inv_one], ?_⟩
          · have hcomm := congrArg Inv.inv (p.2.1 y⁻¹)
            simpa [mul_inv_rev, inv_pow] using hcomm.symm
          · have hcomm := congrArg Inv.inv p.2.2.2
            simpa [mul_inv_rev] using hcomm.symm⟩) ?_
      ⟨(1, 1), by simp⟩ ?_ ?_
    · intro p
      apply Subtype.ext
      simp
    · apply Subtype.ext
      simp
    · intro p heq
      apply Subtype.ext
      have h1 : p.1.1⁻¹ = p.1.1 :=
        congrArg (fun q : G × G => q.1) (congrArg Subtype.val heq)
      have h2 : p.1.2⁻¹ = p.1.2 :=
        congrArg (fun q : G × G => q.2) (congrArg Subtype.val heq)
      have hx : p.1.1 = 1 := by
        apply center63 h
        intro y
        have hs : p.1.1 ^ 2 = 1 := sq_eq_one_of_inv_eq63 h1
        have hk : p.1.1 ^ 19 = p.1.1 := pow_nineteenth_of_sq63 hs
        rw [← hk]
        exact p.2.1 y
      have hy : p.1.2 = 1 := by
        have hs : p.1.2 ^ 2 = 1 := sq_eq_one_of_inv_eq63 h2
        have hk := (pow_odd_of_sq63 hs).2.1
        rw [p.2.2.1] at hk
        exact hk.symm
      exact Prod.ext hx hy
  have hpos : 0 < Nat.card {p : G × G //
      (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧ p.2 ^ 5 = 1 ∧
      p.1 * p.2 = p.2 * p.1} := by
    haveI : Nonempty {p : G × G //
        (∀ y : G, p.1 ^ 19 * y = y * p.1 ^ 19) ∧ p.2 ^ 5 = 1 ∧
        p.1 * p.2 = p.2 * p.1} := ⟨⟨(1, 1), by simp⟩⟩
    exact Nat.card_pos
  exact ⟨hodd, hpos⟩

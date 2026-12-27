import Mathlib

private lemma parity61 {α : Type} [Fintype α] (f : α → α) (hf : ∀ a, f (f a) = a) :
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

private lemma even_card_invol61 {α : Type} [Fintype α] (f : α → α)
    (hf : ∀ a, f (f a) = a) (hfix : ∀ a, f a ≠ a) : Even (Nat.card α) := by
  classical
  have hpar := parity61 f hf
  haveI : IsEmpty {a // f a = a} := ⟨fun a => hfix a.1 a.2⟩
  rw [Nat.card_eq_fintype_card (α := {a // f a = a}),
    Fintype.card_of_isEmpty (α := {a // f a = a})] at hpar
  exact Nat.even_iff.mpr (by simpa using hpar)

private lemma odd_card_invol61 {α : Type} [Fintype α] (f : α → α)
    (hf : ∀ a, f (f a) = a) (a0 : α) (ha0 : f a0 = a0)
    (hfix : ∀ a, f a = a → a = a0) : Odd (Nat.card α) := by
  classical
  have hpar := parity61 f hf
  haveI : Unique {a // f a = a} :=
    { default := ⟨a0, ha0⟩
      uniq := fun a => Subtype.ext (hfix a.1 a.2) }
  rw [Nat.card_unique (α := {a // f a = a})] at hpar
  exact Nat.odd_iff.mpr hpar

private lemma carrier_card61 {G : Type} [Group G] {z : G}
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

private lemma center61 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {x : G} (hx : ∀ y : G, x * y = y * x) : x = 1 := by
  have h1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    carrier_card61 (fun y => by simp)
  have hx1 : Nat.card (ConjClasses.mk x).carrier = 1 := carrier_card61 hx
  have hmk : ConjClasses.mk x = ConjClasses.mk (1 : G) :=
    h _ _ (by rw [hx1, h1])
  have hconj : IsConj x (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := hconj
  have heq : (c : G) * x = (c : G) * 1 := by
    rw [hc.eq]
    simp
  exact mul_left_cancel heq

private lemma exists_non_self_inv61 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ a : G, a⁻¹ ≠ a := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  apply hx
  apply center61 h
  intro y
  have e1 := hcon (x * y)
  rw [mul_inv_rev, hcon y, hcon x] at e1
  exact e1.symm

private lemma sq_eq_one_of_inv_eq61 {G : Type} [Group G] {x : G}
    (hx : x⁻¹ = x) : x ^ 2 = 1 := by
  rw [pow_two]
  nth_rewrite 1 [← hx]
  exact inv_mul_cancel x

private lemma pow_odd_of_sq61 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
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

private lemma even_factor61 {G : Type} [Group G] [Fintype G] {P : G → Prop}
    (hinv : ∀ x : G, P x → P x⁻¹) (hfix : ∀ x : G, P x → x⁻¹ ≠ x) :
    Even (Nat.card {x // P x}) := by
  classical
  refine even_card_invol61 (fun x : {x // P x} => ⟨x.1⁻¹, hinv x.1 x.2⟩) ?_ ?_
  · intro x
    apply Subtype.ext
    simp
  · intro x heq
    exact hfix x.1 x.2 (congrArg Subtype.val heq)

private lemma odd_factor61 {G : Type} [Group G] [Fintype G] {P : G → Prop}
    (hinv : ∀ x : G, P x → P x⁻¹) (hone : P 1)
    (hfix : ∀ x : G, P x → x⁻¹ = x → x = 1) :
    Odd (Nat.card {x // P x}) := by
  classical
  refine odd_card_invol61 (fun x : {x // P x} => ⟨x.1⁻¹, hinv x.1 x.2⟩) ?_
    ⟨1, hone⟩ ?_ ?_
  · intro x
    apply Subtype.ext
    simp
  · apply Subtype.ext
    simp
  · intro x heq
    apply Subtype.ext
    exact hfix x.1 x.2 (congrArg Subtype.val heq)

private lemma triple_card61 {G : Type} [Group G] [Fintype G] {P Q : G → Prop} :
    Nat.card {p : G × G × G // P p.1 ∧ Q p.2.1 ∧ p.2.2 = p.1 * p.2.1} =
      Nat.card {x // P x} * Nat.card {y // Q y} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1, q.1.1 * q.2.1), q.1.2, q.2.2, rfl⟩
      left_inv := fun p => by
        obtain ⟨⟨x, y, z⟩, hx, hy, hz⟩ := p
        apply Subtype.ext
        simp only
        rw [show z = x * y from hz]
      right_inv := fun q => rfl }

private lemma non_self_inv_even61 {G : Type} [Group G] [Fintype G] :
    Even (Nat.card {x : G // x⁻¹ ≠ x}) :=
  even_factor61 (fun x hx => by simpa using hx.symm) (fun x hx => hx)

private lemma non_self_inv_two_le61 {G : Type} [Group G] [Fintype G]
    [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    2 ≤ Nat.card {x : G // x⁻¹ ≠ x} := by
  classical
  obtain ⟨a, ha⟩ := exists_non_self_inv61 h
  have hpair : ({⟨a, ha⟩,
      ⟨a⁻¹, by simpa using ha.symm⟩} : Finset {x : G // x⁻¹ ≠ x}).card = 2 := by
    apply Finset.card_pair
    intro heq
    exact ha (congrArg Subtype.val heq).symm
  calc 2 = ({⟨a, ha⟩,
        ⟨a⁻¹, by simpa using ha.symm⟩} : Finset {x : G // x⁻¹ ≠ x}).card := hpair.symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card {x : G // x⁻¹ ≠ x} := Finset.card_univ
    _ = Nat.card {x : G // x⁻¹ ≠ x} := Nat.card_eq_fintype_card.symm

private lemma pow_one_odd61 {G : Type} [Group G] [Fintype G] {k : ℕ}
    (hk : ∀ x : G, x ^ 2 = 1 → x ^ k = x) :
    Odd (Nat.card {x : G // x ^ k = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ k = 1} := by
  classical
  constructor
  · refine odd_factor61 (fun x hx => by rw [inv_pow, hx, inv_one]) (by simp) ?_
    intro x hx hinv
    have h2 : x ^ 2 = 1 := sq_eq_one_of_inv_eq61 hinv
    rw [hk x h2] at hx
    exact hx
  · haveI : Nonempty {x : G // x ^ k = 1} := ⟨⟨1, by simp⟩⟩
    exact Nat.card_pos

private lemma cube_one61 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 3 = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ 3 = 1} :=
  pow_one_odd61 (fun x h2 => (pow_odd_of_sq61 h2).1)

private lemma fifth_one61 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 5 = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ 5 = 1} :=
  pow_one_odd61 (fun x h2 => (pow_odd_of_sq61 h2).2.1)

private lemma seventh_one61 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 7 = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ 7 = 1} :=
  pow_one_odd61 (fun x h2 => (pow_odd_of_sq61 h2).2.2)

private lemma pow_odd_extra61 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
    x ^ 9 = x ∧ x ^ 11 = x := by
  have h9 : x ^ 9 = x := by
    calc x ^ 9 = x ^ 7 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [(pow_odd_of_sq61 h2).2.2, h2, mul_one]
  have h11 : x ^ 11 = x := by
    calc x ^ 11 = x ^ 9 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [h9, h2, mul_one]
  exact ⟨h9, h11⟩

private lemma ninth_one61 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 9 = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ 9 = 1} :=
  pow_one_odd61 (fun x h2 => (pow_odd_extra61 h2).1)

private lemma eleventh_one61 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 11 = 1}) ∧
      1 ≤ Nat.card {x : G // x ^ 11 = 1} :=
  pow_one_odd61 (fun x h2 => (pow_odd_extra61 h2).2)

theorem Conjectures.PaperProblems.MarkelDistinctCommutingNinthOneSeventhOnePairOddGe1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 1 ≤ Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1}) := by
  intro G _ _ _ h
  classical
  have hodd : Odd (Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 7 = 1 ∧
      p.1 * p.2 = p.2 * p.1}) := by
    refine odd_card_invol61
      (fun p : {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1} =>
        ⟨(p.1.1⁻¹, p.1.2⁻¹), by
          refine ⟨by rw [inv_pow, p.2.1, inv_one],
            by rw [inv_pow, p.2.2.1, inv_one], ?_⟩
          have hcomm := congrArg Inv.inv p.2.2.2
          simpa [mul_inv_rev] using hcomm.symm⟩) ?_ ⟨(1, 1), by simp⟩ ?_ ?_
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
        have hs : p.1.1 ^ 2 = 1 := sq_eq_one_of_inv_eq61 h1
        have hk := (pow_odd_extra61 hs).1
        rw [p.2.1] at hk
        exact hk.symm
      have hy : p.1.2 = 1 := by
        have hs : p.1.2 ^ 2 = 1 := sq_eq_one_of_inv_eq61 h2
        have hk := (pow_odd_of_sq61 hs).2.2
        rw [p.2.2.1] at hk
        exact hk.symm
      exact Prod.ext hx hy
  have hpos : 0 < Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 7 = 1 ∧
      p.1 * p.2 = p.2 * p.1} := by
    haveI : Nonempty {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 7 = 1 ∧
        p.1 * p.2 = p.2 * p.1} := ⟨⟨(1, 1), by simp⟩⟩
    exact Nat.card_pos
  exact ⟨hodd, hpos⟩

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

private lemma odd_factor63 {G : Type} [Group G] [Fintype G] {P : G → Prop}
    (hinv : ∀ x : G, P x → P x⁻¹) (hone : P 1)
    (hfix : ∀ x : G, P x → x⁻¹ = x → x = 1) :
    Odd (Nat.card {x // P x}) := by
  classical
  refine odd_card_invol63 (fun x : {x // P x} => ⟨x.1⁻¹, hinv x.1 x.2⟩) ?_
    ⟨1, hone⟩ ?_ ?_
  · intro x
    apply Subtype.ext
    simp
  · apply Subtype.ext
    simp
  · intro x heq
    apply Subtype.ext
    exact hfix x.1 x.2 (congrArg Subtype.val heq)

private lemma pow_one_odd63 {G : Type} [Group G] [Fintype G] {k : ℕ}
    (hk : ∀ x : G, x ^ 2 = 1 → x ^ k = x) :
    Odd (Nat.card {x : G // x ^ k = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ k = 1} := by
  classical
  constructor
  · refine odd_factor63 (fun x hx => by rw [inv_pow, hx, inv_one]) (by simp) ?_
    intro x hx hinv
    have h2 : x ^ 2 = 1 := sq_eq_one_of_inv_eq63 hinv
    rw [hk x h2] at hx
    exact hx
  · haveI : Nonempty {x : G // x ^ k = 1} := ⟨⟨1, by simp⟩⟩
    exact Nat.card_pos

private lemma seventh_one63 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 7 = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ 7 = 1} :=
  pow_one_odd63 (fun x h2 => (pow_odd_of_sq63 h2).2.2)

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

private lemma thirteenth_one63 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 13 = 1}) ∧
      1 ≤ Nat.card {x : G // x ^ 13 = 1} :=
  pow_one_odd63 (fun x h2 => pow_thirteen_of_sq63 h2)

private lemma triple_det_card63 {G : Type} [Group G] [Fintype G]
    {P Q : G → Prop} {f : G → G → G} :
    Nat.card {p : G × G × G // P p.1 ∧ Q p.2.1 ∧ p.2.2 = f p.1 p.2.1} =
      Nat.card {x // P x} * Nat.card {y // Q y} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1, f q.1.1 q.2.1), q.1.2, q.2.2, rfl⟩
      left_inv := fun p => by
        obtain ⟨⟨x, y, z⟩, hx, hy, hz⟩ := p
        apply Subtype.ext
        simp only
        rw [show z = f x y from hz]
      right_inv := fun q => rfl }

theorem Conjectures.PaperProblems.MarkelDistinctSeventhThirteenthCommutatorTripleOddGe1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹}) ∧ 1 ≤ Nat.card {p : G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹}) := by
  intro G _ _ _ h
  rw [triple_det_card63 (P := fun x : G => x ^ 7 = 1)
    (Q := fun y : G => y ^ 13 = 1) (f := fun x y => x * y * x⁻¹ * y⁻¹)]
  have hA := seventh_one63 (G := G)
  have hB := thirteenth_one63 (G := G)
  constructor
  · exact hA.1.mul hB.1
  · nlinarith [hA.2, hB.2]

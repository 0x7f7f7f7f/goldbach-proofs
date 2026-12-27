import Mathlib

private lemma parity66 {α : Type} [Fintype α] (f : α → α) (hf : ∀ a, f (f a) = a) :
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

private lemma odd_card_invol66 {α : Type} [Fintype α] (f : α → α)
    (hf : ∀ a, f (f a) = a) (a0 : α) (ha0 : f a0 = a0)
    (hfix : ∀ a, f a = a → a = a0) : Odd (Nat.card α) := by
  classical
  have hpar := parity66 f hf
  haveI : Unique {a // f a = a} :=
    { default := ⟨a0, ha0⟩
      uniq := fun a => Subtype.ext (hfix a.1 a.2) }
  rw [Nat.card_unique (α := {a // f a = a})] at hpar
  exact Nat.odd_iff.mpr hpar

private lemma sq_eq_one_of_inv_eq66 {G : Type} [Group G] {x : G}
    (hx : x⁻¹ = x) : x ^ 2 = 1 := by
  rw [pow_two]
  nth_rewrite 1 [← hx]
  exact inv_mul_cancel x

private lemma pow_odd_of_sq66 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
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

private lemma odd_factor66 {G : Type} [Group G] [Fintype G] {P : G → Prop}
    (hinv : ∀ x : G, P x → P x⁻¹) (hone : P 1)
    (hfix : ∀ x : G, P x → x⁻¹ = x → x = 1) :
    Odd (Nat.card {x // P x}) := by
  classical
  refine odd_card_invol66 (fun x : {x // P x} => ⟨x.1⁻¹, hinv x.1 x.2⟩) ?_
    ⟨1, hone⟩ ?_ ?_
  · intro x
    apply Subtype.ext
    simp
  · apply Subtype.ext
    simp
  · intro x heq
    apply Subtype.ext
    exact hfix x.1 x.2 (congrArg Subtype.val heq)

private lemma pow_one_odd66 {G : Type} [Group G] [Fintype G] {k : ℕ}
    (hk : ∀ x : G, x ^ 2 = 1 → x ^ k = x) :
    Odd (Nat.card {x : G // x ^ k = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ k = 1} := by
  classical
  constructor
  · refine odd_factor66 (fun x hx => by rw [inv_pow, hx, inv_one]) (by simp) ?_
    intro x hx hinv
    have h2 : x ^ 2 = 1 := sq_eq_one_of_inv_eq66 hinv
    rw [hk x h2] at hx
    exact hx
  · haveI : Nonempty {x : G // x ^ k = 1} := ⟨⟨1, by simp⟩⟩
    exact Nat.card_pos

private lemma pow_odd_extra66 {G : Type} [Group G] {x : G} (h2 : x ^ 2 = 1) :
    x ^ 9 = x ∧ x ^ 11 = x := by
  have h9 : x ^ 9 = x := by
    calc x ^ 9 = x ^ 7 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [(pow_odd_of_sq66 h2).2.2, h2, mul_one]
  have h11 : x ^ 11 = x := by
    calc x ^ 11 = x ^ 9 * x ^ 2 := by rw [← pow_add]
      _ = x := by rw [h9, h2, mul_one]
  exact ⟨h9, h11⟩

private lemma ninth_one66 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 9 = 1}) ∧ 1 ≤ Nat.card {x : G // x ^ 9 = 1} :=
  pow_one_odd66 (fun x h2 => (pow_odd_extra66 h2).1)

private lemma eleventh_one66 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 11 = 1}) ∧
      1 ≤ Nat.card {x : G // x ^ 11 = 1} :=
  pow_one_odd66 (fun x h2 => (pow_odd_extra66 h2).2)

private lemma pow_thirteen_of_sq66 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 13 = x := by
  calc x ^ 13 = x ^ 11 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [(pow_odd_extra66 h2).2, h2, mul_one]

private lemma thirteenth_one66 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 13 = 1}) ∧
      1 ≤ Nat.card {x : G // x ^ 13 = 1} :=
  pow_one_odd66 (fun x h2 => pow_thirteen_of_sq66 h2)

private lemma pow_fifteenth_of_sq66 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 15 = x := by
  calc x ^ 15 = x ^ 13 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [pow_thirteen_of_sq66 h2, h2, mul_one]

private lemma pow_seventeenth_of_sq66 {G : Type} [Group G] {x : G}
    (h2 : x ^ 2 = 1) : x ^ 17 = x := by
  calc x ^ 17 = x ^ 15 * x ^ 2 := by rw [← pow_add]
    _ = x := by rw [pow_fifteenth_of_sq66 h2, h2, mul_one]

private lemma seventeenth_one66 {G : Type} [Group G] [Fintype G] :
    Odd (Nat.card {x : G // x ^ 17 = 1}) ∧
      1 ≤ Nat.card {x : G // x ^ 17 = 1} :=
  pow_one_odd66 (fun x h2 => pow_seventeenth_of_sq66 h2)

private lemma det4_2_card66 {G : Type} [Group G] [Fintype G]
    {P0 : G → Prop} {P1 : G → Prop} {P2 : G → Prop} {P3 : G → Prop} {f0 : G → G → G → G → G} {f1 : G → G → G → G → G} :
    Nat.card {p : G × G × G × G × G × G //
        P0 p.1 ∧ P1 p.2.1 ∧ P2 p.2.2.1 ∧ P3 p.2.2.2.1 ∧ p.2.2.2.2.1 = f0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧ p.2.2.2.2.2 = f1 p.1 p.2.1 p.2.2.1 p.2.2.2.1} =
      Nat.card {x // P0 x} * Nat.card {x // P1 x} * Nat.card {x // P2 x} * Nat.card {x // P3 x} := by
  rw [← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_congr
  exact
    { toFun := fun p => (((⟨p.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩), ⟨p.1.2.2.1, p.2.2.2.1⟩), ⟨p.1.2.2.2.1, p.2.2.2.2.1⟩)
      invFun := fun q => ⟨(q.1.1.1.1, q.1.1.2.1, q.1.2.1, q.2.1, f0 q.1.1.1.1 q.1.1.2.1 q.1.2.1 q.2.1, f1 q.1.1.1.1 q.1.1.2.1 q.1.2.1 q.2.1), q.1.1.1.2, q.1.1.2.2, q.1.2.2, q.2.2, rfl, rfl⟩
      left_inv := fun p => by
        obtain ⟨⟨x, y, z, w, v0, v1⟩, ha, hb, hc, hd, he, hf⟩ := p
        apply Subtype.ext
        simp only
        rw [show v0 = f0 x y z w from he, show v1 = f1 x y z w from hf]
      right_inv := fun q => rfl }

theorem Conjectures.PaperProblems.MarkelDistinctNinthEleventhTwoFormSextupleOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G × G × G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2.1 ^ 13 = 1 ∧ p.2.2.2.1 ^ 17 = 1 ∧ p.2.2.2.2.1 = (p.1 * p.2.1 * p.2.2.1 * p.2.2.2.1) ^ 2 ∧ p.2.2.2.2.2 = p.1⁻¹ * p.2.1 * p.2.2.1⁻¹ * p.2.2.2.1}) ∧ 1 ≤ Nat.card {p : G × G × G × G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2.1 ^ 13 = 1 ∧ p.2.2.2.1 ^ 17 = 1 ∧ p.2.2.2.2.1 = (p.1 * p.2.1 * p.2.2.1 * p.2.2.2.1) ^ 2 ∧ p.2.2.2.2.2 = p.1⁻¹ * p.2.1 * p.2.2.1⁻¹ * p.2.2.2.1}) := by
  intro G _ _ _ h
  rw [det4_2_card66 (P0 := fun x : G => x ^ 9 = 1)
    (P1 := fun y : G => y ^ 11 = 1)
    (P2 := fun z : G => z ^ 13 = 1)
    (P3 := fun w : G => w ^ 17 = 1)
    (f0 := fun x y z w => (x * y * z * w) ^ 2)
    (f1 := fun x y z w => x⁻¹ * y * z⁻¹ * w)]
  have hA := ninth_one66 (G := G)
  have hB := eleventh_one66 (G := G)
  have hC := thirteenth_one66 (G := G)
  have hD := seventeenth_one66 (G := G)
  constructor
  · exact ((hA.1.mul hB.1).mul hC.1).mul hD.1
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA.2 hB.2) hC.2) hD.2

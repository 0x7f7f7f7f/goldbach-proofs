import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.SingularOriginPointCountCuspNode : ∀ (k : Type) [Field k] [Finite k] (W : WeierstrassCurve k), W.a₃ = 0 → W.a₄ = 0 → W.a₆ = 0 → (W.c₄ = 0 → Nat.card W.toAffine.Point = Nat.card k) ∧ (W.c₄ ≠ 0 → ((∃ m : k, m ^ 2 + W.a₁ * m - W.a₂ = 0) → Nat.card W.toAffine.Point = Nat.card k - 1) ∧ ((¬ ∃ m : k, m ^ 2 + W.a₁ * m - W.a₂ = 0) → Nat.card W.toAffine.Point = Nat.card k + 1)) := by
  intro k _ _ W h3 h4 h6
  classical
  have hxne : ∀ {x y : k}, W.toAffine.Nonsingular x y → x ≠ 0 := by
    intro x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff,
      h3, h4, h6] at h
    grind
  have hdiv : ∀ {x y : k}, W.toAffine.Nonsingular x y →
      (y / x) ^ 2 + W.a₁ * (y / x) - W.a₂ = x := by
    intro x y h
    have hx := hxne h
    have he := h.1
    rw [WeierstrassCurve.Affine.equation_iff, h3, h4, h6] at he
    field_simp
    linear_combination he
  have hns : ∀ {m : k}, m ^ 2 + W.a₁ * m - W.a₂ ≠ 0 →
      W.toAffine.Nonsingular (m ^ 2 + W.a₁ * m - W.a₂)
        (m * (m ^ 2 + W.a₁ * m - W.a₂)) := by
    intro m hm
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff,
      h3, h4, h6]
    constructor
    · ring
    by_contra! hs
    apply pow_ne_zero 2 hm
    linear_combination -hs.1 - m * hs.2
  have e : {xy : k × k // W.toAffine.Nonsingular xy.1 xy.2} ≃
      {m // m ^ 2 + W.a₁ * m - W.a₂ ≠ 0} :=
    { toFun := fun ⟨(x, y), h⟩ => ⟨y / x, by rw [hdiv h]; exact hxne h⟩
      invFun := fun m => ⟨(m.val ^ 2 + W.a₁ * m.val - W.a₂,
        m.val * (m.val ^ 2 + W.a₁ * m.val - W.a₂)), hns m.property⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, h⟩
        apply Subtype.ext
        change ((y / x) ^ 2 + W.a₁ * (y / x) - W.a₂,
          y / x * ((y / x) ^ 2 + W.a₁ * (y / x) - W.a₂)) = (x, y)
        rw [hdiv h, div_mul_cancel₀ _ (hxne h)]
      right_inv := fun m => Subtype.ext (mul_div_cancel_right₀ _ m.property) }
  have hcard : Nat.card W.toAffine.Point +
      Nat.card {m // m ^ 2 + W.a₁ * m - W.a₂ = 0} = Nat.card k + 1 := by
    rw [Nat.card_congr (WeierstrassCurve.Affine.nonsingularPointEquiv _)]
    change Nat.card (Option _) + _ = _
    rw [Nat.card_congr (Equiv.optionCongr e),
      ← Nat.card_congr (Equiv.sumCompl (fun m => m ^ 2 + W.a₁ * m - W.a₂ = 0)),
      Nat.card_sum]
    letI := Fintype.ofFinite k
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, ne_eq]
    omega
  have hc4 : W.c₄ = (discrim 1 W.a₁ (-W.a₂)) ^ 2 := by
    simp [discrim, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, h3, h4]
  have hroots : ∀ r : k, 1 * (r * r) + W.a₁ * r + (-W.a₂) = 0 →
      (discrim 1 W.a₁ (-W.a₂) = 0 →
        Nat.card {x : k // 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0} = 1) ∧
      (discrim 1 W.a₁ (-W.a₂) ≠ 0 →
        Nat.card {x : k // 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0} = 2) := by
    intro r hr
    have hfac : ∀ x : k, 1 * (x * x) + W.a₁ * x + (-W.a₂) =
        1 * (x - r) * (x - (-W.a₁ / 1 - r)) := by
      intro x
      field_simp
      linear_combination hr
    have hpair : {x : k | 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0} =
        {r, -W.a₁ / 1 - r} := by
      ext x
      show 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0 ↔ x = r ∨ x = -W.a₁ / 1 - r
      rw [hfac x]
      simp [sub_eq_zero]
    have hother : (r = -W.a₁ / 1 - r ↔ discrim 1 W.a₁ (-W.a₂) = 0) := by
      have ee : 2 * 1 * r + W.a₁ = 1 * (r - (-W.a₁ / 1 - r)) := by
        field_simp
        ring
      rw [discrim_eq_sq_of_quadratic_eq_zero hr, ee]
      simp [sub_eq_zero]
    constructor
    · intro hd
      have heq : r = -W.a₁ / 1 - r := hother.mpr hd
      change Set.ncard {x : k | 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0} = 1
      rw [hpair, ← heq]
      simp
    · intro hd
      have hne : r ≠ -W.a₁ / 1 - r := fun hh => hd (hother.mp hh)
      change Set.ncard {x : k | 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0} = 2
      rw [hpair]
      exact Set.ncard_pair hne
  have hrootcard : (discrim 1 W.a₁ (-W.a₂) = 0 →
        Nat.card {m // m ^ 2 + W.a₁ * m - W.a₂ = 0} = 1) ∧
      (discrim 1 W.a₁ (-W.a₂) ≠ 0 →
        ((∃ m : k, m ^ 2 + W.a₁ * m - W.a₂ = 0) →
          Nat.card {m // m ^ 2 + W.a₁ * m - W.a₂ = 0} = 2) ∧
        ((¬ ∃ m : k, m ^ 2 + W.a₁ * m - W.a₂ = 0) →
          Nat.card {m // m ^ 2 + W.a₁ * m - W.a₂ = 0} = 0)) := by
    have hconv : ∀ s : ℕ,
        Nat.card {x : k // 1 * (x * x) + W.a₁ * x + (-W.a₂) = 0} = s →
        Nat.card {m // m ^ 2 + W.a₁ * m - W.a₂ = 0} = s := by
      intro s hs
      rw [← hs]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun m => ?_
      simp only [sq]
      constructor <;> intro hh <;> linear_combination hh
    constructor
    · intro hd
      have hex : ∃ r : k, 1 * (r * r) + W.a₁ * r + (-W.a₂) = 0 := by
        by_cases h2 : (2 : k) = 0
        · haveI : CharP k 2 :=
            (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h2)
          have h4' : (4 : k) = 0 := by
            rw [show (4 : k) = 2 * 2 by ring, h2, zero_mul]
          have hb : W.a₁ = 0 := by simpa [discrim, h4'] using hd
          obtain ⟨x, hx⟩ : ∃ x : k, x ^ 2 = -(-W.a₂) / 1 := surjective_frobenius k 2 _
          exact ⟨x, by rw [← sq, hx, hb]; field_simp; ring⟩
        haveI : NeZero (2 : k) := ⟨h2⟩
        exact ((discrim_eq_zero_iff one_ne_zero).mp hd).exists
      obtain ⟨r, hr⟩ := hex
      exact hconv 1 ((hroots r hr).1 hd)
    · intro hd
      constructor
      · rintro ⟨r, hr⟩
        have hr' : 1 * (r * r) + W.a₁ * r + (-W.a₂) = 0 := by
          linear_combination hr
        exact hconv 2 ((hroots r hr').2 hd)
      · intro hnone
        have hempty : IsEmpty {m // m ^ 2 + W.a₁ * m - W.a₂ = 0} :=
          ⟨fun m => hnone ⟨m.val, m.property⟩⟩
        simp
  constructor
  · intro hc
    have hd : discrim 1 W.a₁ (-W.a₂) = 0 :=
      sq_eq_zero_iff.mp (hc4.symm.trans hc)
    have hq := hrootcard.1 hd
    omega
  · intro hc
    have hd : discrim 1 W.a₁ (-W.a₂) ≠ 0 := by
      simpa [hc4] using hc
    constructor
    · intro hex
      have hq := (hrootcard.2 hd).1 hex
      omega
    · intro hnone
      have hq := (hrootcard.2 hd).2 hnone
      omega

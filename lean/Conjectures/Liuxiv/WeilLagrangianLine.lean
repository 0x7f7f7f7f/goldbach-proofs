import Mathlib

theorem Conjectures.Liuxiv.WeilLagrangianLine : (∀ (A : Type) [AddCommGroup A] [Fintype A] (L : AddSubgroup A)
  [DecidablePred (fun x => x ∈ L)] (B : A → A → ℂˣ),
  (∀ x y z, B (x + y) z = B x z * B y z) →
  (∀ x y, B x y = B y x) → (∀ x, (∀ y, B x y = 1) → x = 0) →
  (∀ x, x ∈ L ↔ ∀ y ∈ L, B x y = 1) →
  let δ := fun x : A => if x ∈ L then (1 : ℂ) else 0
  Nat.card L ^ 2 = Fintype.card A ∧
  (∀ y, (∑ x, δ x * (B x y : ℂ)) = (Nat.card L : ℂ) * δ y) ∧
  ∀ f : A → ℂ, (∀ a ∈ L, ∀ b ∈ L, ∀ x, (B x b : ℂ) * f (x + a) = f x) ↔
    ∃ c : ℂ, f = c • δ) := by
  classical
  intro A _ _ L _ B add sym nd lag δ
  have bz (x : A) : B 0 x = 1 := by
    have e := add 0 0 x
    rw [zero_add] at e
    exact mul_left_cancel (show B 0 x * B 0 x = B 0 x * 1 by rw [← e, mul_one])
  have shift (x a : A) (ha : a ∈ L) : δ (x+a) = δ x := by
    simp only [δ, L.add_mem_cancel_right ha]
  have ortho (f : A → ℂ) (x a : A) (h : ∀ y, f (y+a) = f y)
      (ha : B x a ≠ 1) : (∑ y, f y * (B y x : ℂ)) = 0 := by
    let z := ∑ y, f y * (B y x : ℂ)
    have e : z * (B x a : ℂ) = z := by
      unfold z
      rw [Finset.sum_mul]
      apply Fintype.sum_equiv (Equiv.addRight a)
      intro y
      change _ = f (y+a) * (B (y+a) x : ℂ)
      rw [h, add, sym a x, Units.val_mul, mul_assoc]
    exact (mul_eq_zero.mp (show z * ((B x a : ℂ) - 1) = 0 by rw [mul_sub, e, mul_one, sub_self])).resolve_right
      (fun hz => ha (Units.ext (sub_eq_zero.mp hz)))
  have card : (∑ x, δ x) = (Nat.card L : ℂ) := by
    rw [Nat.card_eq_fintype_card, show Fintype.card L =
        (Finset.univ.filter fun x => x ∈ L).card from Fintype.card_subtype (fun x => x ∈ L)]
    simp [δ]
  have four : ∀ y, (∑ x, δ x * (B x y : ℂ)) = (Nat.card L : ℂ) * δ y := by
    intro y
    by_cases hy : y ∈ L
    · rw [show δ y = 1 by simp [δ,hy], mul_one, ← card]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ L
      · simp [(lag x).mp hx y hy]
      · simp [δ,hx]
    · have hn := mt (lag y).mpr hy
      push Not at hn
      obtain ⟨a,ha,hn⟩ := hn
      rw [ortho δ y a (fun z => shift z a ha) hn]
      simp [δ,hy]
  refine ⟨?_, four, ?_⟩
  · apply (Nat.cast_injective (R := ℂ))
    rw [Nat.cast_pow, sq, ← card]
    calc
      _ = ∑ y, (∑ x, δ x * (B x y : ℂ)) := by
        simp_rw [four]
        rw [← Finset.mul_sum, card]
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_eq_single (0 : A)]
        · simp [bz,δ,L.zero_mem]
        · intro x _ hx
          have hbad := mt (nd x) hx
          push Not at hbad
          obtain ⟨a,ha⟩ := hbad
          simp_rw [sym x]
          exact ortho (fun _ => δ x) x a (fun _ => rfl) ha
        · simp
  · intro f
    constructor
    · intro h
      refine ⟨f 0, ?_⟩
      funext x
      change f x = f 0 * δ x
      by_cases hx : x ∈ L
      · simpa [δ,hx,bz] using h x hx 0 L.zero_mem 0
      · have hn := mt (lag x).mpr hx
        push Not at hn
        obtain ⟨b,hb,hn⟩ := hn
        have e := h 0 L.zero_mem b hb x
        rw [add_zero] at e
        have zz : ((B x b : ℂ) - 1) * f x = 0 := by rw [sub_mul,e,one_mul,sub_self]
        rw [(mul_eq_zero.mp zz).resolve_left (fun h0 => hn (Units.ext (sub_eq_zero.mp h0)))]
        simp [δ,hx]
    · rintro ⟨c,rfl⟩ a ha b hb x
      change (B x b : ℂ) * (c * δ (x+a)) = c * δ x
      rw [shift x a ha]
      by_cases hx : x ∈ L
      · simp [(lag x).mp hx b hb]
      · simp [δ,hx]

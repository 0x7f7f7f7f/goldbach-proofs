import Mathlib

private lemma shift_ne {p a D : ℕ} (hp : p % 4 = 1 ∨ p % 4 = 3) (ha : a < p)
    (hD0 : 0 < D) (hD : D < p) (hD4 : D % 4 ≠ 0 ∧ D % 4 ≠ p % 4) :
    ((a + D) % p) % 4 ≠ a % 4 := by
  by_cases h : a + D < p
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have h2 : (a + D) % p = a + D - p := by
      conv_lhs => rw [show a + D = p + (a + D - p) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    omega

private lemma mul_color_ne {p u D : ℕ} [NeZero p] (hp : p % 4 = 1 ∨ p % 4 = 3)
    {δ : ZMod p} (hδ : (u : ZMod p) * δ = (D : ZMod p))
    (hD0 : 0 < D) (hD : D < p) (hD4 : D % 4 ≠ 0 ∧ D % 4 ≠ p % 4) (t : ZMod p) :
    (⟨((u : ZMod p) * (t + δ)).val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) ≠
      ⟨((u : ZMod p) * t).val % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  have he : (u : ZMod p) * (t + δ) =
      ((((u : ZMod p) * t).val + D : ℕ) : ZMod p) := by
    have hcast : (u : ZMod p) * t + (D : ZMod p) =
        ((((u : ZMod p) * t).val + D : ℕ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [mul_add, hδ, hcast]
  rw [he, ZMod.val_natCast]
  intro hcontra
  exact shift_ne hp (ZMod.val_lt _) hD0 hD hD4 (Fin.mk.inj hcontra)



theorem Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring : (∀ p q : ℕ, 1 < q → q < p → (p % 4 = 1 ∨ p % 4 = 3) → q % 4 = 1 → ∃ col : ZMod p → Fin 4, ∀ t : ZMod p, col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t ∧ col (t + (1 - (q : ZMod p))) ≠ col t ∧ col (t - (1 - (q : ZMod p))) ≠ col t) := by
  intro p q hq1 hqp hp hq
  haveI : NeZero p := ⟨by omega⟩
  have build : ∀ u D1 D2 D3 D4 : ℕ,
      (u : ZMod p) * 1 = (D1 : ZMod p) →
      (u : ZMod p) * (-1) = (D2 : ZMod p) →
      (u : ZMod p) * (1 - (q : ZMod p)) = (D3 : ZMod p) →
      (u : ZMod p) * (-(1 - (q : ZMod p))) = (D4 : ZMod p) →
      (0 < D1 ∧ D1 < p ∧ D1 % 4 ≠ 0 ∧ D1 % 4 ≠ p % 4) →
      (0 < D2 ∧ D2 < p ∧ D2 % 4 ≠ 0 ∧ D2 % 4 ≠ p % 4) →
      (0 < D3 ∧ D3 < p ∧ D3 % 4 ≠ 0 ∧ D3 % 4 ≠ p % 4) →
      (0 < D4 ∧ D4 < p ∧ D4 % 4 ≠ 0 ∧ D4 % 4 ≠ p % 4) →
      ∃ col : ZMod p → Fin 4, ∀ t : ZMod p,
        col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t ∧
        col (t + (1 - (q : ZMod p))) ≠ col t ∧
        col (t - (1 - (q : ZMod p))) ≠ col t := by
    intro u D1 D2 D3 D4 h1 h2 h3 h4 b1 b2 b3 b4
    refine ⟨fun x => ⟨((u : ZMod p) * x).val % 4, Nat.mod_lt _ (by norm_num)⟩,
      fun t => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact mul_color_ne hp h1 b1.1 b1.2.1 ⟨b1.2.2.1, b1.2.2.2⟩ t
    · have e : t - 1 = t + (-1) := by ring
      rw [e]
      exact mul_color_ne hp h2 b2.1 b2.2.1 ⟨b2.2.2.1, b2.2.2.2⟩ t
    · exact mul_color_ne hp h3 b3.1 b3.2.1 ⟨b3.2.2.1, b3.2.2.2⟩ t
    · have e : t - (1 - (q : ZMod p)) = t + (-(1 - (q : ZMod p))) := by ring
      rw [e]
      exact mul_color_ne hp h4 b4.1 b4.2.1 ⟨b4.2.2.1, b4.2.2.2⟩ t
  by_cases hA : p < 2 * (q - 1)
  · exact build 2 2 (p - 2) (2 * p - 2 * (q - 1)) (2 * (q - 1) - p)
      (by simp)
      (by rw [Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self]; push_cast; ring)
      (by rw [Nat.cast_sub (by omega : 2 * (q - 1) ≤ 2 * p), Nat.cast_mul,
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self]
          push_cast; ring)
      (by rw [Nat.cast_sub (by omega : p ≤ 2 * (q - 1)), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self]; push_cast; ring)
      (by omega) (by omega) (by omega) (by omega)
  · set a := q - 1 with ha
    have ha4 : a % 4 = 0 := by omega
    have ha_pos : 4 ≤ a := by omega
    set k := p / a with hk
    set r := p % a with hr
    have hpr : p = k * a + r := by
      rw [hk, hr, mul_comm (p / a) a]
      exact (Nat.div_add_mod p a).symm
    have hr_lt : r < a := Nat.mod_lt _ (by omega)
    have hka4 : (k * a) % 4 = 0 := by
      rw [Nat.mul_mod, ha4]; simp
    have hr4 : r % 4 = p % 4 := by omega
    have hr_pos : 0 < r := by omega
    have hk2 : 2 ≤ k := by
      by_contra h
      push_neg at h
      have hka : k * a ≤ a := by
        calc k * a ≤ 1 * a := Nat.mul_le_mul_right a (by omega : k ≤ 1)
        _ = a := one_mul a
      omega
    obtain ⟨s, hs_lt, hs4⟩ : ∃ s : ℕ, s < 4 ∧ (k + 1 + s) % 4 = 2 :=
      ⟨(6 - (k + 1) % 4) % 4, by omega, by omega⟩
    set u := k + 1 + s with hu
    have hu4 : u % 4 = 2 := hs4
    have h4k : 4 * k ≤ p := by
      have h1 : k * 4 ≤ k * a := Nat.mul_le_mul_left k ha_pos
      omega
    have hu_lt : u < p := by omega
    set w := a + s * a - r with hw
    have hsa4 : (s * a) % 4 = 0 := by
      rw [Nat.mul_mod, ha4]; simp
    have hua : u * a = p + w := by
      have hexp : u * a = k * a + a + s * a := by ring
      omega
    have hw_pos : 0 < w := by omega
    have hw_lt : w < 2 * p := by
      have h1 : s * a ≤ 3 * a := Nat.mul_le_mul_right a (by omega)
      omega
    have cast4 : ∀ D : ℕ, u * a = p + D ∨ u * a = 2 * p + D →
        (u : ZMod p) * (-(1 - (q : ZMod p))) = (D : ZMod p) := by
      intro D hD
      have e1 : (u : ZMod p) * (-(1 - (q : ZMod p))) =
          ((u * a : ℕ) : ZMod p) := by
        show (u : ZMod p) * (-(1 - (q : ZMod p))) =
          ((u * (q - 1) : ℕ) : ZMod p)
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast
        ring
      rw [e1]
      rcases hD with h | h <;> rw [h] <;> push_cast <;>
        simp [ZMod.natCast_self]
    have cast3 : ∀ D : ℕ, 0 < D → D < p →
        (u * a = p + D ∨ u * a = 2 * p + D) →
        (u : ZMod p) * (1 - (q : ZMod p)) = ((p - D : ℕ) : ZMod p) := by
      intro D hD0 hDp hD
      have e1 : (u : ZMod p) * (1 - (q : ZMod p)) =
          -((u * a : ℕ) : ZMod p) := by
        show (u : ZMod p) * (1 - (q : ZMod p)) =
          -((u * (q - 1) : ℕ) : ZMod p)
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast
        ring
      rw [e1, Nat.cast_sub (by omega : D ≤ p), ZMod.natCast_self]
      rcases hD with h | h <;> rw [h] <;> push_cast <;>
        simp [ZMod.natCast_self]
    by_cases hw : w < p
    · exact build u u (p - u) (p - w) w
        (by simp)
        (by rw [Nat.cast_sub (by omega : u ≤ p), ZMod.natCast_self]
            push_cast; ring)
        (cast3 w hw_pos hw (Or.inl hua))
        (cast4 w (Or.inl hua))
        (by omega) (by omega) (by omega) (by omega)
    · have hua2 : u * a = 2 * p + (w - p) := by omega
      exact build u u (p - u) (p - (w - p)) (w - p)
        (by simp)
        (by rw [Nat.cast_sub (by omega : u ≤ p), ZMod.natCast_self]
            push_cast; ring)
        (cast3 (w - p) (by omega) (by omega) (Or.inr hua2))
        (cast4 (w - p) (Or.inr hua2))
        (by omega) (by omega) (by omega) (by omega)

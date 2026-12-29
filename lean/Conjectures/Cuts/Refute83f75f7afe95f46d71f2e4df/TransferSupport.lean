import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Tactic.Ring

/-!
Recover the number of positive-weight pairs from the normalized average.
The two sparse weights cost at most one inverse mass each.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02

def survivors {P : ℕ} [Fact P.Prime] (F G H K : ZMod P → ℝ) (z : ZMod P) :
    Finset (ZMod P × ZMod P) :=
  univ.filter fun v => 0 < F v.1 ∧ 0 < G v.2 ∧
    0 < H (3 * v.1 + (z - 1) * v.2) ∧ 0 < K (2 * v.1 + z * v.2)

variable {P : ℕ} [Fact P.Prime]

private theorem total_count (F G : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) :
    (P : ℝ) ^ 2 * count4 F G A =
      ∑ v : ZMod P × ZMod P, F v.1 * G v.2 * A v.1 v.2 := by
  let w (v : ZMod P × ZMod P) := F v.1 * G v.2 * A v.1 v.2
  have hav : count4 F G A = 𝔼 v, w v := by
    rw [← univ_product_univ, expect_product]
    rfl
  have h := Fintype.card_mul_expect w
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h
  rw [hav]
  exact h

private theorem support_term {a b d e L Z : ℝ} (ha : 0 ≤ a ∧ a ≤ L) (hb : 0 ≤ b ∧ b ≤ Z * L)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) :
    a * b * (d * e) ≤ if 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e then L * (Z * L) else 0 := by
  split
  · have hde : d * e ≤ 1 := (mul_le_mul hd.2 he.2 he.1 zero_le_one).trans_eq (one_mul _)
    exact (mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) hde).trans
      (mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2))
  · rename_i h
    rcases ha.1.eq_or_lt with ha' | ha'
    · simp [← ha']
    rcases hb.1.eq_or_lt with hb' | hb'
    · simp [← hb']
    rcases hd.1.eq_or_lt with hd' | hd'
    · simp [← hd']
    rcases he.1.eq_or_lt with he' | he'
    · simp [← he']
    exact (h ⟨ha', hb', hd', he'⟩).elim

theorem survivors_many (F G H K : ZMod P → ℝ) (z : ZMod P) (X Z : ℕ) (M l c : ℝ)
    (hp : X ≤ P) (hl : 0 < l) (hc : 0 < c) (hm : 1 / (200000000 * l) ≤ M)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ (1 : ℝ) * M⁻¹)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ (Z : ℝ) * M⁻¹)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hK : ∀ x, 0 ≤ K x ∧ K x ≤ 1)
    (hs : c ^ 4 / 2 ≤ count4 F G (form H K z)) :
    (c ^ 4 / (2 * 200000000 ^ 2)) * (X : ℝ) ^ 2 ≤
      (Z : ℝ) * ((survivors F G H K z).card : ℝ) * l ^ 2 := by
  let L := 200000000 * l
  have hM : M⁻¹ ≤ L := by
    simpa only [L, one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hm
  have hF' (x : ZMod P) : 0 ≤ F x ∧ F x ≤ L :=
    ⟨(hF x).1, (hF x).2.trans ((one_mul _).trans_le hM)⟩
  have hG' (x : ZMod P) : 0 ≤ G x ∧ G x ≤ (Z : ℝ) * L :=
    ⟨(hG x).1, (hG x).2.trans (mul_le_mul_of_nonneg_left hM (by positivity))⟩
  have hsum : (P : ℝ) ^ 2 * count4 F G (form H K z) ≤
      ((survivors F G H K z).card : ℝ) * (L * ((Z : ℝ) * L)) := by
    rw [total_count, ← nsmul_eq_mul, ← sum_const, survivors, sum_filter]
    exact sum_le_sum fun v _ => support_term (hF' _) (hG' _) (hH _) (hK _)
  have hp' : (X : ℝ) ≤ (P : ℝ) := by exact_mod_cast hp
  have hx := mul_le_mul (pow_le_pow_left₀ (by positivity) hp' 2) hs (by positivity) (sq_nonneg _)
  calc
    _ = ((X : ℝ) ^ 2 * (c ^ 4 / 2)) / 200000000 ^ 2 := by ring
    _ ≤ (((survivors F G H K z).card : ℝ) * (L * ((Z : ℝ) * L))) / 200000000 ^ 2 :=
      div_le_div_of_nonneg_right (hx.trans hsum) (by positivity)
    _ = _ := by unfold L; ring

end EG02

import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Base
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

namespace P61.PellGrid

def pair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | j + 1 =>
    let v := pair j
    (3 * v.1 + 4 * v.2, 2 * v.1 + 3 * v.2)

def P (j : ℕ) : ℕ := (pair j).1
def Q (j : ℕ) : ℕ := (pair j).2

theorem P_succ (j : ℕ) : P (j + 1) = 3 * P j + 4 * Q j := rfl

theorem Q_succ (j : ℕ) : Q (j + 1) = 2 * P j + 3 * Q j := rfl

theorem pell (j : ℕ) : P j ^ 2 = 2 * Q j ^ 2 + 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [P_succ, Q_succ]
    nlinarith

theorem coprime (j : ℕ) : (P j).Coprime (Q j) := by
  let g := (P j).gcd (Q j)
  have h₁ : g ∣ P j ^ 2 := dvd_pow (Nat.gcd_dvd_left _ _) (by decide)
  have h₂ : g ∣ 2 * Q j ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right _ _) (by decide)) _
  rw [pell] at h₁
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₂).mp h₁)

theorem bounds (j : ℕ) :
    j + 3 ≤ P j ∧ 2 ≤ Q j ∧ 2 * P j ≤ 3 * Q j ∧ 4 * Q j ≤ 3 * P j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [P_succ, Q_succ]
    omega

theorem growth (j : ℕ) :
    3 * P j ≤ P (j + 1) ∧ P (j + 1) ≤ 6 * P j ∧
    3 * Q j ≤ Q (j + 1) ∧ Q (j + 1) ≤ 6 * Q j := by
  rw [P_succ, Q_succ]
  have := bounds j
  omega

structure Grid (α : ℝ) (J : ℕ) (h : ℝ) (N m : ℕ → ℕ) : Prop where
  first : 2 ≤ N 0
  first_two : N 0 + N 1 ≤ 21
  grow : ∀ j, 3 * N j ≤ N (j + 1)
  step : ∀ j, N (j + 1) ≤ 6 * N j
  coprime : ∀ j, (N j).Coprime (m j)
  error : ∀ j ≤ J, |h - 1 - (m j : ℝ) / N j| ≤ 5 / (N j : ℝ) ^ 2
  last : Real.sqrt α / 9 < N J

theorem Grid.pos {α h : ℝ} {J : ℕ} {N m : ℕ → ℕ}
    (g : Grid α J h N m) (j : ℕ) : 0 < N j := by
  induction j with
  | zero => exact lt_of_lt_of_le (by decide) g.first
  | succ j ih => have := g.grow j; omega

theorem defect (B : Base) :
    0 ≤ 1 - 2 * B.q ^ 2 ∧ 1 - 2 * B.q ^ 2 ≤ 2 / B.α := by
  have ha := B.alpha_ge
  have hlo := B.hq₁
  have hhi := B.hq₂
  have hα := B.alpha_pos
  have hp : (B.α - B.q) ^ 2 = 2 * (B.α * B.q) ^ 2 + 1 := by
    rw [B.hmul, B.hα, add_sub_cancel_right]
    exact_mod_cast B.pell
  have hid : (1 - 2 * B.q ^ 2) * B.α ^ 2 = 2 * B.α * B.q - B.q ^ 2 + 1 := by
    linarith only [hp]
  constructor
  · apply nonneg_of_mul_nonneg_left _ (pow_pos hα 2)
    rw [hid]
    nlinarith
  · rw [le_div_iff₀ hα]
    apply le_of_mul_le_mul_right _ hα
    nlinarith [mul_le_mul_of_nonneg_left hhi hα.le]

private theorem ratios (j : ℕ) :
    0 < (Q j : ℝ) ∧ (Q j : ℝ) ≤ P j ∧ (2 : ℝ) * P j ≤ 3 * Q j := by
  have := bounds j
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < Q j by omega)
  · exact_mod_cast (show Q j ≤ P j by omega)
  · exact_mod_cast this.2.2.1

theorem direct_error (B : Base) {j : ℕ} (hj : (P j : ℝ) ≤ Real.sqrt B.α) :
    |B.q - (Q j : ℝ) / P j| ≤ 2 / (P j : ℝ) ^ 2 := by
  obtain ⟨hq, hqp, hratio⟩ := ratios j
  have hp := hq.trans_le hqp
  let y := (Q j : ℝ) / P j
  have hy : 2 / 3 ≤ y := (le_div_iff₀ hp).mpr (by linarith)
  have he : 1 - 2 * y ^ 2 = 1 / (P j : ℝ) ^ 2 := by
    have h : (P j : ℝ) ^ 2 = 2 * (Q j : ℝ) ^ 2 + 1 := by exact_mod_cast pell j
    dsimp [y]
    field_simp
    linarith only [h]
  have hsq : (P j : ℝ) ^ 2 ≤ B.α :=
    (pow_le_pow_left₀ hp.le hj 2).trans_eq (Real.sq_sqrt B.alpha_pos.le)
  obtain ⟨h₀, h₁⟩ := defect B
  have h₂ := h₁.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hp 2) hsq)
  have h₃ : 0 ≤ 1 / (P j : ℝ) ^ 2 := by positivity
  have hmul : |(B.q - y) * (2 * (B.q + y))| ≤ 2 / (P j : ℝ) ^ 2 := by
    rw [show 2 / (P j : ℝ) ^ 2 = 2 * (1 / (P j : ℝ) ^ 2) by ring] at h₂ ⊢
    rw [abs_le]
    constructor <;> linarith only [he, h₀, h₂, h₃]
  have hsum : 1 ≤ 2 * (B.q + y) := by linarith [B.hq₁]
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hsum)] at hmul
  exact (le_mul_of_one_le_right (abs_nonneg _) hsum).trans hmul

theorem reciprocal_error (B : Base) {j : ℕ} (hj : (P j : ℝ) ≤ Real.sqrt B.α) :
    |(1 + B.q) / B.q - 1 - (P j : ℝ) / Q j| ≤ 5 / (Q j : ℝ) ^ 2 := by
  obtain ⟨hq, hqp, hratio⟩ := ratios j
  have hp := hq.trans_le hqp
  have hq' := B.q_pos
  let y := (Q j : ℝ) / P j
  have hy : 2 / 3 ≤ y := (le_div_iff₀ hp).mpr (by linarith)
  have hprod : 2 ≤ 5 * (B.q * y) := by nlinarith [B.hq₁]
  have hid : (1 + B.q) / B.q - 1 - (P j : ℝ) / Q j =
      -(B.q - y) / (B.q * y) := by
    dsimp [y]
    field_simp
    ring
  have hpos : 0 < B.q * y := by linarith
  rw [hid, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos, div_mul_eq_mul_div]
  exact (direct_error B hj).trans <|
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hq 2)
      (pow_le_pow_left₀ hq.le hqp 2)).trans <|
    div_le_div_of_nonneg_right hprod (sq_nonneg _)

theorem cutoff (B : Base) (ha : 289 ≤ B.α) :
    ∃ J : ℕ, 1 ≤ J ∧ (∀ j ≤ J, (P j : ℝ) ≤ Real.sqrt B.α) ∧
      Real.sqrt B.α < P (J + 1) := by
  classical
  have h17 : 17 ≤ Real.sqrt B.α := by
    nlinarith [Real.sq_sqrt B.alpha_pos.le, Real.sqrt_nonneg B.α]
  have hex : ∃ j : ℕ, Real.sqrt B.α < P (j + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt B.α)
    have h : n ≤ P (n + 1) := by have := (bounds (n + 1)).1; omega
    exact ⟨n, hn.trans_le (by exact_mod_cast h)⟩
  let J := Nat.find hex
  have hstop : Real.sqrt B.α < P (J + 1) := Nat.find_spec hex
  refine ⟨J, ?_, ?_, hstop⟩
  · by_contra! h
    rw [show J = 0 by omega, show P (0 + 1) = 17 by decide] at hstop
    norm_num at hstop
    linarith
  · intro j hj
    cases j with
    | zero =>
      rw [show P 0 = 3 by decide]
      norm_num
      linarith
    | succ i => exact le_of_not_gt (Nat.find_min hex (show i < J by omega))

theorem grids (B : Base) (ha : 289 ≤ B.α) :
    ∃ J : ℕ, 1 ≤ J ∧ Grid B.α J (1 + B.q) P Q ∧ Grid B.α J ((1 + B.q) / B.q) Q P := by
  obtain ⟨J, hJ, hsmall, hstop⟩ := cutoff B ha
  have hstep : (P (J + 1) : ℝ) ≤ 6 * P J := by exact_mod_cast (growth J).2.1
  have hlast : Real.sqrt B.α / 9 < Q J := by linarith [(ratios J).2.2]
  refine ⟨J, hJ, ⟨by decide, by decide, fun j => (growth j).1, fun j => (growth j).2.1,
    coprime, ?_, hlast.trans_le (ratios J).2.1⟩,
    ⟨by decide, by decide, fun j => (growth j).2.2.1, fun j => (growth j).2.2.2,
      fun j => (coprime j).symm, fun j hj => reciprocal_error B (hsmall j hj), hlast⟩⟩
  intro j hj
  rw [add_sub_cancel_left]
  exact (direct_error B (hsmall j hj)).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

open Finset

theorem sum_rational_grid {N m : ℕ} (hN : 0 < N) (hc : N.Coprime m)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    ∑ k ∈ range N, f (x + (k : ℝ) * (1 + (m : ℝ) / N)) =
    ∑ k ∈ range N, f (x + (k : ℝ) / N) := by
  let r := fun k : ℕ => k * m % N
  have inj : Set.InjOn r (range N) := by
    intro i hi j hj hij
    have h : Nat.ModEq N (i * m) (j * m) := hij
    exact (Nat.ModEq.cancel_right_of_coprime hc h).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hrange : (range N).image r = range N := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn inj).ge
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hN)
  calc
    _ = ∑ k ∈ range N, f (x + (r k : ℝ) / N) := by
      refine sum_congr rfl fun k _ => ?_
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hd : (r k : ℝ) + N * ((k * m / N : ℕ) : ℝ) = (k : ℝ) * m := by
        exact_mod_cast Nat.mod_add_div (k * m) N
      have he : x + (k : ℝ) * (1 + (m : ℝ) / N) =
          x + (r k : ℝ) / N + ((k + k * m / N : ℕ) : ℝ) * 1 := by
        rw [Nat.cast_add]
        field_simp
        linarith only [hd]
      rw [he, hf.nat_mul]
    _ = ∑ k ∈ (range N).image r, f (x + (k : ℝ) / N) := by rw [sum_image inj]
    _ = _ := by rw [hrange]

end P61.PellGrid

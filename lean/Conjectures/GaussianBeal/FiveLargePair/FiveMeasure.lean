import Conjectures.GaussianBeal.FiveLargePair.FiveD

noncomputable section

namespace FiveSharp
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Free (l p n : ℕ) : Prop :=
  ∀ (a b c : GaussianInt), 2 ≤ gN a → 2 ≤ gN b → 2 ≤ gN c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c → a^l+b^p=c^n →
      (a^l).re * (b^p).im - (a^l).im * (b^p).re ≠ 0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma rat_add_i_eq_zero {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : (u : K) + (v : K) * i = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    have hneK : (v : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_eq : i = -((u / v : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK, div_eq_zero_iff]
      left; linear_combination h
    have hq : (u / v) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      have := congrArg (fun z : K => z ^ 2) hi_eq
      rw [hi, neg_sq] at this
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact this.symm
    nlinarith [sq_nonneg (u / v)]
  subst hv
  rw [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (α := K) (by simpa using h), rfl⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma same_line {K : Type*} [Field K] [CharZero K] {i : K} {hi : i ^ 2 = -1}
    {X Y : GaussianInt} {r : ℚ} (h : embG i hi X = (r : K) * embG i hi Y) :
    X.re * Y.im - X.im * Y.re = 0 := by
  rw [embG_apply, embG_apply] at h
  have hh : (((X.re : ℚ) - r * (Y.re : ℚ) : ℚ) : K) +
      (((X.im : ℚ) - r * (Y.im : ℚ) : ℚ) : K) * i = 0 := by
    push_cast
    linear_combination h
  obtain ⟨hr, ht⟩ := rat_add_i_eq_zero hi hh
  have zz : (X.re : ℚ) * Y.im - (X.im : ℚ) * Y.re = 0 := by
    linear_combination (Y.im : ℚ) * hr - (Y.re : ℚ) * ht
  exact_mod_cast zz

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma free_right {A B C : GaussianInt} (he : A + B = C)
    (hf : A.re * B.im - A.im * B.re ≠ 0)
    {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    ¬ ∃ r : ℚ, r < 0 ∧ embG i hi B = (r : K) * embG i hi C := by
  rintro ⟨r, -, h⟩
  have e := same_line h
  rw [← he] at e
  change B.re * (A.im+B.im) - B.im * (A.re+B.re) = 0 at e
  apply hf
  linear_combination -e

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma free_left {A B C : GaussianInt} (he : A + B = C)
    (hf : A.re * B.im - A.im * B.re ≠ 0)
    {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    ¬ ∃ r : ℚ, r < 0 ∧ embG i hi A = (r : K) * embG i hi C := by
  rintro ⟨r, -, h⟩
  have e := same_line h
  rw [← he] at e
  change A.re * (A.im+B.im) - A.im * (A.re+B.re) = 0 at e
  apply hf
  linear_combination e

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Estimate (r s x y U V : ℝ) : Prop :=
  s * log V + r * log U - x * log 2 - y * log 3 ≤
    log 2 / 2 + log (Real.sqrt U + Real.sqrt V) / 6 + log 3 / 4 - 0.3028927

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem measured (a b c : GaussianInt) (l m n : ℕ) (hl : 5 ≤ l) (hm : m = 5 ∨ 11 ≤ m) (hn : 7 ≤ n) (ol : Odd l) (om : Odd m)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ l + b ^ m = c ^ n) (hf : Free l m n) :
    Estimate rB (rC n) (d2 n) (19/110) (↑(gN b ^ m : ℕ)) (↑(gN c ^ n : ℕ)) := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    FiveN.normalize hl ol om heqn
  rw [← hbN, ← hcN]
  have hab'' := hab' hab
  have hac'' := hac' hac
  have hbc'' := hbc' hbc
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have ha0 : a' ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b' ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c' ≠ 0 := gN_pos_iff.mp (by omega)
  have hline := hf a' b' c' ha' hb' hc' hab'' hac'' hbc'' heqn'
  have h := ineq_D hl hm hn ha0 hb0 hc0 hab'' hac'' hbc'' hreg heqn' (free_right heqn' hline)
  unfold Estimate
  rw [gN_pow, gN_pow] at h
  exact h

end FiveSharp

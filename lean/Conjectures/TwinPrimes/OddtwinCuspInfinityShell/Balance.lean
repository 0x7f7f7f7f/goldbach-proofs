import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Returns

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

def depth : Address K → ℕ
  | (s,none) => s
  | (s,some _) => s+1

def Within (A : Profile K R) (L : ℕ) : Prop := ∀ a : Address K, L ≤ depth a → A a = 0

variable {A : Profile K R} {L : ℕ}

lemma Within.mono (h : Within A L) {M : ℕ} (hl : L ≤ M) : Within A M :=
  fun a ha => h a (hl.trans ha)

lemma Within.advance (h : Within A L) : Within (Shell.advance π A) (L+1) := by
  rintro ⟨s,_ | u⟩ hs
  · cases s with
    | zero => simp [depth] at hs
    | succ s =>
      rw [advance_out, h (s,none) (by simp only [depth] at *; omega), map_zero]
  · simp only [depth] at hs
    by_cases hu : u = 0
    · rw [hu, advance_in, incoming]
      exact sum_eq_zero (fun v _ => h _ (by rw [depth]; omega))
    · let v := Units.mk0 u hu
      change Shell.advance π A (s, some (v:K)) = 0
      rw [advance_turn, h (s,none) (by rw [depth]; omega), map_zero]

lemma Within.run (h : Within A L) (n : ℕ) : Within (Shell.run π A n) (L+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [run_succ, ← Nat.add_assoc]
    exact ih.advance π

lemma Within.feed_zero (h : Within A L) {t : ℕ} (ht : L ≤ t) : feed A t = 0 := by
  cases t with
  | zero =>
    rw [feed, source, outward, h (0,none) ht, map_zero, zero_add]
  | succ s =>
    have hh : incoming A s = 0 := sum_eq_zero fun u _ => h _ ht
    rw [feed, source, outward, hh, h (s+1,none) ht, map_zero, map_zero, zero_add]

def tailSum (A : Profile K R) (L t : ℕ) : ℂ :=
  ∑ i ∈ range L, (q K:ℂ)⁻¹ ^ i * feed A (2*i+t)

def Balanced (A : Profile K R) (L : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 1 → tailSum A L t = 0

lemma tail_step (ha : Within A L) (t : ℕ) :
    tailSum A L t = (q K : ℂ)⁻¹ * tailSum A L (t+2) + feed A t := by
  let f : ℕ → ℂ := fun i => (q K:ℂ)⁻¹ ^ i * feed A (2*i+t)
  have hz : f L = 0 := by
    dsimp [f]
    rw [ha.feed_zero (show L ≤ 2*L+t by omega), mul_zero]
  have h := sum_range_succ' f L
  rw [sum_range_succ, hz, add_zero] at h
  change ∑ i ∈ range L, f i = _
  rw [h, tailSum, mul_sum]
  have h0 : f 0 = feed A t := by simp [f]
  rw [h0]
  refine congrArg (· + feed A t) (sum_congr rfl fun i _ => ?_)
  dsimp [f]
  rw [pow_succ', mul_assoc, show 2*(i+1)+t=2*i+(t+2) by omega]

lemma lead_eq (ha : Within A L) (hz : Balanced A L) (t : ℕ) :
    lead π A t = ((q K:ℂ)⁻¹ - 1) * tailSum A L t := by
  induction t using Nat.twoStepInduction with
  | zero =>
    rw [hz 0 (by decide), mul_zero, lead_sum]
    simp
  | one =>
    rw [hz 1 (by decide), mul_zero, lead_sum]
    simp
  | more t h _ =>
    have hn : (q K:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by have := q_gt K; linarith : 0 < q K))
    rw [lead_step, h, tail_step ha t]
    field_simp
    ring

lemma lead_bound (ha : Within A L) (hz : Balanced A L) {B₀ : ℝ} (hb : 0 ≤ B₀)
    (hf : ∀ t, ‖feed A t‖ ≤ B₀) (t : ℕ) : ‖lead π A t‖ ≤ B₀ := by
  have hq := q_ge K
  have hq0 : 0 < q K := by linarith
  have hq1 : (q K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have ht : ‖tailSum A L t‖ ≤ (∑ i ∈ range L, (q K)⁻¹ ^ i) * B₀ := by
    rw [tailSum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact mul_le_mul_of_nonneg_left (hf _) (by positivity)
  have he : ‖(q K : ℂ)⁻¹ - 1‖ = 1 - (q K)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hq1), neg_sub]
  have hg : (1-(q K)⁻¹) * ∑ i ∈ range L, (q K)⁻¹ ^ i ≤ 1 := by
    rw [← neg_sub, neg_mul, mul_geom_sum]
    linarith [show 0 ≤ (q K)⁻¹ ^ L by positivity]
  rw [lead_eq π ha hz t, norm_mul, he]
  refine (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hq1)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hb hg

end Shell

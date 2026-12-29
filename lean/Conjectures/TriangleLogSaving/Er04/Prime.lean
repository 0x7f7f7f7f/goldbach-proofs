import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.TriangleLogSaving.Er04.Basic

/-!
The interval estimate for primes follows from the Chebyshev function by finite
summation by parts. We keep the dependence of the pair weight on the relative
width of the interval, since this width will shrink with the cutoff.
-/

open Finset Real

namespace ER4

private theorem er4_theta_subset (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ x) :
    (∑ p ∈ s, Real.log p) ≤ 3 * x := by
  calc
    (∑ p ∈ s, Real.log p) ≤ Chebyshev.theta x := by
      rw [Chebyshev.theta]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        obtain ⟨hpr, hpx⟩ := hs p hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor hpx⟩, hpr⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
    _ ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx
    _ ≤ 3 * x := mul_le_mul_of_nonneg_right (by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
          linarith) hx

private theorem er4_abel_step {p b A : ℝ} (hp : 0 < p) (hpb : Real.log p ≤ b)
    (hA : A ≤ 3 * p) :
    A / p - A / Real.exp b ≤ 3 * (b - Real.log p) := by
  have hpe := (Real.log_le_iff_le_exp hp).mp hpb
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos b))
  rw [Real.log_div hp.ne' (Real.exp_pos b).ne', Real.log_exp] at hlog
  calc
    A / p - A / Real.exp b = A * (1 / p - 1 / Real.exp b) := by ring
    _ ≤ (3 * p) * (1 / p - 1 / Real.exp b) :=
      mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr (one_div_le_one_div_of_le hp hpe))
    _ = 3 * (1 - p / Real.exp b) := by field_simp
    _ ≤ 3 * (b - Real.log p) := by linarith

-- Subtract the terminal contribution before removing the largest prime.
private theorem er4_abel (s : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (hs : ∀ p ∈ s, p.Prime ∧ a ≤ Real.log p ∧ Real.log p ≤ b) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) - (∑ p ∈ s, Real.log p) / Real.exp b ≤
      3 * (b - a) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty, zero_div, sub_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hab)
  | insert p s hmax ih =>
    obtain ⟨hpp, hap, hpb⟩ := hs p (mem_insert_self p s)
    have hp : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hnot : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hs' : ∀ q ∈ s, q.Prime ∧ (q : ℝ) ≤ p := by
      intro q hq
      exact ⟨(hs q (mem_insert_of_mem hq)).1, by exact_mod_cast (hmax q hq).le⟩
    have lower := ih (Real.log p) hap (by
      intro q hq
      obtain ⟨hqp, hqa, _⟩ := hs q (mem_insert_of_mem hq)
      exact ⟨hqp, hqa, Real.log_le_log (by exact_mod_cast hqp.pos) (hs' q hq).2⟩)
    rw [Real.exp_log hp] at lower
    have upper := er4_theta_subset (insert p s) p hp.le (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hpp, le_rfl⟩
      · exact hs' q hq)
    have step := er4_abel_step hp hpb upper
    rw [sum_insert hnot, add_div] at step
    rw [sum_insert hnot, sum_insert hnot]
    linarith

-- A prime interval of logarithmic width b − a has uniformly bounded weighted mass per unit width.
theorem er4_log_sum (s : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (hs : ∀ p ∈ s, p.Prime ∧ a ≤ Real.log p ∧ Real.log p ≤ b) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) ≤ 3 * (1 + b - a) := by
  have ub := er4_theta_subset s (Real.exp b) (Real.exp_pos b).le (by
    intro p hp
    obtain ⟨hpp, _, hpb⟩ := hs p hp
    exact ⟨hpp, (Real.log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mp hpb⟩)
  have h := (div_le_iff₀ (Real.exp_pos b)).mpr ub
  linarith [er4_abel s a b hab hs]

theorem er4_prime_log {p : ℕ} (h : p.Prime) : (1 : ℝ) ≤ 2 * Real.log p := by
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hlog
  have hp := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ p by exact_mod_cast h.two_le)
  linarith

private theorem er4_pair_logs {T : ℕ} (hT : 0 < (T : ℝ))
    {x : ℕ × ℕ} (hx : x ∈ pairs T) :
    x.1.Prime ∧ x.2.Prime ∧
      Real.log x.1 ≤ Real.log x.2 ∧ Real.log x.2 ≤ Real.log T ∧
      Real.log T ≤ Real.log x.1 + Real.log x.2 := by
  obtain ⟨hbox, hp, hq, hpq, hprod⟩ := mem_filter.mp hx
  have hqT := (mem_Icc.mp (mem_product.mp hbox).2).2
  have hp' : (0 : ℝ) < x.1 := by exact_mod_cast hp.pos
  have hq' : (0 : ℝ) < x.2 := by exact_mod_cast hq.pos
  refine ⟨hp, hq, Real.log_le_log hp' (by exact_mod_cast hpq.le),
    Real.log_le_log hq' (by exact_mod_cast hqT), ?_⟩
  rw [← Real.log_mul hp'.ne' hq'.ne']
  exact Real.log_le_log hT (by exact_mod_cast hprod.le)

-- Each second prime q satisfies 2 log q ≥ log T. The band condition bounds its logarithmic range.
private theorem er4_row {T : ℕ} (hT : 0 < (T : ℝ))
    (s : Finset (ℕ × ℕ)) (hsub : s ⊆ pairs T) (c : ℝ)
    (hband : ∀ x ∈ s, 6 * (1 + Real.log x.1 + Real.log x.2 - Real.log T) ≤ c * Real.log x.1)
    (p : ℕ) (hp : p ∈ s.image Prod.fst) :
    (∑ x ∈ s.filter (fun x => x.1 = p), wt x * Real.log T) ≤
      c * (Real.log p / (p : ℝ)) := by
  let r := s.filter (fun x => x.1 = p)
  let a := Real.log T - Real.log p
  let b := a - 1 + c * Real.log p / 6
  have hrow : ∀ q ∈ r.image Prod.snd,
      q.Prime ∧ a ≤ Real.log q ∧ Real.log q ≤ b := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨hxs, hxp⟩ := mem_filter.mp hx
    obtain ⟨_, hqprime, _, _, hlow⟩ := er4_pair_logs hT (hsub hxs)
    have hu := hband x hxs
    rw [hxp] at hlow hu
    refine ⟨hqprime, ?_, ?_⟩
    · dsimp [a]; linarith
    · dsimp [b, a]; linarith
  obtain ⟨x, hx, hxp⟩ := mem_image.mp hp
  have hrowx := hrow x.2 (mem_image_of_mem Prod.snd (show x ∈ r from
    mem_filter.mpr ⟨hx, hxp⟩))
  have hab := hrowx.2.1.trans hrowx.2.2
  have hp' : (0 : ℝ) < p := by
    rw [← hxp]
    exact_mod_cast (er4_pair_logs hT (hsub hx)).1.pos
  have hi : Set.InjOn Prod.snd (↑r : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq
  change (∑ x ∈ r, wt x * Real.log T) ≤ _
  calc
    _ ≤ ∑ x ∈ r, 2 * (Real.log x.2 / (x.2 : ℝ)) / (p : ℝ) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hys, hyp⟩ := mem_filter.mp hy
      obtain ⟨_, hqprime, hpq, _, hlow⟩ := er4_pair_logs hT (hsub hys)
      have hq' : (0 : ℝ) < y.2 := by exact_mod_cast hqprime.pos
      have hL : Real.log T ≤ 2 * Real.log y.2 := by linarith
      rw [wt, hyp]
      field_simp
      linarith
    _ = 2 * (∑ q ∈ r.image Prod.snd, Real.log q / (q : ℝ)) / (p : ℝ) := by
      rw [sum_image hi, mul_sum, sum_div]
    _ ≤ 2 * (3 * (1 + b - a)) / (p : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (er4_log_sum _ _ _ hab hrow) (by norm_num)) hp'.le
    _ = c * (Real.log p / (p : ℝ)) := by dsimp [b]; ring

-- Summing over the first prime uses the interval estimate a second time.
private theorem er4_band_sum {T : ℕ} (hT : 0 < (T : ℝ))
    (s : Finset (ℕ × ℕ)) (hsub : s ⊆ pairs T) (c z : ℝ) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hfst : ∀ x ∈ s, Real.log x.1 ≤ z)
    (hband : ∀ x ∈ s, 6 * (1 + Real.log x.1 + Real.log x.2 - Real.log T) ≤ c * Real.log x.1) :
    (∑ x ∈ s, wt x) * Real.log T ≤ c * (3 * (1 + z)) := by
  have hlogs : ∀ p ∈ s.image Prod.fst, p.Prime ∧ 0 ≤ Real.log p ∧ Real.log p ≤ z := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    have hpp := (er4_pair_logs hT (hsub hx)).1
    exact ⟨hpp, Real.log_nonneg (by exact_mod_cast hpp.one_lt.le), hfst x hx⟩
  rw [sum_mul, ← sum_fiberwise_of_maps_to
    (show ∀ x ∈ s, x.1 ∈ s.image Prod.fst from
      fun x hx => mem_image_of_mem Prod.fst hx) (fun x => wt x * Real.log T)]
  calc
    _ ≤ ∑ p ∈ s.image Prod.fst, c * (Real.log p / (p : ℝ)) :=
      sum_le_sum (er4_row hT s hsub c hband)
    _ ≤ c * (3 * (1 + z)) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [sub_zero] using er4_log_sum _ _ _ hz hlogs

private theorem er4_small {T : ℕ} (hT : 0 < (T : ℝ))
    (s : Finset (ℕ × ℕ)) (hsub : s ⊆ pairs T) (z : ℝ) (hz : 0 ≤ z)
    (hfst : ∀ x ∈ s, Real.log x.1 ≤ z) :
    (∑ x ∈ s, wt x) * Real.log T ≤ 18 * (3 * (1 + z)) := by
  refine er4_band_sum hT s hsub 18 z (by norm_num) hz hfst ?_
  intro x hx
  obtain ⟨hp, _, _, hqT, _⟩ := er4_pair_logs hT (hsub hx)
  linarith [er4_prime_log hp]

private theorem er4_large {T : ℕ} (hT : 0 < (T : ℝ))
    (s : Finset (ℕ × ℕ)) (hsub : s ⊆ pairs T)
    (δ : ℝ) (hδ : 0 < δ) (hL : 1 ≤ Real.log T)
    (hbig : 1 ≤ δ * δ * Real.log T)
    (hfst : ∀ x ∈ s, δ * Real.log T ≤ Real.log x.1)
    (hnarrow : ∀ x ∈ s, (x.1 : ℝ) * x.2 ≤ (T : ℝ) ^ (1 + δ * δ)) :
    (∑ x ∈ s, wt x) * Real.log T ≤ 12 * δ * (3 * (1 + Real.log T)) := by
  refine er4_band_sum hT s hsub (12 * δ) (Real.log T) (by positivity) (by linarith) ?_ ?_
  · intro x hx
    obtain ⟨_, _, hpq, hqT, _⟩ := er4_pair_logs hT (hsub hx)
    exact hpq.trans hqT
  · intro x hx
    obtain ⟨hp, hq, _, _, _⟩ := er4_pair_logs hT (hsub hx)
    have hp' : (0 : ℝ) < x.1 := by exact_mod_cast hp.pos
    have hq' : (0 : ℝ) < x.2 := by exact_mod_cast hq.pos
    have hu := Real.log_le_log (mul_pos hp' hq') (hnarrow x hx)
    rw [Real.log_mul hp'.ne' hq'.ne', Real.log_rpow hT] at hu
    linarith [mul_le_mul_of_nonneg_left (hfst x hx) hδ.le]

theorem pairs_bounded {T : ℕ} (hT' : 0 < (T : ℝ)) (hL : 1 ≤ Real.log T) :
    (∑ x ∈ pairs T, wt x) ≤ 108 := by
  have hL' : 0 < Real.log T := by linarith
  have hu := er4_small hT' (pairs T) (Finset.Subset.refl _) (Real.log T) hL'.le (by
    intro x hx
    obtain ⟨_, _, hpq, hqT, _⟩ := er4_pair_logs hT' hx
    exact hpq.trans hqT)
  apply le_of_mul_le_mul_right _ hL'
  linarith

theorem pairs_thin {T : ℕ} (hT' : 0 < (T : ℝ)) (hL : 1 ≤ Real.log T)
    (δ : ℝ) (hδ : 0 < δ) (hbig1 : 1 ≤ δ * Real.log T)
    (hbig2 : 1 ≤ δ * δ * Real.log T) :
    (∑ x ∈ (pairs T).filter (fun x => (x.1 : ℝ) * x.2 ≤ (T : ℝ) ^ (1 + δ * δ)), wt x)
      ≤ 180 * δ := by
  have hL' : 0 < Real.log T := by linarith
  let s := (pairs T).filter (fun x => (x.1 : ℝ) * x.2 ≤ (T : ℝ) ^ (1 + δ * δ))
  -- Split at log p = δ log T. Both pieces contribute at most a constant times δ.
  let P := fun x : ℕ × ℕ => Real.log x.1 ≤ δ * Real.log T
  have hsmall := er4_small hT' (s.filter P)
    (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1)
    (δ * Real.log T) (by positivity) (fun _ hx => (mem_filter.mp hx).2)
  have hlarge := er4_large hT' (s.filter (fun x => ¬P x))
    (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1) δ hδ hL hbig2
    (fun _ hx => le_of_not_ge (mem_filter.mp hx).2)
    (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  change (∑ x ∈ s, wt x) ≤ 180 * δ
  rw [← sum_filter_add_sum_filter_not s P wt]
  apply le_of_mul_le_mul_right _ hL'
  linarith [mul_le_mul_of_nonneg_left hL hδ.le]

end ER4

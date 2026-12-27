import Conjectures.Cuts.Refute9d23e16de781e80561548adf.InterpolationBounds
import Mathlib.Analysis.Real.Pi.Bounds

open Finset

namespace P61.Interpolation

theorem grid_second_moment (M : ℕ) :
    ∑ v ∈ range M, ((v : ℝ) - ((M : ℝ) - 1) / 2) ^ 2 =
      ((M : ℝ) ^ 3 - M) / 12 := by
  let p (v : ℕ) : ℝ := ((v : ℝ) - M / 2) ^ 3 / 3 - v / 12
  calc
    _ = ∑ v ∈ range M, (p (v + 1) - p v) := by
      refine sum_congr rfl fun v _ => ?_
      unfold p
      push_cast
      ring
    _ = _ := by
      rw [sum_range_sub]
      unfold p
      push_cast
      ring

private theorem pair_error (y : ℝ) :
    ‖e y + e (-y) - 2‖ ≤ (2 * Real.pi) ^ 2 * y ^ 2 := by
  have he : e (-y) * e y = 1 := by rw [← e_add, neg_add_cancel]; simp [e]
  have hsq : (e y + e (-y) - 2) * e y = (e y - 1) ^ 2 := by
    rw [sub_mul, add_mul, he]
    ring
  have h : ‖e y - 1‖ ≤ 2 * Real.pi * |y| := by
    simpa only [show e 0 = 1 by simp [e], sub_zero] using e_lipschitz y 0
  calc
    ‖e y + e (-y) - 2‖ = ‖(e y + e (-y) - 2) * e y‖ := by rw [norm_mul, norm_e, mul_one]
    _ = ‖e y - 1‖ ^ 2 := by rw [hsq, norm_pow]
    _ ≤ (2 * Real.pi * |y|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = _ := by rw [mul_pow, sq_abs]

theorem norm_grid_div_le_one {M : ℕ} (hM : 0 < M) (x : ℝ) :
    ‖grid M x / M‖ ≤ 1 := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp, one_mul, grid]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

theorem norm_grid_div_sub_one {M : ℕ} (hM : 0 < M) (x : ℝ) :
    ‖grid M x / M - 1‖ ≤ Real.pi ^ 2 / 6 * x ^ 2 := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let f (v : ℕ) : ℝ := x / M * ((v : ℝ) - ((M : ℝ) - 1) / 2)
  have href : ∑ v ∈ range M, e (-(f v)) = grid M x := by
    change _ = ∑ v ∈ range M, e (f v)
    rw [← sum_range_reflect (fun v => e (f v)) M]
    refine sum_congr rfl fun v hv => ?_
    congr 1
    have hv' := mem_range.mp hv
    unfold f
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hpair : 2 * (grid M x - M) =
      ∑ v ∈ range M, (e (f v) + e (-(f v)) - 2) := by
    rw [sum_sub_distrib, sum_add_distrib, href, sum_const, card_range, nsmul_eq_mul]
    change 2 * (grid M x - M) = grid M x + grid M x - M * 2
    ring
  rw [div_sub_one hn, norm_div, Complex.norm_natCast, div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) by norm_num)
  calc
    _ = ‖2 * (grid M x - M)‖ := by rw [norm_mul]; norm_num
    _ ≤ ∑ v ∈ range M, (2 * Real.pi) ^ 2 * (f v) ^ 2 := by
      rw [hpair]
      exact (norm_sum_le _ _).trans (sum_le_sum fun v _ => pair_error (f v))
    _ = (2 * Real.pi) ^ 2 * ((x / M) ^ 2 * (((M : ℝ) ^ 3 - M) / 12)) := by
      unfold f
      simp only [mul_pow (x / M), ← mul_sum, grid_second_moment]
    _ ≤ (2 * Real.pi) ^ 2 * ((x / M) ^ 2 * ((M : ℝ) ^ 3 / 12)) := by
      gcongr
      exact sub_le_self _ hp.le
    _ = _ := by field_simp; ring

end P61.Interpolation

namespace P61.Base

open P61.Interpolation

private theorem sum_layer_diffs (f : ℕ → ℝ) (hf : Antitone f)
    (hp : ∀ k, 0 ≤ f k) (S : Finset ℕ) (n : ℕ) (hn : ∀ ℓ ∈ S, n ≤ ℓ) :
    ∑ ℓ ∈ S, (f ℓ - f (ℓ+1)) ≤ f n := by
  induction S using Finset.strongInductionOn generalizing n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, sum_empty]
      exact hp n
    let k := S.min' hS
    have hk : k ∈ S := min'_mem S hS
    have hnext : ∀ ℓ ∈ S.erase k, k + 1 ≤ ℓ := by
      intro ℓ hℓ
      obtain ⟨hne, hm⟩ := mem_erase.mp hℓ
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (min'_le S ℓ hm) (Ne.symm hne))
    have ht := ih _ (erase_ssubset hk) (k+1) hnext
    rw [← add_sum_erase _ _ hk]
    linarith only [ht, hf (hn k hk)]

private theorem prod_error_le_sum (g : ℕ → ℂ) (S : Finset ℕ)
    (hg : ∀ k ∈ S, ‖g k‖ ≤ 1) :
    ‖(∏ k ∈ S, g k) - 1‖ ≤ ∑ k ∈ S, ‖g k - 1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [prod_insert hk, sum_insert hk]
    have ht := ih (fun ℓ hℓ => hg ℓ (mem_insert_of_mem hℓ))
    rw [show g k * (∏ ℓ ∈ S, g ℓ) - 1 =
      (g k - 1) + g k * ((∏ ℓ ∈ S, g ℓ) - 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg k (mem_insert_self _ _))).trans ht

variable (B : Base)

private theorem div_pow_antitone {x : ℝ} (hx : 0 ≤ x) :
    Antitone (fun ℓ : ℕ => x / B.α ^ ℓ) := by
  intro j k hjk
  exact div_le_div_of_nonneg_left hx (pow_pos B.alpha_pos j)
    (pow_le_pow_right₀ (by linarith [B.alpha_ge]) hjk)

theorem shiftLayerRadius_le (S : Finset ℕ) :
    ∑ ℓ ∈ S, B.q / B.α ^ ℓ / 2 ≤ 4 / 11 := by
  let f (ℓ : ℕ) := (4 / 11 : ℝ) / B.α ^ ℓ
  have hp (k : ℕ) : 0 ≤ f k := div_nonneg (by norm_num) (pow_pos B.alpha_pos _).le
  have hstep (ℓ : ℕ) : B.q / B.α ^ ℓ / 2 ≤ f ℓ - f (ℓ+1) := by
    have ha := B.alpha_pos
    unfold f
    rw [pow_succ]
    field_simp
    nlinarith [B.hq₂, B.alpha_ge]
  refine (sum_le_sum fun ℓ _ => hstep ℓ).trans ?_
  simpa only [f, pow_zero, div_one] using
    sum_layer_diffs f (B.div_pow_antitone (by norm_num)) hp S 0 (fun _ _ => Nat.zero_le _)

theorem shiftFarProd_sub_one_le (M : ℕ → ℕ) (i : ℕ × ℤ) (S : Finset ℕ)
    (hM : ∀ ℓ ∈ S, 0 < M ℓ) (n : ℕ) (hn : ∀ ℓ ∈ S, n ≤ ℓ) :
    ‖(∏ ℓ ∈ S, grid (M ℓ) (B.lam i / B.α ^ ℓ) / M ℓ) - 1‖ ≤
      7 / 4 * (B.mass i / B.α ^ n) ^ 2 := by
  let x (ℓ : ℕ) := B.mass i / B.α ^ ℓ
  let f (ℓ : ℕ) := 7 / 4 * (x ℓ) ^ 2
  have hm : 0 ≤ B.mass i := abs_nonneg _
  have hx (ℓ : ℕ) : 0 ≤ x ℓ := div_nonneg hm (pow_pos B.alpha_pos _).le
  have hf : Antitone f := by
    intro j k hjk
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx k) (B.div_pow_antitone hm hjk) _) (by norm_num)
  have hp (k : ℕ) : 0 ≤ f k := mul_nonneg (by norm_num) (sq_nonneg _)
  have hpi : Real.pi ^ 2 / 6 ≤ 5 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine (prod_error_le_sum _ S (fun ℓ hℓ => norm_grid_div_le_one (hM ℓ hℓ) _)).trans ?_
  refine le_trans (sum_le_sum ?_) (sum_layer_diffs f hf hp S n hn)
  intro ℓ hℓ
  have hstep : (x (ℓ + 1)) ^ 2 ≤ (x ℓ) ^ 2 / 100 := by
    have ha : 100 ≤ B.α ^ 2 := by nlinarith [B.alpha_ge]
    unfold x
    rw [pow_succ B.α ℓ, ← div_div, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) ha
  refine (norm_grid_div_sub_one (hM ℓ hℓ) _).trans ?_
  have he : (B.lam i / B.α ^ ℓ) ^ 2 = (x ℓ) ^ 2 := by
    unfold x mass
    rw [div_pow, div_pow, sq_abs]
  rw [he]
  unfold f
  linarith only [hstep, mul_le_mul_of_nonneg_right hpi (sq_nonneg (x ℓ)), sq_nonneg (x ℓ)]

theorem shiftFarProd_error (M : ℕ → ℕ) (i : ℕ × ℤ) (S : Finset ℕ)
    (hM : ∀ ℓ ∈ S, 0 < M ℓ) (hS : ∀ ℓ ∈ S, 2 * B.mass i ≤ B.α ^ ℓ) :
    ‖(∏ ℓ ∈ S, grid (M ℓ) (B.lam i / B.α ^ ℓ) / M ℓ) - 1‖ ≤ 7 / 16 := by
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, prod_empty, sub_self, norm_zero]
    norm_num
  let k := S.min' hs
  have h : B.mass i / B.α ^ k ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos B.alpha_pos k)]
    linarith [hS k (min'_mem S hs)]
  have hp : 0 ≤ B.mass i / B.α ^ k := div_nonneg (abs_nonneg _) (pow_pos B.alpha_pos _).le
  refine (B.shiftFarProd_sub_one_le M i S hM k (fun ℓ hℓ => min'_le S ℓ hℓ)).trans ?_
  linarith only [pow_le_pow_left₀ hp h 2]

theorem shiftFarProd_lower_two (M : ℕ → ℕ) (i : ℕ × ℤ) (S : Finset ℕ)
    (hM : ∀ ℓ ∈ S, 0 < M ℓ) (hS : ∀ ℓ ∈ S, 2 * B.mass i ≤ B.α ^ ℓ) :
    9 / 16 ≤ ‖∏ ℓ ∈ S, grid (M ℓ) (B.lam i / B.α ^ ℓ) / M ℓ‖ := by
  have h := B.shiftFarProd_error M i S hM hS
  have ht := norm_le_norm_sub_add (1 : ℂ)
    (∏ ℓ ∈ S, grid (M ℓ) (B.lam i / B.α ^ ℓ) / M ℓ)
  rw [norm_one, norm_sub_rev] at ht
  linarith

theorem shiftFarProd_lower {M : ℕ} (hM : 0 < M) (i : ℕ × ℤ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, 8 * B.mass i < B.α ^ ℓ) :
    1 / 2 ≤ ‖∏ ℓ ∈ S, grid M (B.lam i / B.α ^ ℓ) / M‖ := by
  refine le_trans (by norm_num : (1 : ℝ) / 2 ≤ 9 / 16)
    (B.shiftFarProd_lower_two (fun _ => M) i S (fun _ _ => hM) ?_)
  intro ℓ hℓ
  linarith [hS ℓ hℓ, show 0 ≤ B.mass i from abs_nonneg _]

end P61.Base

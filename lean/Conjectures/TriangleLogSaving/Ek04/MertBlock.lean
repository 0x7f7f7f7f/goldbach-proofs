import Conjectures.TriangleLogSaving.Ek04.MertDif

open Finset Real Filter

namespace EK04.Mert

private theorem tail_step : ∀ᶠ n : ℕ in atTop,
    (998/1000)*(log (log (n+1:ℕ)) - log (log n)) ≤ value (n+1) - value n := by
  have hp := Chebyshev.tendsto_theta_div_atTop.eventually
    (eventually_gt_nhds (show (999:ℝ)/1000 < 1 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hp,
    eventually_ge_atTop (1000:ℕ)] with n h hn
  have hn' : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  change 999/1000 < Chebyshev.theta n / n at h
  have ht := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h
  rw [value_step,Nat.cast_add,Nat.cast_one]
  exact comparison hn' ht.le

private theorem bound_bottom {n : ℕ} (hn : 1000 ≤ n) :
    mass (primeBelow n) - 1 ≤ value n := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hx : 1 < (n:ℝ) := by linarith
  have hl := log_pos hx
  have hθ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have ht : Chebyshev.theta n ≤ (n:ℝ)*log n := by
    rw [mul_comm]
    exact hθ.trans (mul_le_mul_of_nonneg_right (log_le_log (by norm_num) h4)
      (Nat.cast_nonneg _))
  unfold value
  apply sub_le_sub_left
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),one_mul]
  exact ht

private theorem bound_top (n : ℕ) : value n ≤ mass (primeBelow n) := by
  unfold value
  apply sub_le_self
  apply mul_nonneg (Chebyshev.theta_nonneg _)
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  · have hl := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast h)
    positivity

theorem lower_interval : ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, a ≤ b →
    (998/1000)*(log (log b)-log (log a)) - 1 ≤
      mass ((Ioc a b).filter Nat.Prime) := by
  obtain ⟨N,hN⟩ := tail_step.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1000:ℕ)] with a hA ha
  intro b hab
  have hstep : (998/1000)*(log (log b)-log (log a)) ≤ value b-value a := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      linarith only [ih,hN b (hA.trans hb)]
  have hsub : primeBelow a ⊆ primeBelow b := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans hab⟩,hp⟩
  have he : (Ioc a b).filter Nat.Prime = primeBelow b \ primeBelow a := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [primeBelow,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨⟨⟨hp.pos,hu⟩,hp⟩,fun h => hl.not_ge h.1.2⟩
    · rintro ⟨⟨⟨hl,hu⟩,hp⟩,h⟩
      exact ⟨⟨lt_of_not_ge (fun h' => h ⟨⟨hl,h'⟩,hp⟩),hu⟩,hp⟩
  have hm : mass ((Ioc a b).filter Nat.Prime) =
      mass (primeBelow b) - mass (primeBelow a) := by
    rw [he,mass,mass,mass,sum_sdiff_eq_sub hsub]
  rw [hm]
  linarith only [hstep,bound_top b,bound_bottom ha]

private theorem log_gap {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    log (log ((2^(n*(2^k)):ℕ):ℝ)) - log (log ((2^n:ℕ):ℝ)) = (k:ℝ)*log 2 := by
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : log ((2^(n*(2^k)):ℕ):ℝ) = log ((2^n:ℕ):ℝ)*(2:ℝ)^k := by
    rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul,Nat.cast_pow]
    ring
  have hx : 0 < log ((2^n:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    positivity
  rw [he,log_mul hx.ne' (by positivity),log_pow]
  ring

theorem span (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    (998/1000)*((k:ℝ)*log 2) - 1 ≤
      mass ((Ioc (2^n) (2^(n*(2^k)))).filter Nat.Prime) := by
  obtain ⟨N,hN⟩ := lower_interval.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop N] with n hn hNn
  have hp (j : ℕ) : j < 2^j := by
    induction j with
    | zero => decide
    | succ j hj => rw [pow_succ]; omega
  have hle : n ≤ n*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  have h := hN (2^n) (hNn.trans (hp n).le) _ (Nat.pow_le_pow_right (by decide) hle)
  rw [log_gap hn k] at h
  exact h

end EK04.Mert

namespace EK04

theorem block_lower : ∀ᶠ n : ℕ in atTop,
    (1382 : ℝ) ≤ mass ((Ioc (2^n) (2^(n*(2^2000)))).filter Nat.Prime) := by
  have h : (1382:ℝ) ≤ (998/1000)*(((2000:ℕ):ℝ)*log 2) - 1 := by
    push_cast
    linarith only [Real.log_two_gt_d9]
  exact (Mert.span 2000).mono fun _ h' => h.trans h'

end EK04

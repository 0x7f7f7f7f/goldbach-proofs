import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EInterpolate

noncomputable section
open Filter Topology
namespace ABEG.Passage
open Series

theorem log_upper {ρ : ℝ} {w : ℕ → ℝ} (hp : 0 < ρ)
    (hw : Tendsto (fun n : ℕ => w n / ρ^(n+1)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, w n ≤ C * ρ^(n+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  obtain ⟨C,hC,hh⟩ := finite_bound (fun n => w (n-1)) hp (N+1)
  refine ⟨max C 2, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with h|h
  · exact (hh (n+1) (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact ((div_lt_iff₀ (pow_pos hp _)).mp (hN n h)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem small_poly {U ρ : ℝ} (hu : 0 < U) (hρ : U < ρ) (F : ℝ) :
    Tendsto (fun n : ℕ => F * ((n : ℝ)^2 * U^n) / ρ^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    ((one_lt_div hu).mpr hρ)).const_mul F
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [div_pow,div_div_eq_mul_div,mul_div_assoc']

theorem peak {S ρ c q : ℝ} {a b : ℕ → ℕ} {mass l w : ℕ → ℝ}
    (hS : 32 < S) (hs : S < ρ) (hc : 1 < c) (hq : 0 < q) (hcq : c*q < ρ)
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ n, (a n : ℝ) ≤ C * S ^ n)
    (hr : Tendsto (fun n : ℕ => w n / ρ^(n+1)) atTop (𝓝 1))
    (hm : ∀ n, 0 ≤ mass n)
    (hl : ∀ n, l (n+1) ≤ ∑ j ∈ Finset.range (n+1),
      (a (n-j) : ℝ) * min ((b (j+1) : ℝ) * q ^ (j+1)) (mass (j+1)))
    (hw : ∀ n, w n ≤ ((n+1 : ℕ) : ℝ) * l (n+1) + ((n+1 : ℕ) : ℝ)^2 * 32^(n+1))
    (hconv : ∀ n, ∑ k ∈ Finset.range n, w k * mass (n-1-k) = (n:ℝ) * mass n) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ c^n ≤ (b k : ℝ) := by
  have hp : 0 < ρ := by linarith
  obtain ⟨C,hC,hlog⟩ := log_upper hp hr
  obtain ⟨U,F,hu,hu',hf,hlow⟩ := convolution (by linarith : 0 < S) hs hc hq hcq ha
    (fun _ h => recurrence_bound hp h hC hm hlog hconv) hm hl
  have he := ((small_poly (show 0 < U by linarith) hu' (F+1)).comp
    (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have he' := hr.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have hfirst := ((tendsto_pow_atTop_atTop_of_one_lt hc).comp
    (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop ((b 0:ℝ)+b 1+b 2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (he'.and hfirst))
  refine eventually_atTop.mpr ⟨N+1, ?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨hsmall,hbig,hstart⟩ := hN n (by omega)
  change (F+1) * (((n+1 : ℕ) : ℝ)^2 * U^(n+1)) / ρ^(n+1) < 1/2 at hsmall
  change 1/2 < w n / ρ^(n+1) at hbig
  change (b 0:ℝ)+b 1+b 2 < c^(n+1) at hstart
  by_contra! hbad
  have ha' : ∀ k ≤ n+1, (b k:ℝ) ≤ c^(n+1) := by
    intro k hk
    by_cases hk' : 3 ≤ k
    · exact (hbad k hk' hk).le
    interval_cases k <;> linarith [show (0:ℝ) ≤ b 0 by positivity,
      show (0:ℝ) ≤ b 1 by positivity,show (0:ℝ) ≤ b 2 by positivity]
  apply (hsmall.trans hbig).not_ge
  refine div_le_div_of_nonneg_right ((hw n).trans ?_) (by positivity)
  have hterm := mul_le_mul_of_nonneg_left (hlow n ha') (Nat.cast_nonneg (α := ℝ) (n+1))
  have hpow := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (hS.trans hu).le (n+1))
    (sq_nonneg ((n+1 : ℕ) : ℝ))
  linarith only [hterm,hpow]

end ABEG.Passage

import Conjectures.GaussianBeal.QuarticSevenHigh.DArch

import Conjectures.GaussianBeal.QuarticSevenHigh.DGlobal

noncomputable section

namespace G347D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)


open GaussDSharp (Charge)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 4000000 in
lemma log_large {c : GaussianInt} (hlarge : 31238 < gN c) :
    104.5 * log 2 < log (↑(gN c ^ 7 : ℕ)) := by
  have p : 31239 ≤ gN c := hlarge
  have h : (2:ℝ)^209 < (↑(gN c ^ 7 : ℕ) : ℝ)^2 := by
    have hh : 2^209 < (gN c ^ 7)^2 := by
      have hpow := Nat.pow_le_pow_left (Nat.pow_le_pow_left p 7) 2
      exact lt_of_lt_of_le (by norm_num) hpow
    exact_mod_cast hh
  have b := log_lt_log (pow_pos (by norm_num : (0:ℝ) < 2) 209) h
  rw [log_pow,log_pow] at b
  push_cast at b ⊢
  linarith only [b]

set_option maxHeartbeats 4000000 in
lemma estimate {a b c : GaussianInt}
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 4 = c ^ 7)
    (hno : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ q : ℚ, embG i hi (c ^ 7) = -3*(q : Qbar)^2 * embG i hi (b ^ 4)) :
    Estimate 0.02484 0.0702175 (-0.036) (9/110) (↑(gN b ^ 4 : ℕ)) (↑(gN c ^ 7 : ℕ)) := by
  have ha0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  have ar : ∀ x y : ℂ,
      ‖x‖ ^ 2 = Real.sqrt (gN (b ^ 4) : ℝ) →
      ‖y‖ ^ 2 = Real.sqrt (gN (c ^ 7) : ℝ) →
      ‖x ^ 2 - y ^ 2‖ = Real.sqrt (gN (a ^ 3) : ℝ) →
      termInfinity (x+y) (x-y) ≤
        log 2 / 2 + log (Real.sqrt (gN (b ^ 4) : ℝ) + Real.sqrt (gN (c ^ 7) : ℝ)) / 6 := by
    intro x y hx hy _
    have hcp : (0 : ℝ) < gN (c ^ 7) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 7 hc0)
    have hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [hx,hy]; positivity
    have hle := termInfinity_parall x y hpos
    rw [hx,hy] at hle
    exact hle
  have h := ineq_D (Or.inl rfl) (Or.inr rfl) rfl ha0 hb0 hc0 hab hac hbc heqn hno ar
  rw [gN_pow,gN_pow] at h
  exact h

set_option maxHeartbeats 4000000 in
private lemma swap_no {a b c : GaussianInt} (heqn : a^3+b^4=c^7)
    (hsmall : log (↑(gN b ^ 4 : ℕ)) + 22*log 2 ≤ log (↑(gN c ^ 7 : ℕ)))
    (hv : (0:ℝ) < ↑(gN c ^ 7 : ℕ))
    (i : Qbar) (hi : i ^ 2 = -1) :
    ¬ ∃ q : ℚ, embG i hi (c ^ 7) = -3*(q : Qbar)^2 * embG i hi (a ^ 3) := by
  rintro ⟨q,hq⟩
  let r : ℚ := -3*q^2
  have hr : (r:ℝ) ≤ 0 := by dsimp [r]; push_cast; nlinarith [sq_nonneg (q:ℝ)]
  have he : embG i hi (c ^ 7) = (r:Qbar) * embG i hi (a ^ 3) := by
    dsimp [r]; push_cast; exact hq
  have hb : embG i hi (b ^ 4) = ((r:Qbar)-1) * embG i hi (a ^ 3) := by
    rw [sub_mul,one_mul,← he,← map_sub,← heqn,add_sub_cancel_left]
  let σ : Qbar →+* ℂ := Classical.ofNonempty
  have n := congrArg (fun z : Qbar => ‖σ z‖) he
  have p := congrArg (fun z : Qbar => ‖σ z‖) hb
  simp only [map_mul,map_sub,map_one,map_ratCast,embG_map,norm_mul,embG_complex_norm,gN_pow] at n p
  have nr : ‖(r:ℂ)‖ = -(r:ℝ) := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hr]
  have pr : ‖(r:ℂ) - (1:ℂ)‖ = -((r:ℝ)-1) := by
    rw [← Complex.ofReal_ratCast,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith only [hr])]
  rw [nr] at n
  rw [pr] at p
  have h : (↑(gN c ^ 7 : ℕ):ℝ) ≤ ↑(gN b ^ 4 : ℕ) := by
    have hh : Real.sqrt (gN c ^ 7 : ℕ) ≤ Real.sqrt (gN b ^ 4 : ℕ) := by
      rw [n,p]
      linarith only [Real.sqrt_nonneg (↑(gN a ^ 3 : ℕ))]
    exact (Real.sqrt_le_sqrt_iff (by positivity)).mp hh
  linarith only [log_le_log hv h,hsmall,log_two_gt_d9]

set_option maxHeartbeats 4000000 in
private lemma left_gap {a b c : GaussianInt}
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hlarge : 31238 < gN c)
    (heqn : a ^ 3 + b ^ 4 = c ^ 7)
    (hsmall : log (↑(gN b ^ 4 : ℕ)) + 22*log 2 ≤ log (↑(gN c ^ 7 : ℕ))) : False := by
  have ha0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  have hpa : 0 < gN a := by omega
  have hpb : 0 < gN b := by omega
  have hpc : 0 < gN c := by omega
  have hu : (0:ℝ) < ↑(gN b ^ 4 : ℕ) := by positivity
  have hv : (0:ℝ) < ↑(gN c ^ 7 : ℕ) := by positivity
  have hp : (0:ℝ) < ↑(gN a ^ 3 : ℕ) := by positivity
  have ar : ∀ x y : ℂ,
      ‖x‖ ^ 2 = Real.sqrt (gN (a ^ 3) : ℝ) →
      ‖y‖ ^ 2 = Real.sqrt (gN (c ^ 7) : ℝ) →
      ‖x ^ 2 - y ^ 2‖ = Real.sqrt (gN (b ^ 4) : ℝ) →
      termInfinity (x+y) (x-y) ≤ log (↑(gN c ^ 7 : ℕ))/12 + log 2/3 + 0.006 +
        0.01718 * (log (↑(gN a ^ 3 : ℕ)) - log (↑(gN c ^ 7 : ℕ)) + log 2) := by
    intro x y hx hy hxy
    rw [gN_pow] at hx hy hxy
    exact skew hu hv hp hsmall hx hy hxy
  have he : b ^ 4 + a ^ 3 = c ^ 7 := by rw [add_comm,heqn]
  have h := ineq_D (Or.inr rfl) (Or.inl rfl) rfl hb0 ha0 hc0 hab.symm hbc hac he
    (swap_no heqn hsmall hv) ar
  rw [gN_pow,gN_pow] at h
  have h' : 0.0702175 * log (↑(gN c ^ 7 : ℕ)) + 0.01718 * log (↑(gN a ^ 3 : ℕ)) -
      (-0.036)*log 2 - (9/110)*log 3 ≤ log (↑(gN c ^ 7 : ℕ))/12 + log 2/3 + 0.006 +
       0.01718 * (log (↑(gN a ^ 3 : ℕ)) - log (↑(gN c ^ 7 : ℕ)) + log 2) +
        log 3 / 4 - 0.3028927 := h
  linarith only [h',log_large hlarge,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxHeartbeats 4000000 in
private lemma limits {U V : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hlarge : 104.5 * log 2 < log V) (hleft : ¬ log U + 22*log 2 ≤ log V)
    (d : Estimate 0.02484 0.0702175 (-0.036) (9/110) U V) :
    log V + 11.3 * log 2 + 0.2*(log V - 104.5 * log 2) < log U := by
  rcases le_total U V with hle | hle
  · by_cases h : log U + 8*log 2 ≤ log V
    · have b := d.far hu hv 4 (by norm_num <;> exact h)
      unfold Charge at b
      linarith only [b,hleft,hlarge,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
    have b := d.uniform hu hle
    unfold Charge at b
    linarith only [b,h,hlarge,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  by_cases f : log V + 10*log 2 ≤ log U
  · have b := d.swap.far hv hu 5 (by norm_num <;> exact f)
    unfold Charge at b
    linarith only [b,hlarge,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  by_cases g : log V + 6*log 2 ≤ log U
  · have b := d.swap.far hv hu 3 (by norm_num <;> exact g)
    unfold Charge at b
    linarith only [b,f,hlarge,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have b := d.swap.uniform hv hle
  unfold Charge at b
  linarith only [b,g,hlarge,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxHeartbeats 4000000 in
theorem strong_gap {a b c : GaussianInt}
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hlarge : 31238 < gN c)
    (heqn : a ^ 3 + b ^ 4 = c ^ 7)
    (hno : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ q : ℚ, embG i hi (c ^ 7) = -3*(q : Qbar)^2 * embG i hi (b ^ 4)) :
    log (↑(gN c ^ 7 : ℕ)) + 11.3 * log 2 + 0.2*(log (↑(gN c ^ 7 : ℕ)) - 104.5 * log 2) <
      log (↑(gN b ^ 4 : ℕ)) := by
  have hpb : 0 < gN b := by omega
  have hpc : 0 < gN c := by omega
  exact limits (by positivity) (by positivity) (log_large hlarge)
    (left_gap ha hb hc hab hac hbc hlarge heqn) (estimate ha hb hc hab hac hbc heqn hno)

theorem gap {a b c : GaussianInt}
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hlarge : 31238 < gN c)
    (heqn : a ^ 3 + b ^ 4 = c ^ 7)
    (hno : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ q : ℚ, embG i hi (c ^ 7) = -3*(q : Qbar)^2 * embG i hi (b ^ 4)) :
    log (↑(gN c ^ 7 : ℕ)) + 11 * log 2 < log (↑(gN b ^ 4 : ℕ)) := by
  linarith only [strong_gap ha hb hc hab hac hbc hlarge heqn hno,log_large hlarge,log_two_gt_d9]

end G347D
end

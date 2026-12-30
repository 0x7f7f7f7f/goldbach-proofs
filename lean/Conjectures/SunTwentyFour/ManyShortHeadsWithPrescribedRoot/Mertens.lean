import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Euler

open Finset
namespace Heads

private lemma mert_diff {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    s * (x+1)^(-s-1) ≤ x^(-s) - (x+1)^(-s) := by
  have hy : 0 < x+1 := by positivity
  have hr : 0 < x/(x+1) := by positivity
  have ha : 1 + s/(x+1) ≤ (x/(x+1))^(-s) := by
    rw [Real.rpow_def_of_pos hr]
    have hl := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos hr) (neg_nonpos.mpr hs.le)
    refine le_trans ?_ (Real.add_one_le_exp _)
    exact le_trans (by field_simp; linarith : 1 + s/(x+1) ≤ (x/(x+1)-1)*(-s)+1)
      (add_le_add_left hl _)
  rw [Real.div_rpow hx.le hy.le] at ha
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hy (-s))).mp ha
  rw [Real.rpow_sub_one hy.ne']
  calc
    _ = (1+s/(x+1)) * (x+1)^(-s) - (x+1)^(-s) := by ring
    _ ≤ _ := sub_le_sub_right hh _

private lemma mert_sum {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Icc 1 n, (j : ℝ)^(-s-1)) ≤ 1 + 1/s := by
  suffices h : s * (∑ j ∈ Icc 1 n, (j : ℝ)^(-s-1)) + (n : ℝ)^(-s) ≤ s + 1 by
    rw [← sub_le_iff_le_add', le_div_iff₀ hs]
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-s)]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ, mul_add]
    linarith [mert_diff (x := n) (by positivity) hs]

private lemma mert_prod (Z : ℕ) {s : ℝ} (hs : 0 < s) :
    (∏ p ∈ Ps Z, (1 + (p : ℝ)^(-s-1))) ≤ 1 + 1/s := by
  let f (j : ℕ) := (j : ℝ)^(-s-1)
  have hm (a b : ℕ) (_ : 0 < a) (_ : 0 < b) (_ : Nat.Coprime a b) :
      f (a*b) = f a * f b := by
    unfold f
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  have he := euler f (by simp [f]) hm (Ps Z) (fun _ hp => primePs hp) (fun _ => 1)
  simp [sum_range_succ, f] at he
  let N := ∏ p ∈ Ps Z, p
  have hn : 0 < N := prod_pos fun _ hp => (primePs hp).pos
  rw [← he]
  refine le_trans ?_ (mert_sum hs hn)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
  exact fun i hi => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,
    Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hi)⟩


private lemma mert_factor {x s : ℝ} (hx : 2 ≤ x) (hs : x^s ≤ 3) :
    1 ≤ (1 - 1/x)^12 * (1 + x^(-s-1))^72 := by
  have hx' : 0 < x := by linarith
  have hx1 : 0 ≤ 1 - 1/x := sub_nonneg.mpr ((div_le_iff₀ hx').mpr (by linarith))
  have hv : 2/x ≤ 6*x^(-s-1) := by
    have hv' := Real.rpow_pos_of_pos hx' s
    rw [Real.rpow_sub_one hx'.ne', Real.rpow_neg hx'.le]
    field_simp
    linarith
  have hu : 1 + 2/x ≤ (1 + x^(-s-1))^6 := by
    refine le_trans (add_le_add_right hv 1) ?_
    have hb : -2 ≤ x^(-s-1) := by linarith [Real.rpow_pos_of_pos hx' (-s-1)]
    simpa only [Nat.cast_ofNat] using one_add_mul_le_pow hb 6
  have ht : 1 ≤ (1 - 1/x) * (1 + x^(-s-1))^6 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hx1)
    field_simp
    nlinarith
  rw [show 72 = 6 * 12 from rfl, pow_mul, ← mul_pow]
  exact one_le_pow₀ ht

theorem mertens (Z : ℕ) (hz : 2 ≤ Z) :
    1 / (1 + Real.log Z)^72 ≤ ∏ p ∈ Ps Z, (1 - 1 / (p:ℝ))^12 := by
  have hZ : 1 < (Z : ℝ) := by exact_mod_cast (show 1 < Z by omega)
  have hl := Real.log_pos hZ
  let s := 1 / Real.log Z
  have hs : 0 < s := by unfold s; positivity
  have hprod := mert_prod Z hs
  rw [show 1/s = Real.log Z by simp [s]] at hprod
  rw [div_le_iff₀ (by positivity)]
  have hn : 0 ≤ ∏ p ∈ Ps Z, (1 - 1 / (p:ℝ))^12 :=
    prod_nonneg fun _ _ => by positivity
  have hp : 0 ≤ ∏ p ∈ Ps Z, (1 + (p:ℝ)^(-s-1)) :=
    prod_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hprod 72) hn)
  rw [← prod_pow, ← prod_mul_distrib]
  apply one_le_prod₀
  intro p h
  have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast (primePs h).two_le
  have hle : (p : ℝ) ≤ Z := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).2
  apply mert_factor h2
  calc
    (p : ℝ)^s ≤ (Z : ℝ)^s := Real.rpow_le_rpow (by positivity) hle hs.le
    _ = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < (Z : ℝ))]
      congr 1
      unfold s
      field_simp
    _ ≤ 3 := Real.exp_one_lt_three.le

end Heads

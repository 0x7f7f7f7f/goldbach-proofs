import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Trunc
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Euler
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Local
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Mertens

open Finset
namespace Heads

private noncomputable def cf (a r n q : ℕ) : ℝ := χ q * ram (poly a r) n q / q

private lemma cf_one (a r n : ℕ) : cf a r n 1 = 1 := by simp [cf, χ_one, ram_one]

private lemma cf_mul (a r n i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hc : Nat.Coprime i j) :
    cf a r n (i*j) = cf a r n i * cf a r n j := by
  unfold cf
  rw [χ_mul, ram_mul _ (root_poly a r) _ _ _ hi hj hc, Nat.cast_mul]
  ring

private lemma cf_two (a r n k : ℕ) : cf a r n (2^(k+1)) = 0 := by
  rw [cf, χ_even (dvd_pow_self _ (by omega)), zero_mul, zero_div]

private lemma cf_floor (a r n Z : ℕ) (hz : 2 ≤ Z) (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    1 / (1 + Real.log Z)^72 ≤ ∑ q ∈ (big Z).divisors, cf a r n q := by
  unfold big
  rw [euler _ (cf_one a r n) (cf_mul a r n) (Ps Z) (fun _ hp => primePs hp)]
  refine le_trans (mertens Z hz) (prod_le_prod₀ (fun _ _ => by positivity) ?_)
  intro p hp
  have h := primePs hp
  by_cases h2 : p = 2
  · subst p
    rw [sum_range_succ']
    simp_rw [cf_two]
    norm_num [cf_one]
  · have h3 : 3 ≤ p := by have := h.two_le; omega
    simpa only [cf, Nat.cast_pow] using (ram_local a r n p h h3 hn).2 (Nat.log p Z)

private lemma cf_abs (a r n p k : ℕ) (hp : p.Prime) (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    |cf a r n (p^(k+1))| ≤ 5 / p := by
  by_cases h2 : p = 2
  · subst p
    rw [cf_two, abs_zero]
    positivity
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  rw [cf, Nat.cast_pow, mul_div_assoc, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_χ _)).trans
    ((ram_local a r n p hp h3 hn).1 _ (by omega))

private lemma cf_log (Z p : ℕ) (hz : 2 ≤ Z) (hp : p.Prime) :
    (Nat.log p Z : ℝ) ≤ 2 * (1 + Real.log Z) := by
  have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hx : 0 < (p : ℝ) := by linarith
  have hlog : 1 / 2 ≤ Real.log p :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) h2)
  have hpow : (p : ℝ)^Nat.log p Z ≤ Z := by
    exact_mod_cast Nat.pow_log_le_self p (show Z ≠ 0 by omega)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Nat.log p Z))]

private lemma cf_scale (Z j : ℕ) (hz : 2 ≤ Z) (hj : j ≤ Z) :
    (j : ℝ)^(1/Real.log Z) ≤ 3 := by
  have hZ : 1 < (Z : ℝ) := by exact_mod_cast (show 1 < Z by omega)
  have hl := Real.log_pos hZ
  refine le_trans (Real.rpow_le_rpow (by positivity) (show (j : ℝ) ≤ Z by exact_mod_cast hj)
    (by positivity : 0 ≤ 1/Real.log Z)) ?_
  rw [Real.rpow_def_of_pos (by linarith : 0 < (Z : ℝ)), mul_one_div, div_self hl.ne']
  exact Real.exp_one_lt_three.le


private lemma cf_bound (a r n Z p : ℕ) (hz : 2 ≤ Z) (hp : p.Prime)
    (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    ∑ i ∈ range (Nat.log p Z + 1),
      |cf a r n (p^i)| * ((p^i : ℕ) : ℝ)^(1/Real.log Z) ≤
      Real.exp (30*(1+Real.log Z) * (p : ℝ)⁻¹) := by
  rw [sum_range_succ', pow_zero, cf_one, abs_one, Nat.cast_one, Real.one_rpow, one_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  apply add_le_add_left
  calc
    _ ≤ ∑ _k ∈ range (Nat.log p Z), 5 / (p : ℝ) * 3 := by
      refine sum_le_sum fun k hk => mul_le_mul (cf_abs a r n p k hp hn)
        (cf_scale Z _ hz ?_) (by positivity) (by positivity)
      exact Nat.pow_le_of_le_log (by omega) (mem_range.mp hk)
    _ = (Nat.log p Z : ℝ) * (5 / p * 3) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 * (1 + Real.log Z)) * (5 / p * 3) :=
      mul_le_mul_of_nonneg_right (cf_log Z p hz hp) (by positivity)
    _ = _ := by ring

private lemma cf_upper (a r n Z : ℕ) (hz : 2 ≤ Z) (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    ∑ q ∈ (big Z).divisors, |cf a r n q| * (q : ℝ)^(1/Real.log Z) ≤
      Real.exp (50*(1+Real.log Z)^2) := by
  let f := fun q : ℕ => |cf a r n q| * (q : ℝ)^(1/Real.log Z)
  have hf (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hc : Nat.Coprime i j) :
      f (i*j) = f i * f j := by
    unfold f
    rw [cf_mul _ _ _ _ _ hi hj hc, abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hZ := Real.log_pos (show 1 < (Z : ℝ) by exact_mod_cast (show 1 < Z by omega))
  have hps : ∑ p ∈ Ps Z, (p : ℝ)⁻¹ ≤ 1 + Real.log Z := by
    refine le_trans ?_ (harmonic_le_one_add_log Z)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    have h := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, h.2⟩
  change ∑ q ∈ (big Z).divisors, f q ≤ _
  unfold big
  rw [euler f (by simp [f, cf_one]) hf (Ps Z) (fun _ hp => primePs hp)]
  calc
    _ ≤ ∏ p ∈ Ps Z, Real.exp (30*(1+Real.log Z) * (p : ℝ)⁻¹) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
        (fun p hp => cf_bound a r n Z p hz (primePs hp) hn)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      refine le_trans (mul_le_mul_of_nonneg_left hps (by positivity : 0 ≤ 30*(1+Real.log Z))) ?_
      nlinarith [sq_nonneg (1 + Real.log Z)]


private lemma cf_trunc (a r n Z B : ℕ) :
    trunc (poly a r) n Z B =
    ∑ q ∈ (big Z).divisors, if q ≤ B then cf a r n q else 0 := by
  rw [trunc, ← sum_filter, ← sum_filter]
  have he : ((Icc 1 B).filter fun q => q ∣ big Z) =
      ((big Z).divisors.filter fun q => q ≤ B) := by
    ext q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    have hb := big_pos Z
    constructor
    · rintro ⟨⟨_,h⟩,hd⟩
      exact ⟨⟨hd,hb.ne'⟩,h⟩
    · rintro ⟨⟨hd,_⟩,h⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hb,h⟩,hd⟩
  rw [he]
  rfl

private lemma cf_tail (a r n Z B : ℕ) (hz : 2 ≤ Z) (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    ((∑ q ∈ (big Z).divisors, cf a r n q) - trunc (poly a r) n Z B) *
        (B:ℝ)^(1/Real.log Z) ≤ Real.exp (50*(1+Real.log Z)^2) := by
  have hZ := Real.log_pos (show 1 < (Z : ℝ) by exact_mod_cast (show 1 < Z by omega))
  rw [cf_trunc, ← sum_sub_distrib, sum_mul]
  refine le_trans (sum_le_sum ?_) (cf_upper a r n Z hz hn)
  intro q _
  split
  · rw [sub_self, zero_mul]
    positivity
  · rename_i h
    rw [sub_zero]
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity)
      (show (B : ℝ) ≤ q by exact_mod_cast le_of_not_ge h) (by positivity))
      (by positivity) (abs_nonneg _)

theorem product_lower (a r n Z B : ℕ) (H : ℝ) (hz : 2 ≤ Z) (hh : 0 < H)
    (h1 : 8*(1+Real.log Z)^72 ≤ H)
    (h2 : H * Real.exp (50*(1+Real.log Z)^2) ≤ (B:ℝ)^(1/Real.log Z))
    (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    4/H ≤ trunc (poly a r) n Z B := by
  have hZ := Real.log_pos (show 1 < (Z : ℝ) by exact_mod_cast (show 1 < Z by omega))
  have hb := lt_of_lt_of_le (mul_pos hh (Real.exp_pos _)) h2
  have hfull : 8/H ≤ ∑ q ∈ (big Z).divisors, cf a r n q := by
    refine le_trans ?_ (cf_floor a r n Z hz hn)
    rw [div_le_div_iff₀ hh (by positivity), one_mul]
    exact h1
  have htail : (∑ q ∈ (big Z).divisors, cf a r n q) - trunc (poly a r) n Z B ≤ 1/H := by
    refine le_trans ((le_div_iff₀ hb).mpr (cf_tail a r n Z B hz hn)) ?_
    rw [div_le_div_iff₀ hb hh, one_mul, mul_comm]
    exact h2
  rw [div_eq_mul_inv] at hfull htail ⊢
  linarith only [hfull, htail, inv_pos.mpr hh]

end Heads

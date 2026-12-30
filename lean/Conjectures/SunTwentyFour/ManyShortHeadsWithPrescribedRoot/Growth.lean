import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Filter
namespace Heads

private theorem log_small (C : ℝ) (m : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (Real.log y)^m ≤ y := by
  filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (C * ((m+1).factorial : ℝ))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with y hy h h0
  have e := Real.pow_div_factorial_le_exp (Real.log y) h0 (m+1)
  rw [Real.exp_log hy] at e
  refine le_trans ?_ e
  rw [le_div_iff₀ (by positivity), pow_succ]
  calc
    _ = (Real.log y)^m * (C * ((m+1).factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg h0 _)

private theorem big_k (X H A : ℕ) (hx : 0 < X) (hh : 1 < H)
    (hceil : (H:ℝ) ≤ Real.log X + 2) (hl : 1 ≤ Real.log H)
    (hs : 8 * ((A:ℝ)+7) * Real.log H ≤ H) :
    let k := Nat.sqrt X / H^(A+5)
    0 < k ∧ (H:ℝ)/4 ≤ Real.log k := by
  intro k
  have hh0 : 0 < H := by omega
  have he : X < (H^(A+5) * (k+1))^2 :=
    Nat.lt_succ_sqrt' X |>.trans_le (Nat.pow_le_pow_left
      (Nat.lt_mul_div_succ (Nat.sqrt X) (pow_pos hh0 (A+5))) 2)
  have he' : (X:ℝ) ≤ ((H:ℝ)^(A+5) * ((k:ℝ)+1))^2 := by exact_mod_cast he.le
  have h := Real.log_le_log (by positivity) he'
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  push_cast at h
  have ha : 0 ≤ (A:ℝ) * Real.log H := mul_nonneg (by positivity) (by linarith)
  have b : (H:ℝ)/4 + 1 ≤ Real.log ((k:ℝ) + 1) := by nlinarith
  have hk : 0 < k := by
    by_contra! hz
    have : k = 0 := Nat.eq_zero_of_le_zero hz
    rw [this,Nat.cast_zero,zero_add,Real.log_one] at b
    linarith [Nat.cast_nonneg (α := ℝ) H]
  refine ⟨hk,?_⟩
  have hle : (k:ℝ) + 1 ≤ 2*k := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have ht := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity)] at ht
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

private theorem analytic (H Z k : ℕ) (hh : 1 < H) (hk : 0 < k)
    (hl : (H:ℝ)/4 ≤ Real.log k) (hz : Real.log H ≤ Real.log Z)
    (hs : 204 * (1 + Real.log Z)^72 ≤ H) :
    8*(1+Real.log Z)^72 ≤ (H:ℝ) ∧
    (H:ℝ)*Real.exp (50*(1+Real.log Z)^2) ≤ (k:ℝ)^(1/Real.log Z) := by
  have hh1 : (1:ℝ) < H := by exact_mod_cast hh
  have hz0 := lt_of_lt_of_le (Real.log_pos hh1) hz
  have h1 : 1 ≤ 1 + Real.log Z := by linarith
  have h2 := pow_le_pow_right₀ h1 (show 1 ≤ 2 by decide)
  rw [pow_one] at h2
  have h3 := pow_le_pow_right₀ h1 (show 3 ≤ 72 by decide)
  constructor
  · linarith only [hs, pow_nonneg (show 0 ≤ 1 + Real.log Z by linarith) 72]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow (by positivity),
      one_div, inv_mul_eq_div, le_div_iff₀ hz0]
    calc
      _ ≤ (51*(1+Real.log Z)^2)*(1+Real.log Z) := by
        apply mul_le_mul _ (by linarith) hz0.le (by positivity)
        linarith only [hz, h2]
      _ = 51*(1+Real.log Z)^3 := by ring
      _ ≤ _ := by linarith only [hl, hs, h3]

private theorem high_log (A : ℕ) : ∀ᶠ y : ℝ in atTop,
    204 * (1 + 10 * (((3*A+30:ℕ):ℝ) * Real.log y))^72 ≤ y := by
  let c : ℝ := 10 * ((3*A+30:ℕ):ℝ)
  filter_upwards [log_small (204*(1+c)^72) 72, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with y hy h
  change 1 ≤ Real.log y at h
  have h0 : 0 ≤ Real.log y := by linarith
  rw [mul_assoc, ← mul_pow] at hy
  apply le_trans _ hy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  dsimp [c]
  linarith

theorem growth (A D : ℕ) : ∀ᶠ X : ℕ in atTop,
    let H := ⌈1 + Real.log (X:ℝ)⌉₊
    let J := H^(A+5)
    let k := Nat.sqrt X / J
    let U := H^(3*A+30)
    let Z := U^10
    2 ≤ Z ∧ 8*(1+Real.log Z)^72 ≤ (H:ℝ) ∧
      (H:ℝ)*Real.exp (50*(1+Real.log Z)^2) ≤ (k:ℝ)^(1/Real.log Z) ∧
      10000000000 * H^(2*D+3) ≤ k := by
  let Y := fun X : ℕ => ⌈1 + Real.log (X:ℝ)⌉₊
  have t : Tendsto (fun X : ℕ => (Y X : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    intro X
    exact le_trans (le_add_of_nonneg_left zero_le_one) (Nat.le_ceil _)
  let M : ℝ := 10000000000
  filter_upwards [eventually_gt_atTop 0, t.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 1),
    t.eventually (log_small (8*((A:ℝ)+7)) 1), t.eventually (high_log A),
    t.eventually (log_small (4*(M+((2*D+3:ℕ):ℝ))) 1)] with X hx hh hl hs hu hd
  intro H J k U Z
  change (1:ℝ) < H at hh
  change 1 ≤ Real.log H at hl
  change 8 * ((A:ℝ)+7) * Real.log H ^ 1 ≤ H at hs
  change 4 * (M+((2*D+3:ℕ):ℝ)) * Real.log H ^ 1 ≤ H at hd
  rw [pow_one] at hs hd
  have hH : 1 < H := by exact_mod_cast hh
  have hceil : (H:ℝ) ≤ Real.log X + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log X by
      exact add_nonneg zero_le_one (Real.log_natCast_nonneg X))
    unfold H
    linarith
  obtain ⟨hk,hk'⟩ := big_k X H A hx hH hceil hl hs
  have hz : H ≤ Z := le_trans (Nat.le_self_pow (show 3*A+30 ≠ 0 by omega) H)
    (Nat.le_self_pow (show 10 ≠ 0 by decide) U)
  have hz' := Real.log_le_log (show (0:ℝ) < H by linarith)
    (show (H:ℝ) ≤ Z by exact_mod_cast hz)
  have ht : 204 * (1 + Real.log Z)^72 ≤ H := by
    unfold Z U
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact hu
  obtain ⟨h1,h2⟩ := analytic H Z k hH hk hk' hz' ht
  refine ⟨hH.trans_le hz, h1, h2, ?_⟩
  have hm : 0 < M := by unfold M; norm_num
  have hpow : M * (H:ℝ)^(2*D+3) ≤ k := by
    apply (Real.log_le_log_iff (mul_pos hm (pow_pos (by linarith) _))
      (by exact_mod_cast hk)).mp
    rw [Real.log_mul hm.ne' (by positivity), Real.log_pow]
    linarith only [hd, hk', Real.log_le_sub_one_of_pos hm,
      mul_le_mul_of_nonneg_left hl hm.le]
  unfold M at hpow
  exact_mod_cast hpow

end Heads

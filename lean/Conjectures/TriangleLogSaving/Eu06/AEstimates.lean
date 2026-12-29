import Conjectures.TriangleLogSaving.Eu06.AGraph
import Conjectures.Goldbach.DivisorCountSubpower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Uniform bounds in the auxiliary prime P. -/
noncomputable section
open Finset EK04 Real Filter
open scoped BigOperators Classical
namespace EU6.Mix

private lemma log_le_linear (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, log Y ≤ c * Y := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_id_atTop.bound hc)] with Y h
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

private lemma modulus_log (Q : ℕ) (hQ : 2 ≤ Q) :
    ∀ᶠ Y : ℕ in atTop, ∀ P : ℕ, 0 < P → P ≤ 200*Y^2000 →
      1 + 296*(Q:ℝ)*(2 + log P) ≤ Y := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
  filter_upwards [eventually_ge_atTop 200,log_le_linear (1/(592*2001*(Q:ℝ))) (by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 + 1184*(Q:ℝ)))]
    with Y hy hl hy'
  intro P hp hp'
  have ht : P ≤ Y^2001 := hp'.trans ((Nat.mul_le_mul_right (Y^2000) hy).trans_eq
    (pow_succ' Y 2000).symm)
  have hlog : log P ≤ 2001 * log Y := by
    have hh := Real.log_le_log (show 0 < (P:ℝ) by exact_mod_cast hp)
      (show (P:ℝ) ≤ (Y:ℝ)^2001 by exact_mod_cast ht)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hl
  linarith only [hl,hy',mul_le_mul_of_nonneg_left hlog hq.le]

private lemma divisor_estimate :
    ∀ᶠ Y : ℕ in atTop, ∀ n ≤ 200*Y^2000,
      (n.divisors.card:ℝ) ≤ (Y:ℝ)^(1/8:ℝ) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.DivisorCountSubpower (1/32016) (by norm_num)
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 200,hlim.eventually_ge_atTop C] with Y hy hcy
  intro n hn
  by_cases hn' : n = 0
  · subst n
    simp only [Nat.divisors_zero, card_empty, Nat.cast_zero]
    positivity
  have ht : n ≤ Y^2001 := hn.trans ((Nat.mul_le_mul_right (Y^2000) hy).trans_eq
    (pow_succ' Y 2000).symm)
  have hy' : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  refine (h n (Nat.pos_of_ne_zero hn')).trans ?_
  have hp : (n:ℝ)^(1/32016:ℝ) ≤ (Y:ℝ)^(1/16:ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ))
      (by exact_mod_cast ht : (n:ℝ) ≤ (Y:ℝ)^2001) (by norm_num : (0:ℝ) ≤ 1/32016)
    rw [← Real.rpow_natCast_mul hy'.le] at hp
    norm_num at hp
    exact hp
  change C ≤ (Y:ℝ)^(1/16:ℝ) at hcy
  refine (mul_le_mul hcy hp (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hy']
  norm_num

variable {Y Q T d P : ℕ}

private lemma fourier_le (hY : 2 ≤ Y) (hQ : 2 ≤ Q) (hq : Q ≤ Y^2000)
    [Fact P.Prime] (hp : 100*Y^2000 < P) (hp' : P ≤ 200*Y^2000)
    (hl : 1 + 296*(Q:ℝ)*(2 + log P) ≤ Y)
    (B : Side Y Q P d T) (i j : Color d) (k : ZMod P) :
    ‖coeff (diff B i j) k‖ ≤ 1/(Y:ℝ) := by
  have hy : 0 < Y := by omega
  have hyr : 0 < (Y:ℝ) := by exact_mod_cast hy
  have hp0 : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  refine (diff_raw hY (by omega) hq hp hp' B i j k).trans ?_
  have ht : (Y:ℝ)^7/P ≤ 1/(Y:ℝ)^2 := by
    rw [div_le_div_iff₀ hp0 (by positivity),one_mul,← pow_add]
    have h := Nat.pow_le_pow_right hy (by decide : 7+2 ≤ 2000)
    exact_mod_cast (h.trans (by omega : Y^2000 ≤ P))
  refine (add_le_add_left ht _).trans ?_
  field_simp
  linarith

private lemma scale_avg (x p s : ℝ) (hx : 0 < x) (hp : 0 ≤ p) (hs : s*x ≤ p)
    (hl : 3 ≤ x^(1/8:ℝ)) :
    p * (s + 2 * x^(1/8:ℝ) * (p * (1/x))) ≤ (p / x^(3/8:ℝ))^2 := by
  let r := x^(1/8:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he : x^(3/8:ℝ) = r^3 := by
    unfold r
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have he' : x = r^8 := by
    unfold r
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [he]
  have ht : s ≤ p/x := (le_div_iff₀ hx).mpr hs
  change 3 ≤ r at hl
  change p * (s + 2 * r * _) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add_left ht _) hp).trans ?_
  rw [he']
  have h : 1 + 2*r ≤ r^2 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg p)]

theorem discrepancy_eventual (Q : ℕ) (hQ : 2 ≤ Q) :
    ∀ᶠ Y : ℕ in atTop, ∀ P : ℕ, ∀ [Fact P.Prime], 100*Y^2000 < P → P ≤ 200*Y^2000 →
    ∀ {d T : ℕ} (A B : Side Y Q P d T) (i j : Color d),
    (𝔼 n, discrepancy A B i j n) ≤ (P:ℝ)/(Y:ℝ)^(3/8:ℝ) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop Q,modulus_log Q hQ,divisor_estimate,
    hlim.eventually_ge_atTop 3] with Y hy hl hd hr
  intro P _ hp hp' d T A B i j
  have hY := hQ.trans hy
  have hy' : 0 < Y := by omega
  have hq := hy.trans (Nat.le_self_pow (by decide : 2000 ≠ 0) Y)
  have hh := avg_sq A B (1/(Y:ℝ)) (by positivity)
    (fourier_le hY hQ hq hp hp' (hl P (by omega) hp') B)
    ((Y:ℝ)^(1/8:ℝ)) (by positivity) (fun n hn => hd n (hn.le.trans hp')) i j
  have hs : (Y:ℝ)^1650*(Y:ℝ) ≤ P := by
    rw [← pow_succ]
    exact_mod_cast (Nat.pow_le_pow_right hy' (by decide : 1650+1 ≤ 2000)).trans
      (by omega : Y^2000 ≤ P)
  exact le_of_sq_le_sq (hh.trans (scale_avg _ _ _ (by positivity) (by positivity) hs hr))
    (by positivity)

private lemma main_ineq {x κ p l : ℝ} (hx : 0 < x) (hκ : 0 < κ)
    (hp : 0 < p) (hl : 0 < l) (hpx : p ≤ 200*x) (ht : l ≤ κ/2*x) :
    2 * ((κ^2/1600)*x/l^2) ≤ (⌊κ*x/l⌋₊:ℝ)^2 / p := by
  have ht' : 2 ≤ κ*x/l := (le_div_iff₀ hl).mpr (by linarith)
  have hf : κ*x/(2*l) ≤ (⌊κ*x/l⌋₊:ℝ) := by
    rw [show κ*x/(2*l) = κ*x/l/2 by ring]
    linarith [Nat.lt_floor_add_one (κ*x/l)]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hf 2) hp.le)
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) hp hpx)
  field_simp
  <;> linarith

theorem main_eventual (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ Y : ℕ in atTop, ∀ P : ℕ, 0 < P → P ≤ 200*Y^2000 →
      2 * ((κ^2/1600)*(Y:ℝ)^2000/(log Y)^2) ≤
        (⌊κ*(Y:ℝ)^2000/log Y⌋₊:ℝ)^2 / P := by
  filter_upwards [eventually_ge_atTop 2, log_le_linear (κ/2) (by positivity)] with Y hy hl
  intro P hp hp'
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hy0 : 0 < (Y:ℝ) := by linarith
  exact main_ineq (by positivity) hκ (by positivity) (Real.log_pos hy') (by exact_mod_cast hp')
    (hl.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_self_pow (by decide : 2000 ≠ 0) Y) (by positivity)))

private lemma cost_ineq {x c k y p l : ℝ} (hx : 0 < x) (hk : 0 < k)
    (hy : 0 < y) (hl : 0 < l) (hpx : p ≤ 200*x)
    (ht : l^2 ≤ c/(80000*k) * y^(1/8:ℝ)) :
    200*y^(1/4:ℝ) * (k * (p/y^(3/8:ℝ) + p/y^(3/8:ℝ))) ≤ c*x/l^2 := by
  have he : y^(3/8:ℝ) = y^(1/4:ℝ) * y^(1/8:ℝ) := by
    rw [← Real.rpow_add hy]
    norm_num
  rw [he]
  have h₁ : 200*y^(1/4:ℝ) *
      (k * (p/(y^(1/4:ℝ)*y^(1/8:ℝ)) + p/(y^(1/4:ℝ)*y^(1/8:ℝ)))) =
      400*k*p/y^(1/8:ℝ) := by
    field_simp
    ring
  rw [h₁]
  refine le_trans (b:=400*k*(200*x)/y^(1/8:ℝ)) (by gcongr) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hx.le]

theorem cost_eventual (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ Y : ℕ in atTop, ∀ P : ℕ, P ≤ 200*Y^2000 →
      200*(Y:ℝ)^(1/4:ℝ) * (k * (P/(Y:ℝ)^(3/8:ℝ) + P/(Y:ℝ)^(3/8:ℝ))) ≤
        c*(Y:ℝ)^2000/(log Y)^2 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/8)).bound
    (show 0 < c/(80000*k) by positivity)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually ht] with Y hy hl
  intro P hp
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hy0 : 0 < (Y:ℝ) := by linarith
  refine cost_ineq (by positivity) hk hy0 (Real.log_pos hy')
    (by exact_mod_cast hp) ?_
  simpa only [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] using hl

end EU6.Mix

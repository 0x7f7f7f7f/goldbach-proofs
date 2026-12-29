import Mathlib
import Conjectures.EdgePublic.TothSparsePinBootstrap
import Conjectures.EdgePublic.TothMeshAndReturnRate
import Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits.DiscreteReturnMaster

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset

section DiscreteReturnBound

/-! ## Section 1: Elementary Exponential & Power Absorption Lemmas -/

/-- Explicit constructive exponential-vs-power absorption:
for any `a > 0, c > 0, ξ > 0, r > 0`, there exists `B ≥ 1` such that
`a * exp (-c * x ^ ξ) ≤ x ^ (-r)` for all `x ≥ B`. -/
private lemma exists_exp_le_rpow {a c ξ r : ℝ} (ha : 0 < a) (hc : 0 < c) (hξ : 0 < ξ) (_hr : 0 < r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → a * Real.exp (-c * x ^ ξ) ≤ x ^ (-r) := by
  let N : ℕ := Nat.ceil ((r + ξ) / ξ) + 1
  have hN_ge : r + ξ ≤ (N : ℝ) * ξ := by
    have h1 : (r + ξ) / ξ ≤ (Nat.ceil ((r + ξ) / ξ) : ℝ) := Nat.le_ceil _
    have h2 : (r + ξ) / ξ ≤ (N : ℝ) := h1.trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hξ).mp h2
  have hN_pos : 0 < N := Nat.succ_pos _
  let M : ℝ := a * (Nat.factorial N : ℝ) / c ^ N
  have hM_pos : 0 < M := by positivity
  let B : ℝ := max 1 ((M + 1) ^ (1 / ξ))
  refine ⟨B, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_M : (M + 1) ^ (1 / ξ) ≤ x := (le_max_right _ _).trans hx
  have hM_le_xξ : M ≤ x ^ ξ := by
    have h1 : (M + 1) ^ ((1 / ξ) * ξ) ≤ x ^ ξ := by
      rw [Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hx_M hξ.le
    rw [one_div_mul_cancel hξ.ne', Real.rpow_one] at h1
    linarith
  set y : ℝ := c * x ^ ξ
  have hy_pos : 0 < y := mul_pos hc (Real.rpow_pos_of_pos hx_pos ξ)
  have hpow_le_exp : y ^ N / (Nat.factorial N : ℝ) ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_pos.le (N + 1)
    have hterm : y ^ N / (Nat.factorial N : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), y ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k => y ^ k / (Nat.factorial k : ℝ))
        (fun k _ => div_nonneg (pow_nonneg hy_pos.le k) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
    exact hterm.trans hsum
  have hexp_neg : Real.exp (-y) ≤ (Nat.factorial N : ℝ) / y ^ N := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos N)]
    have h1 : (Real.exp y)⁻¹ * y ^ N ≤ (Nat.factorial N : ℝ) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
      rw [inv_mul_le_iff₀ (Real.exp_pos y)]
      exact (div_le_iff₀ hfac_pos).mp hpow_le_exp
    simpa [mul_comm] using h1
  have hyN : y ^ N = c ^ N * x ^ ((N : ℝ) * ξ) := by
    dsimp only [y]; rw [mul_pow, ← Real.rpow_natCast (x ^ ξ) N, ← Real.rpow_mul hx_pos.le, mul_comm ξ (N : ℝ)]
  have h1 : a * Real.exp (-y) ≤ M * x ^ (-((N : ℝ) * ξ)) := by
    calc a * Real.exp (-y)
        ≤ a * ((Nat.factorial N : ℝ) / y ^ N) := mul_le_mul_of_nonneg_left hexp_neg ha.le
      _ = M * (x ^ ((N : ℝ) * ξ))⁻¹ := by
          rw [hyN]; dsimp only [M]; field_simp [hc.ne', (Real.rpow_pos_of_pos hx_pos _).ne']
      _ = M * x ^ (-((N : ℝ) * ξ)) := by rw [Real.rpow_neg hx_pos.le]
  have h2 : x ^ (-((N : ℝ) * ξ)) ≤ x ^ (-(r + ξ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h3 : M * x ^ (-(r + ξ)) = (M * x ^ (-ξ)) * x ^ (-r) := by
    rw [show -(r + ξ) = -ξ + -r by ring, Real.rpow_add hx_pos]; ring
  have h4 : M * x ^ (-ξ) ≤ 1 := by
    rw [Real.rpow_neg hx_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hx_pos ξ), one_mul]
    exact hM_le_xξ
  rw [show -c * x ^ ξ = -y by dsimp only [y]; ring]
  calc a * Real.exp (-y) ≤ M * x ^ (-((N : ℝ) * ξ)) := h1
    _ ≤ M * x ^ (-(r + ξ)) := mul_le_mul_of_nonneg_left h2 hM_pos.le
    _ = (M * x ^ (-ξ)) * x ^ (-r) := h3
    _ ≤ 1 * x ^ (-r) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx_pos.le _)
    _ = x ^ (-r) := one_mul _

/-- For `0 ≤ t ≤ 1/100`, `pE = 1 - exp(-t)` satisfies `0 ≤ pE ≤ t ≤ 1/100` and `(99/100) * t ≤ pE`. -/
private lemma exp_prob_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 1 / 100 ∧
    1 - Real.exp (-t) ≤ t ∧ (99 / 100 : ℝ) * t ≤ 1 - Real.exp (-t) := by
  have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hub : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hinv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
  have hlb : (99 / 100 : ℝ) * t ≤ 1 - Real.exp (-t) := by
    have h1 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      have hne : 1 + t ≠ 0 := by linarith
      field_simp [hne]; ring
    have h2 : (99 / 100 : ℝ) * t ≤ t / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  exact ⟨by linarith, hub.trans ht1, hub, hlb⟩

/-- Torus distance equals `u x y` (sup of coord differences) on `[-R, R]^d` when `10 * R < L`. -/
private lemma rhoT_red_eq_sup_natAbs {d L : ℕ} [NeZero L] {R : ℕ} (hL : 10 * R < L)
    {x y : Lat d} (hx : ∀ i : Fin d, |x i| ≤ (R : ℤ)) (hy : ∀ i : Fin d, |y i| ≤ (R : ℤ)) :
    rhoT (red L x) (red L y) = ((Finset.univ.sup (fun i : Fin d => (x i - y i).natAbs) : ℕ) : ℝ) := by
  have hrho_le : rho x y ≤ (2 * R : ℝ) := by
    rw [rho_le_iff (by positivity)]
    intro i
    have h1 : |(x i : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hx i
    have h2 : |(y i : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hy i
    have h3 : |(x i : ℝ) - (y i : ℝ)| ≤ |(x i : ℝ)| + |(y i : ℝ)| := abs_sub _ _
    linarith
  have h2rho : 2 * rho x y < (L : ℝ) := by
    have : (10 * R : ℝ) < (L : ℝ) := by exact_mod_cast hL
    linarith
  rw [rhoT_red_eq_rho_of_two_mul_lt h2rho]
  unfold rho
  rw [Pi.norm_def]
  have hcast : ∀ i : Fin d, ‖(x i : ℝ) - (y i : ℝ)‖₊ = ((x i - y i).natAbs : NNReal) := fun i => by
    apply NNReal.eq
    simp only [coe_nnNorm, Real.norm_eq_abs, NNReal.coe_natCast]
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp_rw [hcast]
  have hsup : (Finset.univ.sup (fun i : Fin d => ((x i - y i).natAbs : NNReal))) =
      ((Finset.univ.sup (fun i : Fin d => (x i - y i).natAbs) : ℕ) : NNReal) := by
    symm
    exact Finset.apply_sup_eq_sup_comp_of_linearOrder (Nat.cast : ℕ → NNReal)
      (fun a b h => Nat.cast_le.mpr h) rfl
  rw [hsup, NNReal.coe_natCast]

private lemma sparse_return_algebra {d mF L K M_sp A_boot : ℕ} [NeZero L]
    {β q' C_A C_sp c_sp ξ_sp c_kp C_flow K_ret C_boot r_val : ℝ}
    (hβ1 : 1 ≤ β) (hL_pos : 0 < (L : ℝ)) (_hK_pos : 0 < (K : ℝ)) (hmF_pos : 1 ≤ mF)
    (hq'0 : 0 < q') (hq'_lb : 1 / (L : ℝ) ≤ q')
    (hCA : 1 ≤ C_A) (hCsp : 0 < C_sp) (hcsp : 0 < c_sp) (hξsp : 0 < ξ_sp)
    (hCflow : 1 ≤ C_flow) (hKret : 0 < K_ret)
    (hCboot_def : K_ret * max (3 + 4 * C_sp * (C_A + 1) ^ d)
      (max (4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100))
        (max (4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100))
          (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100)))) ≤ C_boot)
    (hAb_ge : C_A * β ≤ (A_boot : ℝ)) (hAb_le : (A_boot : ℝ) ≤ (C_A + 1) * β)
    (hK_err_boot : 4 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5))
    (hExp1 : 2 * Real.exp (-c_kp * β ^ (1 : ℝ)) ≤ β ^ (-(4 * (d : ℝ) / 5)))
    (hExp2 : 4 * C_sp * Real.exp (-(c_sp * C_A ^ ξ_sp) * β ^ ξ_sp) ≤ β ^ (-(4 * (d : ℝ) / 5)))
    (hmF_sp : (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100))
    (hM_step : r_val ≤ K_ret *
      ((2 * Real.exp (-c_kp * β) +
          4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
            C_sp * (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
            C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp))) +
        4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) +
        C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) +
        (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q')) :
    r_val ≤ C_boot * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
      β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by
  have hβ_pos : 0 < β := by linarith
  have hL_ge1 : 1 ≤ (L : ℝ) := by
    have : 1 ≤ L := Nat.succ_le_of_lt (by exact_mod_cast hL_pos)
    exact_mod_cast this
  have hδ_boot : 2 * Real.exp (-c_kp * β) +
      4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
        C_sp * (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp)) ≤
      (3 + 4 * C_sp * (C_A + 1) ^ d) * β ^ (-4 * (d : ℝ) / 5) := by
    have h1 : 2 * Real.exp (-c_kp * β) ≤ β ^ (-4 * (d : ℝ) / 5) := by
      rwa [Real.rpow_one, show -(4 * (d : ℝ) / 5) = -4 * (d : ℝ) / 5 by ring] at hExp1
    have h2 : 4 * C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp) ≤ β ^ (-4 * (d : ℝ) / 5) := by
      have hAξ : (C_A * β) ^ ξ_sp ≤ (A_boot : ℝ) ^ ξ_sp :=
        Real.rpow_le_rpow (by positivity) hAb_ge hξsp.le
      have hexp_mono : Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp) ≤
          Real.exp (-(c_sp * C_A ^ ξ_sp) * β ^ ξ_sp) := by
        rw [Real.mul_rpow (by linarith) hβ_pos.le] at hAξ
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [show -(4 * (d : ℝ) / 5) = -4 * (d : ℝ) / 5 by ring] at hExp2
      exact (mul_le_mul_of_nonneg_left hexp_mono (by positivity)).trans hExp2
    have h3 : (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) ≤
        (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by
      have hAd : (A_boot : ℝ) ^ d ≤ ((C_A + 1) * β) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hAb_le d
      rw [mul_pow] at hAd
      have hβp : β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-4 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d),
          ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
        congr 1; push_cast; ring
      calc (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)
          ≤ ((C_A + 1) ^ d * β ^ d) * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) :=
            mul_le_mul_of_nonneg_right hAd (pow_nonneg (Real.rpow_nonneg hβ_pos.le _) _)
        _ = (C_A + 1) ^ d * (β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by ring
        _ = (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [hβp]
    have h3' : 4 * C_sp * ((A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
        4 * C_sp * (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * C_sp); linarith
    linarith
  have hb_boot : 4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) ≤
      4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by
    have h1A : (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) ≤ (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
      calc (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100)
          ≤ ((C_A + 2) * β) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by linarith) hβ_pos.le
    have hadd : β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) = β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    calc 4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)
        ≤ 4 * (M_sp : ℝ) * ((C_A + 2) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1A (by positivity))
            (Real.rpow_nonneg hβ_pos.le _)
      _ = 4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) * (β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) := by ring
      _ = 4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by rw [hadd]
  have hJ_boot : C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) ≤
      4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by
    have hmF_rpos : (0 : ℝ) < (mF : ℝ) := Nat.cast_pos.mpr hmF_pos
    have hA1 : (A_boot : ℝ) ^ ((1 : ℝ) / 100) ≤ (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
      calc (A_boot : ℝ) ^ ((1 : ℝ) / 100)
          ≤ ((C_A + 1) * β) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hAb_le (by norm_num)
        _ = (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by linarith) hβ_pos.le
    have hrew : C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) =
        4 * (M_sp : ℝ) * C_flow * ((A_boot : ℝ) ^ ((1 : ℝ) / 100) / β) := by
      field_simp [hmF_rpos.ne', hβ_pos.ne']
    have hpow_div : β ^ ((1 : ℝ) / 100) / β = β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos]; congr 1; ring
    rw [hrew]
    calc 4 * (M_sp : ℝ) * C_flow * ((A_boot : ℝ) ^ ((1 : ℝ) / 100) / β)
        ≤ 4 * (M_sp : ℝ) * C_flow * ((C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) / β) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA1 hβ_pos.le) (by positivity)
      _ = 4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) * (β ^ ((1 : ℝ) / 100) / β) := by ring
      _ = 4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by rw [hpow_div]
  have hL_boot_term : (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q' ≤
      4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
    have hmF_le : (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1L : (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (1 + (L : ℝ)) ^ ((1 : ℝ) / 100)
            ≤ (2 * (L : ℝ)) ^ ((1 : ℝ) / 100) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) :=
              Real.mul_rpow (by norm_num) hL_pos.le
      calc (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) := hmF_sp
        _ ≤ 4 * (M_sp : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left h1L (by positivity)
        _ = 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by ring
    have hqinv : (q')⁻¹ ≤ (L : ℝ) := by
      rw [one_div] at hq'_lb
      exact (inv_le_comm₀ hq'0 hL_pos).mpr hq'_lb
    have hpow_L : (L : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) =
        (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
      have hL1 : (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      nth_rw 3 [hL1]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
    calc (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q'
        = (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (q')⁻¹ := div_eq_mul_inv _ _
      _ ≤ (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100)) *
            (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hmF_le (Real.rpow_nonneg hL_pos.le (-(d : ℝ)))
          have hnn_rhs : 0 ≤ (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100)) *
              (L : ℝ) ^ (-(d : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (Real.rpow_nonneg hL_pos.le _)) (Real.rpow_nonneg hL_pos.le _)
          exact mul_le_mul h1 hqinv (inv_nonneg.mpr hq'0.le) hnn_rhs
      _ = 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) *
            ((L : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ)) := by ring
      _ = 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by rw [hpow_L]
  set Mmax := max (3 + 4 * C_sp * (C_A + 1) ^ d)
    (max (4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100))
      (max (4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100))
        (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100))))
  have hM1 : 3 + 4 * C_sp * (C_A + 1) ^ d ≤ Mmax := le_max_left _ _
  have hM2 : 4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) ≤ Mmax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ Mmax :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsum_nn : 0 ≤ β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
      β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
    have := Real.rpow_nonneg hβ_pos.le (-4 * (d : ℝ) / 5)
    have := Real.rpow_nonneg hβ_pos.le (-(d : ℝ) / 2 + (1 : ℝ) / 100)
    have := Real.rpow_nonneg hβ_pos.le ((-1 : ℝ) + (1 : ℝ) / 100)
    have := Real.rpow_nonneg hL_pos.le (1 - (d : ℝ) + (1 : ℝ) / 100)
    linarith
  have hinner_le : (2 * Real.exp (-c_kp * β) +
        4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
          C_sp * (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp))) +
      4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) +
      C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) +
      (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q' ≤
      Mmax * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
        β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by
    have t1 := hδ_boot.trans (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hβ_pos.le _))
    have t2 := hb_boot.trans (mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hβ_pos.le _))
    have t3 := hJ_boot.trans (mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hβ_pos.le _))
    have t4 := hL_boot_term.trans (mul_le_mul_of_nonneg_right hM4 (Real.rpow_nonneg hL_pos.le _))
    linarith
  calc r_val
      ≤ K_ret * (Mmax * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100))) :=
        hM_step.trans (mul_le_mul_of_nonneg_left hinner_le hKret.le)
    _ = (K_ret * Mmax) * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by ring
    _ ≤ C_boot * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_right hCboot_def hsum_nn

private lemma mesh_return_algebra {d m L K A_mesh : ℕ} [NeZero L]
    {β q C_mesh_param C_sp c_sp ξ_sp c_kp K_ret J_ub r_val : ℝ}
    (hd : 0 < d) (hβ1 : 1 ≤ β) (hL_pos : 0 < (L : ℝ)) (hm_pos : 1 ≤ m)
    (hq0 : 0 < q) (hq_lb : 1 / (L : ℝ) ≤ q)
    (hCm_ge1 : 1 ≤ C_mesh_param) (h2Kret_le : 2 * K_ret ≤ C_mesh_param)
    (hCsp : 0 < C_sp) (hcsp : 0 < c_sp) (hξsp : 0 < ξ_sp) (hKret : 0 < K_ret)
    (hJub_nn : 0 ≤ J_ub)
    (hAm_ge : C_mesh_param * β ≤ (A_mesh : ℝ)) (hAm_le : (A_mesh : ℝ) ≤ (C_mesh_param + 1) * β)
    (hK_err_mesh : 4 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2))
    (hExp3 : 8 * Real.exp (-c_kp * β ^ (1 : ℝ)) ≤ β ^ (-((d : ℝ) / 2)))
    (hExp4 : 16 * C_sp * Real.exp (-(c_sp * C_mesh_param ^ ξ_sp) * β ^ ξ_sp) ≤ β ^ (-((d : ℝ) / 2)))
    (hβ_base : (16 * C_sp * (C_mesh_param + 1) ^ d) ^ ((10 : ℝ) / (3 * (d : ℝ))) ≤ β)
    (hM_mesh : r_val ≤ K_ret *
      ((2 * Real.exp (-c_kp * β) +
          4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
            C_sp * (A_mesh : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
            C_sp * Real.exp (-c_sp * (A_mesh : ℝ) ^ ξ_sp))) +
        1 * β ^ (-(d : ℝ) / 2) + J_ub / ((m : ℝ) * β) + (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q)) :
    r_val ≤ C_mesh_param * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + (J_ub / (m : ℝ)) / β +
      (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ))) := by
  have hβ_pos : 0 < β := by linarith
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hδ_mesh : 2 * Real.exp (-c_kp * β) +
      4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
        C_sp * (A_mesh : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        C_sp * Real.exp (-c_sp * (A_mesh : ℝ) ^ ξ_sp)) ≤
      β ^ (-(d : ℝ) / 2) := by
    have h1 : 2 * Real.exp (-c_kp * β) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      rw [Real.rpow_one, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring] at hExp3; linarith
    have h2 : 4 * C_sp * Real.exp (-c_sp * (A_mesh : ℝ) ^ ξ_sp) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have hAξ : (C_mesh_param * β) ^ ξ_sp ≤ (A_mesh : ℝ) ^ ξ_sp :=
        Real.rpow_le_rpow (by positivity) hAm_ge hξsp.le
      have hexp_mono : Real.exp (-c_sp * (A_mesh : ℝ) ^ ξ_sp) ≤
          Real.exp (-(c_sp * C_mesh_param ^ ξ_sp) * β ^ ξ_sp) := by
        rw [Real.mul_rpow (by linarith) hβ_pos.le] at hAξ
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring] at hExp4
      have h16 := (mul_le_mul_of_nonneg_left hexp_mono (by positivity : (0 : ℝ) ≤ 16 * C_sp)).trans hExp4
      linarith
    have h3 : 4 * C_sp * (A_mesh : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) ≤
        (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have hAd : (A_mesh : ℝ) ^ d ≤ ((C_mesh_param + 1) * β) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hAm_le d
      rw [mul_pow] at hAd
      have hβp : β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-4 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d),
          ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
        congr 1; push_cast; ring
      have hβ_dec : 16 * C_sp * (C_mesh_param + 1) ^ d * β ^ (-3 * (d : ℝ) / 10) ≤ 1 := by
        have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hpow_ge : 16 * C_sp * (C_mesh_param + 1) ^ d ≤ β ^ (3 * (d : ℝ) / 10) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hβ_base (by positivity : (0 : ℝ) ≤ 3 * (d : ℝ) / 10)
          rw [← Real.rpow_mul (by positivity)] at h1
          have hm : (10 : ℝ) / (3 * (d : ℝ)) * (3 * (d : ℝ) / 10) = 1 := by field_simp [hd_rpos.ne']
          rwa [hm, Real.rpow_one] at h1
        rw [show -3 * (d : ℝ) / 10 = -(3 * (d : ℝ) / 10) by ring, Real.rpow_neg hβ_pos.le,
          mul_inv_le_iff₀ (Real.rpow_pos_of_pos hβ_pos _), one_mul]
        exact hpow_ge
      have hsplit_exp : β ^ (-4 * (d : ℝ) / 5) = β ^ (-3 * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hβ_pos]; congr 1; ring
      calc 4 * C_sp * (A_mesh : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)
          ≤ 4 * C_sp * ((C_mesh_param + 1) ^ d * β ^ d) * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAd (by positivity))
              (pow_nonneg (Real.rpow_nonneg hβ_pos.le _) _)
        _ = 4 * C_sp * (C_mesh_param + 1) ^ d * (β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by ring
        _ = (1 / 4 : ℝ) * (16 * C_sp * (C_mesh_param + 1) ^ d * β ^ (-3 * (d : ℝ) / 10)) * β ^ (-(d : ℝ) / 2) := by
            rw [hβp, hsplit_exp]; ring
        _ ≤ (1 / 4 : ℝ) * 1 * β ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_dec (by norm_num))
              (Real.rpow_nonneg hβ_pos.le _)
        _ = (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by ring
    linarith
  have hL_mesh_term : (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤ (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ)) := by
    have hqinv : q⁻¹ ≤ (L : ℝ) := by
      rw [one_div] at hq_lb
      exact (inv_le_comm₀ hq0 hL_pos).mpr hq_lb
    have hpow_L : (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) = (L : ℝ) ^ (1 - (d : ℝ)) := by
      have hL1 : (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      nth_rw 2 [hL1]; rw [← Real.rpow_add hL_pos]; congr 1; ring
    calc (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q
        = (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * q⁻¹ := div_eq_mul_inv _ _
      _ ≤ (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hqinv (mul_nonneg hm_rpos.le (Real.rpow_nonneg hL_pos.le _))
      _ = (m : ℝ) * ((L : ℝ) ^ (-(d : ℝ)) * (L : ℝ)) := by ring
      _ = (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ)) := by rw [hpow_L]
  have hJrew : J_ub / ((m : ℝ) * β) = (J_ub / (m : ℝ)) / β := by rw [div_div]
  have hr1 : r_val ≤ K_ret * (2 * β ^ (-(d : ℝ) / 2) + (J_ub / (m : ℝ)) / β + (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ))) := by
    rw [one_mul, hJrew] at hM_mesh
    exact hM_mesh.trans (mul_le_mul_of_nonneg_left (by linarith) hKret.le)
  have hJper_nn : 0 ≤ (J_ub / (m : ℝ)) / β := by positivity
  have hLm_nn : 0 ≤ (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ)) :=
    mul_nonneg hm_rpos.le (Real.rpow_nonneg hL_pos.le _)
  have hβ45_nn : 0 ≤ β ^ (-4 * (d : ℝ) / 5) := Real.rpow_nonneg hβ_pos.le _
  have hβd2_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hβ_pos.le _
  calc r_val
      ≤ (2 * K_ret) * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + (J_ub / (m : ℝ)) / β +
          (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ))) :=
        hr1.trans (by nlinarith)
    _ ≤ C_mesh_param * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + (J_ub / (m : ℝ)) / β +
          (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_right h2Kret_le (by linarith)

/-! ## Section 2: Unconditional Sparse Bootstrap (`TothSparsePinBootstrap`) & Mesh Moment Bound (`TothMeshAndReturnRate`) -/

/-- **Main Discrete Mesh Exponential-Moment Bound**:
For every `d ≥ 3`, there exist `b_min ≥ 1` and `c_mesh > 0` such that for all `β ≥ b_min`,
there exist `R₀` and a family of meshes `T_mesh R ⊆ [-R, R]^d` of size `≥ c_mesh * β * R^(d - 2)`
such that for all `R ≥ R₀`, all sufficiently large tori `L > 10 * R`, all `q ∈ [1 / L, 1)`,
and all sufficiently fine time discretizations `K ≥ K₀(d, β, L)`, with `pE = 1 - exp(-β / K)`:
`E_{Cfg d L K}[2^{|torusHits ω (red L '' T_mesh R)|}] ≤ (9 / 8)^{|T_mesh R|}`. -/
theorem discrete_mesh_moment_bound {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ b_min c_mesh : ℝ, 1 ≤ b_min ∧ 0 < c_mesh ∧
      ∀ β : ℝ, b_min ≤ β →
        ∃ (R₀ : ℕ) (T_mesh : ℕ → Finset (Lat d)),
          ∀ R : ℕ, R₀ ≤ R →
            (∀ x ∈ T_mesh R, ∀ i : Fin d, |x i| ≤ (R : ℤ)) ∧
            c_mesh * β * (R : ℝ) ^ (d - 2) ≤ ((T_mesh R).card : ℝ) ∧
            ∃ L₀ : ℕ, ∃ _ : 10 * R < L₀,
              ∀ L : ℕ, (hL : L₀ ≤ L) → ∀ q : ℝ, 1 / (L : ℝ) ≤ q → q < 1 →
                ∃ K₀ : ℕ, 100 ≤ K₀ ∧
                  ∀ K : ℕ, K₀ ≤ K →
                    let _ : NeZero L := ⟨by omega⟩
                    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
                    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                      (2 : ℝ) ^ (torusHits d L K (by omega) ω ((T_mesh R).image (red L))).card) ≤
                      (9 / 8 : ℝ) ^ (T_mesh R).card := by
  have hd : 0 < d := by omega
  obtain ⟨M_sp, C_A, A_min, C_sp, c_sp, ξ_sp, p₀_sp, c_kp, C_flow, K_ret,
      hMmin, hM2d, hCA, hAmin, hCsp, hcsp, hξsp, hp0_pos, hp0_lt, hckp, hCflow, hKret, hMaster⟩ :=
    discrete_return_master_bound d hd3
  -- Constants for `TothSparsePinBootstrap`:
  let C_boot : ℝ := max 1 (K_ret * max (3 + 4 * C_sp * (C_A + 1) ^ d)
    (max (4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100))
      (max (4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100))
        (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100)))))
  have hCboot : 1 ≤ C_boot := le_max_left _ _
  obtain ⟨B_boot, hBboot, hBoot⟩ := Conjectures.EdgePublic.TothSparsePinBootstrap d hd3 C_boot hCboot
  -- Constants for `TothMeshAndReturnRate` (independent of `β`, no `C` ↔ `C^d` circularity!):
  let C_mesh_param : ℝ := max 1 (max C_A (max C_flow (2 * K_ret)))
  have hCmesh_ge1 : 1 ≤ C_mesh_param := le_max_left _ _
  have hCA_le_Cm : C_A ≤ C_mesh_param := (le_max_left _ _).trans (le_max_right _ _)
  have hCflow_le_Cm : C_flow ≤ C_mesh_param := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2Kret_le_Cm : 2 * K_ret ≤ C_mesh_param := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨B_m, b_m, c_m, K_m, hBm, hbm, hcm, _hKm, hMesh⟩ :=
    Conjectures.EdgePublic.TothMeshAndReturnRate d hd3 C_mesh_param hCmesh_ge1
  -- Thresholds on `β` for absorbing all exponential and sub-leading power error terms:
  obtain ⟨B_e1, hBe1, hExp1⟩ := exists_exp_le_rpow (a := 2) (c := c_kp) (ξ := 1) (r := 4 * (d : ℝ) / 5)
    two_pos hckp one_pos (by positivity)
  obtain ⟨B_e2, hBe2, hExp2⟩ := exists_exp_le_rpow (a := 4 * C_sp) (c := c_sp * C_A ^ ξ_sp) (ξ := ξ_sp)
    (r := 4 * (d : ℝ) / 5) (by positivity) (mul_pos hcsp (Real.rpow_pos_of_pos (by linarith) _)) hξsp (by positivity)
  obtain ⟨B_e3, hBe3, hExp3⟩ := exists_exp_le_rpow (a := 8) (c := c_kp) (ξ := 1) (r := (d : ℝ) / 2)
    (by norm_num) hckp one_pos (by positivity)
  obtain ⟨B_e4, hBe4, hExp4⟩ := exists_exp_le_rpow (a := 16 * C_sp) (c := c_sp * C_mesh_param ^ ξ_sp)
    (ξ := ξ_sp) (r := (d : ℝ) / 2) (by positivity)
    (mul_pos hcsp (Real.rpow_pos_of_pos (by linarith) _)) hξsp (by positivity)
  -- Threshold for `p = β^(-9/10) ≤ p₀_sp`:
  let B_p0 : ℝ := max 1 (p₀_sp ^ (-(10 : ℝ) / 9))
  -- Threshold for `4 * C_sp * (C_mesh_param + 1)^d * β^(-4d/5) ≤ (1/4) * β^(-d/2)`:
  let B_pow : ℝ := max 1 ((16 * C_sp * (C_mesh_param + 1) ^ d) ^ ((10 : ℝ) / (3 * (d : ℝ))))
  let b_min : ℝ := max B_boot (max b_m (max A_min (max B_p0 (max B_pow (max B_e1 (max B_e2 (max B_e3 B_e4)))))))
  have hb_min_ge1 : 1 ≤ b_min := le_trans hBboot (le_max_left _ _)
  refine ⟨b_min, c_m, hb_min_ge1, hcm, ?_⟩
  intro β hβ_ge
  have hβ_boot : B_boot ≤ β := (le_max_left _ _).trans hβ_ge
  have hβ_m : b_m ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_ge
  have hβ_Amin : A_min ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge
  have hβ_p0 : B_p0 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ_ge
  have hβ_pow : B_pow ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hβ_ge
  have hβ_e1 : B_e1 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hβ_ge
  have hβ_e2 : B_e2 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hβ_ge
  have hβ_e3 : B_e3 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hβ_ge
  have hβ_e4 : B_e4 ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hβ_ge
  have hβ1 : 1 ≤ β := hb_min_ge1.trans hβ_ge
  have hβ_pos : 0 < β := by linarith
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ p₀_sp := by
    have h1 : p₀_sp ^ (-(10 : ℝ) / 9) ≤ β := (le_max_right _ _).trans hβ_p0
    have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp0_pos _) h1 (by norm_num : -(9 : ℝ) / 10 ≤ 0)
    rw [← Real.rpow_mul hp0_pos.le] at h2
    have hm : (-(10 : ℝ) / 9) * (-(9 : ℝ) / 10) = 1 := by norm_num
    rwa [hm, Real.rpow_one] at h2
  obtain ⟨L₀_boot, hL₀_boot_gt1, hBoot_β⟩ := hBoot β hβ_boot
  obtain ⟨R₀, hMesh_β⟩ := hMesh β hβ_m
  let A_boot : ℕ := Nat.ceil (C_A * β)
  let A_mesh : ℕ := Nat.ceil (C_mesh_param * β)
  let T_mesh : ℕ → Finset (Lat d) := fun R =>
    let h := Nat.ceil (B_m * (((R : ℝ) ^ 2 / β) ^ (1 / (d : ℝ))))
    Finset.univ.image (fun v : Fin d → Fin (2 * (R / h) + 1) =>
      fun i => ((h : ℤ) * (((v i).val : ℤ) - ((R / h : ℕ) : ℤ))))
  refine ⟨R₀, T_mesh, ?_⟩
  intro R hR
  obtain ⟨h12A, h2hR, _hAdR, hm_lb, hT_props, ⟨L₀_mesh, hL₀_mesh_gt, hMesh_L⟩⟩ := hMesh_β R hR
  refine ⟨fun x hx => (hT_props x hx).1, hm_lb, ?_⟩
  let L₀ : ℕ := max L₀_mesh (max (Nat.ceil L₀_boot + 1)
    (max (Nat.ceil (100 * ((A_boot : ℝ) + 1)) + 1) (Nat.ceil (100 * ((A_mesh : ℝ) + 1)) + 1)))
  refine ⟨L₀, lt_of_lt_of_le hL₀_mesh_gt (le_max_left _ _), ?_⟩
  intro L hL q hq_lb hq_lt
  have hL_mesh : L₀_mesh ≤ L := (le_max_left _ _).trans hL
  have hL_10R : 10 * R < L := lt_of_lt_of_le hL₀_mesh_gt hL_mesh
  have hL_boot : L₀_boot ≤ (L : ℝ) := by
    have h1 : Nat.ceil L₀_boot ≤ L := by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL; omega
    exact (Nat.le_ceil L₀_boot).trans (by exact_mod_cast h1)
  have hL_Aboot : 100 * ((A_boot : ℝ) + 1) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (100 * ((A_boot : ℝ) + 1)) ≤ L := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL_Amesh : 100 * ((A_mesh : ℝ) + 1) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (100 * ((A_mesh : ℝ) + 1)) ≤ L := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL_pos_nat : 0 < L := by
    have : (1 : ℝ) < (L : ℝ) := lt_of_lt_of_le hL₀_boot_gt1 hL_boot
    exact_mod_cast (show (0 : ℝ) < (L : ℝ) by linarith)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos_nat
  have hL2 : 2 ≤ L := by
    have : (100 : ℝ) ≤ (L : ℝ) := by linarith [hL_Aboot, Nat.cast_nonneg (α := ℝ) A_boot]
    exact_mod_cast (show (2 : ℝ) ≤ (L : ℝ) by linarith)
  let _ : NeZero L := ⟨hL_pos_nat.ne'⟩
  -- Choose `K₀(d, β, L)` sufficiently large for all discretization error bounds:
  let K₀ : ℕ := max 100 (max (2 * A_boot ^ 2) (max (2 * A_mesh ^ 2)
    (max (Nat.ceil (100 * β) + 1)
      (max (Nat.ceil (202 * (nE d L : ℝ) * β) + 1)
        (max (Nat.ceil (4 * (nE d L : ℝ) * β / (β ^ (-4 * (d : ℝ) / 5))) + 1)
          (Nat.ceil (16 * (nE d L : ℝ) * β / (β ^ (-(d : ℝ) / 2))) + 1))))))
  refine ⟨K₀, le_max_left _ _, ?_⟩
  intro K hK
  let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hK2Ab : 2 * A_boot ^ 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK2Am : 2 * A_mesh ^ 2 ≤ K := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβK_le : β / (K : ℝ) ≤ 1 / 100 := by
    have h1 : 100 * β ≤ (K : ℝ) := by
      have hceil : Nat.ceil (100 * β) ≤ K := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hKpos]; linarith
  have ⟨hp0, hp1, hp_ub, hp_lb⟩ := exp_prob_bounds (div_nonneg hβ_pos.le hKpos.le) hβK_le
  rw [← neg_div] at hp0 hp1 hp_ub hp_lb
  have hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 := by
    have h1 : 202 * (nE d L : ℝ) * β ≤ (K : ℝ) := by
      have hceil : Nat.ceil (202 * (nE d L : ℝ) * β) ≤ K := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : (nE d L : ℝ) * pE ≤ 1 / 202 := by
      have h3 : (nE d L : ℝ) * (β / (K : ℝ)) ≤ 1 / 202 := by
        rw [mul_div_assoc', div_le_iff₀ hKpos]; linarith
      exact (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)).trans h3
    have hnn : 0 ≤ (nE d L : ℝ) * pE := mul_nonneg (Nat.cast_nonneg _) hp0
    have hsq : ((nE d L : ℝ) * pE) ^ 2 ≤ (1 / 202 : ℝ) ^ 2 := pow_le_pow_left₀ hnn h2 2
    calc 404 * (nE d L : ℝ) ^ 2 * pE ^ 2
        = 404 * ((nE d L : ℝ) * pE) ^ 2 := by ring
      _ ≤ 404 * (1 / 202 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hK_err_boot : 4 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5) := by
    have hr_pos : 0 < β ^ (-4 * (d : ℝ) / 5) := Real.rpow_pos_of_pos hβ_pos _
    have h1 : 4 * (nE d L : ℝ) * β / (β ^ (-4 * (d : ℝ) / 5)) ≤ (K : ℝ) := by
      have hceil : Nat.ceil (4 * (nE d L : ℝ) * β / (β ^ (-4 * (d : ℝ) / 5))) ≤ K := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hr_pos] at h1
    rw [mul_div_assoc', div_le_iff₀ hKpos]
    linarith
  have hK_err_mesh : 4 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
    have hr_pos : 0 < β ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
    have h1 : 16 * (nE d L : ℝ) * β / (β ^ (-(d : ℝ) / 2)) ≤ (K : ℝ) := by
      have hceil : Nat.ceil (16 * (nE d L : ℝ) * β / (β ^ (-(d : ℝ) / 2))) ≤ K := by
        have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hr_pos] at h1
    rw [mul_div_assoc', div_le_iff₀ hKpos]
    linarith
  -- **STEP 1: Unconditional Sparse Avoidance Bound via `TothSparsePinBootstrap`**!
  have hSparseUncond : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩ then cfgMass d L K pE q ω else 0) ≤
        (β ^ (-(9 : ℝ) / 10)) ^ F_T.card := by
    let ι := {F : Finset (Tor d L) // F.Nonempty ∧ TorSparse (4 * (M_sp : ℝ)) F}
    have hboot_res := hBoot_β (L : ℝ) hL_boot ι
      (fun i => i.1.card)
      (fun i q' => ∑ ω : Cfg d L K, if i.1 ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩ then cfgMass d L K pE q' ω else 0)
      (fun i q' => returnRate d L K hd pE q' i.1)
      (fun i => ⟨i.2.1.card_pos,
        (avoidSetE_prob_continuous d L K hd (by omega) pE i.1).continuousOn,
        avoidSetE_prob_at_one d L K hd hL2 (by omega) pE i.1 i.2.1⟩)
      (fun q' hq' _ i => by
        have hq'0 : 0 ≤ q' := le_trans (by positivity) hq'.1
        exact ⟨returnRate_nonneg d L K hd hp0 (by linarith) hq'0 hq'.2 i.1,
          avoidSetE_prob_le d L K hd hL2 (by omega) hp0 (by linarith) hq'0 hq'.2 i.1 i.2.1⟩)
      (fun q' hq' hq'lt hSparse_q' i => by
        have hq'0 : 0 < q' := lt_of_lt_of_le (by positivity) hq'.1
        set F := i.1
        set mF := F.card
        have hmF_pos : 1 ≤ mF := i.2.1.card_pos
        let eF : Fin mF ≃ {u : Tor d L // u ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
        let xF : Fin mF → Lat d := fun j => emb (eF j).1
        have hxF_red : ∀ j : Fin mF, red L (xF j) = (eF j).1 := fun j => red_emb (eF j).1
        have hxF_inj : Function.Injective (fun j : Fin mF => red L (xF j)) := by
          intro j1 j2 hEq; dsimp only at hEq; rw [hxF_red, hxF_red] at hEq; exact eF.injective (Subtype.ext hEq)
        have hF_eq : F = Finset.univ.image (fun j : Fin mF => red L (xF j)) := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, hxF_red]
          exact ⟨fun hu => ⟨eF.symm ⟨u, hu⟩, by simp⟩, fun ⟨j, hj⟩ => hj ▸ (eF j).2⟩
        have hAb_ge : C_A * β ≤ (A_boot : ℝ) := Nat.le_ceil _
        have hAb_le : (A_boot : ℝ) ≤ (C_A + 1) * β := by
          have h1 := (Nat.ceil_lt_add_one (mul_nonneg (le_trans zero_le_one hCA) hβ_pos.le)).le
          calc (A_boot : ℝ) ≤ C_A * β + 1 := h1
            _ ≤ C_A * β + β := add_le_add le_rfl hβ1
            _ = (C_A + 1) * β := by ring
        have hAb_Amin : A_min ≤ (A_boot : ℝ) :=
          hβ_Amin.trans ((le_mul_of_one_le_left hβ_pos.le hCA).trans hAb_ge)
        have hM_step := hMaster L K mF (β := β) (pE := pE) (q := q') (p := β ^ (-(9 : ℝ) / 10))
          A_boot F xF hβ1 hmF_pos hAb_Amin hAb_ge hL_Aboot (max_le hK100 hK2Ab)
          hp0 hp1 hp_ub hp_lb hp_small hq'0 hq'lt (Real.rpow_nonneg hβ_pos.le _) hp_le_p0
          hxF_inj hF_eq
          (fun F_T hFT_ne hFT_sp => hSparse_q' ⟨F_T, hFT_ne, hFT_sp⟩)
          (4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100))
          (C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100))
          (by positivity) (by positivity)
          (fun j => i.2.2 (red L (xF j)) (A_boot : ℝ) (Nat.cast_nonneg _))
          (Or.inr ⟨fun z r hr => by
            have hcard_eq : (Finset.univ.filter (fun j : Fin mF => rhoT (red L (xF j)) z ≤ r)).card =
                (F.filter (fun u => rhoT u z ≤ r)).card := by
              refine Finset.card_bij (fun j _ => red L (xF j)) ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_filter] at hj ⊢
                exact ⟨hxF_red j ▸ (eF j).2, hj.2⟩
              · intro j1 _ j2 _ hEq; exact hxF_inj hEq
              · intro u hu; rw [Finset.mem_filter] at hu
                refine ⟨eF.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
                  simp [hxF_red, hu.2]
            rw [hcard_eq]; exact i.2.2 z r hr, le_rfl⟩)
        have hmF_sp : (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) := by
          have hball_all : F.filter (fun w => rhoT w 0 ≤ (L : ℝ)) = F := by
            refine Finset.filter_true_of_mem fun w _ => ?_
            rw [rhoT, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)]
            intro j
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _)
              (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (deltaZ_lt _ _)))))]
            exact (min_le_left _ _).trans (Nat.cast_le.mpr (le_of_lt (deltaZ_lt _ _)))
          have hsp0 := i.2.2 0 (L : ℝ) (Nat.cast_nonneg L)
          rwa [hball_all] at hsp0
        exact sparse_return_algebra hβ1 hL_pos hKpos hmF_pos hq'0 hq'.1
          hCA hCsp hcsp hξsp hCflow hKret (le_max_right _ _)
          hAb_ge hAb_le hK_err_boot (hExp1 β hβ_e1) (hExp2 β hβ_e2) hmF_sp hM_step)
    intro F_T hFT_ne hFT_sp
    have hq_mem : q ∈ Set.Icc (1 / (L : ℝ)) (1 : ℝ) := ⟨hq_lb, hq_lt.le⟩
    have hhalf := hboot_res q hq_mem ⟨F_T, hFT_ne, hFT_sp⟩
    have hle_p : (β ^ (-(9 : ℝ) / 10) / 2) ^ F_T.card ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.rpow_nonneg hβ_pos.le (-(9 : ℝ) / 10)]) _
    exact hhalf.trans hle_p
  -- **STEP 2: Mesh Return-Rate Bound via `TothMeshAndReturnRate` + `moment_torusHits_le`**!
  set T_lat := T_mesh R
  set m := T_lat.card
  have hm_pos : 1 ≤ m := by
    have hR_pos_nat : 0 < R := by omega
    have hR_rpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos_nat
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
    exact_mod_cast this
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let eT : Fin m ≃ {z : Lat d // z ∈ T_lat} := (Fintype.equivFinOfCardEq (Fintype.card_coe T_lat)).symm
  let xM : Fin m → Lat d := fun i => (eT i).1
  have hxM_bd : ∀ i : Fin m, ∀ j : Fin d, |xM i j| ≤ (R : ℤ) := fun i => (hT_props (xM i) (eT i).2).1
  have hxM_dist : ∀ i j : Fin m,
      rhoT (red L (xM i)) (red L (xM j)) =
        ((Finset.univ.sup (fun k : Fin d => (xM i k - xM j k).natAbs) : ℕ) : ℝ) := fun i j =>
    rhoT_red_eq_sup_natAbs hL_10R (hxM_bd i) (hxM_bd j)
  have hxM_inj : Function.Injective (fun i : Fin m => red L (xM i)) := by
    intro i j hEq
    dsimp only at hEq
    have h0 : rhoT (red L (xM i)) (red L (xM j)) = 0 := by rw [hEq, rhoT_self]
    rw [hxM_dist] at h0
    have hsup0 : Finset.univ.sup (fun k : Fin d => (xM i k - xM j k).natAbs) = 0 := by exact_mod_cast h0
    have hxy : xM i = xM j := funext fun k => by
      have hk : (xM i k - xM j k).natAbs ≤ 0 := hsup0 ▸ Finset.le_sup (f := fun k => (xM i k - xM j k).natAbs) (Finset.mem_univ k)
      omega
    exact eT.injective (Subtype.ext hxy)
  set T_tor : Finset (Tor d L) := T_lat.image (red L)
  have hTtor_eq : T_tor = Finset.univ.image (fun i : Fin m => red L (xM i)) := by
    ext u; simp only [T_tor, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨eT.symm ⟨z, hz⟩, congr_arg (red L) (congr_arg Subtype.val (eT.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro ⟨i, rfl⟩; exact ⟨xM i, (eT i).2, rfl⟩
  have hTtor_card : T_tor.card = m := by
    rw [hTtor_eq, Finset.card_image_of_injective _ hxM_inj, Finset.card_univ, Fintype.card_fin]
  have hTtor_ne : T_tor.Nonempty := Finset.card_pos.mp (hTtor_card ▸ hm_pos)
  let h_mesh : ℕ := Nat.ceil (B_m * (((R : ℝ) ^ 2 / β) ^ (1 / (d : ℝ))))
  have hsep_M : ∀ i j : Fin m, i ≠ j → 12 * (A_mesh : ℝ) < rhoT (red L (xM i)) (red L (xM j)) := by
    intro i j hne
    rw [hxM_dist]
    have hxne : xM i ≠ xM j := fun hh => hne (eT.injective (Subtype.ext hh))
    have hge_h : (h_mesh : ℝ) ≤ ((Finset.univ.sup (fun k : Fin d => (xM i k - xM j k).natAbs) : ℕ) : ℝ) :=
      (hT_props (xM i) (eT i).2).2.1 (xM j) (eT j).2 hxne
    have h12_nat : 12 * A_mesh < h_mesh := by
      simpa only [Nat.cast_pow] using h12A
    have h12_lt : (12 * (A_mesh : ℝ)) < (h_mesh : ℝ) := by exact_mod_cast h12_nat
    linarith
  have hBall_1 : ∀ i : Fin m, ((T_tor.filter (fun y => rhoT y (red L (xM i)) ≤ (A_mesh : ℝ))).card : ℝ) ≤ 1 := by
    intro i
    have hsub : T_tor.filter (fun y => rhoT y (red L (xM i)) ≤ (A_mesh : ℝ)) ⊆ {red L (xM i)} := by
      intro y hy
      have hyT := (Finset.mem_filter.mp hy).1
      have hyA := (Finset.mem_filter.mp hy).2
      rw [hTtor_eq] at hyT
      rcases Finset.mem_image.mp hyT with ⟨j, _, rfl⟩
      by_cases hij : j = i
      · subst hij; exact Finset.mem_singleton_self _
      · exfalso
        have hgt := hsep_M j i hij
        have hA0 : (0 : ℝ) ≤ (A_mesh : ℝ) := Nat.cast_nonneg _
        linarith
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  -- Express pair sum in terms of `TothMeshAndReturnRate`'s `S x`:
  let u_fn : Lat d → Lat d → ℝ := fun a b => ((Finset.univ.sup (fun k : Fin d => (a k - b k).natAbs) : ℕ) : ℝ)
  let pair_fn : Lat d → Lat d → ℝ := fun a b =>
    (u_fn a b) ^ (2 - (d : ℝ)) + (A_mesh : ℝ) ^ ((d : ℝ) / 2) * (u_fn a b) ^ (1 - (d : ℝ))
  let S_fn : Lat d → ℝ := fun a => ∑ b ∈ T_lat.erase a, pair_fn a b
  have hpair_sum_eq : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        ((rhoT (red L (xM i)) (red L (xM j))) ^ ((2 : ℝ) - (d : ℝ)) +
          (A_mesh : ℝ) ^ ((d : ℝ) / 2) * (rhoT (red L (xM i)) (red L (xM j))) ^ ((1 : ℝ) - (d : ℝ)))) =
      ∑ a ∈ T_lat, S_fn a := by
    have hinner : ∀ i : Fin m,
        (∑ j ∈ Finset.univ.erase i,
          ((rhoT (red L (xM i)) (red L (xM j))) ^ ((2 : ℝ) - (d : ℝ)) +
            (A_mesh : ℝ) ^ ((d : ℝ) / 2) * (rhoT (red L (xM i)) (red L (xM j))) ^ ((1 : ℝ) - (d : ℝ)))) =
        S_fn (xM i) := fun i => by
      dsimp only [S_fn]
      refine Finset.sum_nbij (fun j => xM j) ?_ ?_ ?_ ?_
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        exact Finset.mem_erase.mpr ⟨fun hh => hne (eT.injective (Subtype.ext hh)), (eT j).2⟩
      · intro j1 _ j2 _ hEq; exact eT.injective (Subtype.ext hEq)
      · intro b hb
        rcases Finset.mem_erase.mp hb with ⟨hbne, hbT⟩
        have hb_eq : xM (eT.symm ⟨b, hbT⟩) = b := congr_arg Subtype.val (eT.apply_symm_apply ⟨b, hbT⟩)
        refine ⟨eT.symm ⟨b, hbT⟩, Finset.mem_erase.mpr ⟨fun hh => hbne ?_, Finset.mem_univ _⟩, hb_eq⟩
        rw [← hb_eq, hh]
      · intro j _; rw [hxM_dist]
    simp_rw [hinner]
    refine Finset.sum_nbij (fun i => xM i) (fun i _ => (eT i).2)
      (fun i1 _ i2 _ hEq => eT.injective (Subtype.ext hEq))
      (fun a ha => ⟨eT.symm ⟨a, ha⟩, Finset.mem_univ _, congr_arg Subtype.val (eT.apply_symm_apply ⟨a, ha⟩)⟩)
      (fun _ _ => rfl)
  set J_ub : ℝ := C_flow * ((m : ℝ) + ∑ a ∈ T_lat, S_fn a)
  have hS_nn : 0 ≤ ∑ a ∈ T_lat, S_fn a :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hAm_ge_Cm : C_mesh_param * β ≤ (A_mesh : ℝ) := Nat.le_ceil _
  have hAm_ge_CA : C_A * β ≤ (A_mesh : ℝ) := (mul_le_mul_of_nonneg_right hCA_le_Cm hβ_pos.le).trans hAm_ge_Cm
  have hAm_le : (A_mesh : ℝ) ≤ (C_mesh_param + 1) * β := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (le_trans zero_le_one hCmesh_ge1) hβ_pos.le)).le
    calc (A_mesh : ℝ) ≤ C_mesh_param * β + 1 := h1
      _ ≤ C_mesh_param * β + β := add_le_add le_rfl hβ1
      _ = (C_mesh_param + 1) * β := by ring
  have hAm_Amin : A_min ≤ (A_mesh : ℝ) :=
    hβ_Amin.trans ((le_mul_of_one_le_left hβ_pos.le hCmesh_ge1).trans hAm_ge_Cm)
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq_lb
  have hJub_nn : 0 ≤ J_ub :=
    mul_nonneg (le_trans zero_le_one hCflow) (add_nonneg (Nat.cast_nonneg m) hS_nn)
  have hM_mesh := hMaster L K m (β := β) (pE := pE) (q := q) (p := β ^ (-(9 : ℝ) / 10))
    A_mesh T_tor xM hβ1 hm_pos hAm_Amin hAm_ge_CA hL_Amesh (max_le hK100 hK2Am)
    hp0 hp1 hp_ub hp_lb hp_small hq0 hq_lt (Real.rpow_nonneg hβ_pos.le _) hp_le_p0
    hxM_inj hTtor_eq hSparseUncond 1 J_ub zero_le_one hJub_nn hBall_1
    (Or.inl ⟨hsep_M, by rw [hpair_sum_eq]⟩)
  set J_per : ℝ := J_ub / (m : ℝ)
  have hJ_per_le : J_per ≤ C_mesh_param * (1 + (∑ a ∈ T_lat, S_fn a) / (m : ℝ)) := by
    have hrew : J_per = C_flow * (1 + (∑ a ∈ T_lat, S_fn a) / (m : ℝ)) := by
      dsimp only [J_per, J_ub]; field_simp [hm_rpos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hCflow_le_Cm (add_nonneg zero_le_one (div_nonneg hS_nn hm_rpos.le))
  have hr_le_Cm : returnRate d L K hd pE q T_tor ≤
      C_mesh_param * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + J_per / β +
        (m : ℝ) * (L : ℝ) ^ (1 - (d : ℝ))) :=
    mesh_return_algebra hd hβ1 hL_pos hm_pos hq0 hq_lb hCmesh_ge1 h2Kret_le_Cm
      hCsp hcsp hξsp hKret hJub_nn hAm_ge_Cm hAm_le hK_err_mesh
      (hExp3 β hβ_e3) (hExp4 β hβ_e4) ((le_max_right _ _).trans hβ_pow) hM_mesh
  have hr_le_18 : returnRate d L K hd pE q T_tor ≤ 1 / 8 :=
    hMesh_L L hL_mesh J_per (returnRate d L K hd pE q T_tor) hJ_per_le hr_le_Cm
  have hmom := moment_torusHits_le d L K hd hL2 hp0 (by linarith) hq0.le hq_lt.le T_tor hTtor_ne
  rw [hTtor_card] at hmom
  have h1r_nn : 0 ≤ 1 + returnRate d L K hd pE q T_tor := by
    linarith [returnRate_nonneg d L K hd hp0 (by linarith) hq0.le hq_lt.le T_tor]
  calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (2 : ℝ) ^ (torusHits d L K hd ω T_tor).card)
      ≤ (1 + returnRate d L K hd pE q T_tor) ^ m := hmom
    _ ≤ (9 / 8 : ℝ) ^ m := pow_le_pow_left₀ h1r_nn (by linarith) m

end DiscreteReturnBound

end TothCapstone

end

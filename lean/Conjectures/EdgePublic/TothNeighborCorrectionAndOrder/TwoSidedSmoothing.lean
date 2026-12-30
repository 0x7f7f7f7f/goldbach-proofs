import Mathlib
import Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.LayeredNetwork
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ExposureKernel
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ExposureSchur
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.DiscreteHeat
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.NashDecay
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ConfinedExit
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.SliceFlows
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.TorusBootstrap
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.DelayedTail
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.RWComparison
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ExposedJumpL1
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ImprovedBootstrap
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.OffDiagSchur
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.TwoSidedMidpoint

/-!
# Master Finite-Torus Two-Point (and Single-Point) Bound

Combines `TwoSidedMidpoint` with `TothDelayedTwoSidedSmoothing` (`WindowSmoothing.main_bound`)
and `ImprovedBootstrap` to produce `finite_torus_two_point_bound`.
-/

namespace TothNCO

open scoped BigOperators Matrix
open Classical

noncomputable section

/-! ## Section 4: Master Finite-Torus Two-Point (and Single-Point) Theorem -/

private lemma pseries_double_sum_le {s : ℝ} (hs : 1 < s) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1),
      ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) ≤
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)) ^ 2 := by
  have hsum_p : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
    have h0 : Summable (fun k : ℕ => (k : ℝ) ^ (-s)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s)) 1).mpr h0
  let S_p : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)
  have hSp_nn : 0 ≤ S_p := tsum_nonneg (fun _ => by positivity)
  have h1 : ∀ M : ℕ, ∑ r ∈ Finset.Icc 1 M, (r : ℝ) ^ (-s) ≤ S_p := by
    intro M
    have hshift : ∑ r ∈ Finset.Icc 1 M, (r : ℝ) ^ (-s) =
        ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
      refine Finset.sum_nbij (fun r => r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r hr; simp only [Finset.mem_Icc] at hr
        have : r - 1 + 1 = r := by omega
        rw [this]
    rw [hshift]
    exact hsum_p.sum_le_tsum (Finset.range M) (fun k _ => by positivity)
  have hprod_ge : ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1),
      ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) ≤
      (∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ (-s)) * (∑ r ∈ Finset.Icc 1 m, (r : ℝ) ^ (-s)) := by
    rw [Finset.sum_mul]
    have hswap : ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1),
        ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) =
        ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ (-s) *
          ∑ r ∈ Finset.Icc 1 (m - i), (r : ℝ) ^ (-s) := by
      have hset : ∀ i ∈ Finset.Icc 1 m,
          ∑ j ∈ (Finset.Icc 1 m).filter (fun j => i ∈ Finset.Icc 1 (j - 1)),
            ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) =
          (i : ℝ) ^ (-s) * ∑ r ∈ Finset.Icc 1 (m - i), (r : ℝ) ^ (-s) := by
        intro i hi; rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun j => j - i) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj hi ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb; dsimp only at h; omega
        · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr hi
          refine ⟨i + r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨hi.1, by omega⟩⟩), by dsimp only; omega⟩
        · intro j _; rfl
      calc ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1),
              ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s))
          = ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m,
              if i ∈ Finset.Icc 1 (j - 1) then (i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s) else 0 := by
            apply Finset.sum_congr rfl; intro j hj
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
        _ = ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m,
              if i ∈ Finset.Icc 1 (j - 1) then (i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s) else 0 :=
            Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc 1 m,
              ∑ j ∈ (Finset.Icc 1 m).filter (fun j => i ∈ Finset.Icc 1 (j - 1)),
                ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) := by
            apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
        _ = _ := Finset.sum_congr rfl hset
    rw [hswap]; apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r _ _; positivity
  refine hprod_ge.trans ?_
  rw [sq]
  exact mul_le_mul (h1 m) (h1 m) (Finset.sum_nonneg (fun _ _ => by positivity)) hSp_nn

private lemma bad_double_sum_le {d : ℕ} (hd3 : 3 ≤ d) {β ξ : ℝ} (hβ1 : 1 ≤ β)
    (hlog2β : 1 ≤ Real.log (2 * β)) (hexp2d : Real.exp (-β ^ ξ) ≤ β ^ (-((2 * d : ℕ) : ℝ))) :
    let s : ℝ := (d : ℝ) / 2
    let n : ℕ := WindowSmoothing.cut d β
    let bad : ℕ → ℝ := fun j => ((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)
    ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1), (bad i + bad (j - i)) ≤
      2 * (4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * WindowSmoothing.scale d β) := by
  intro s n bad
  have hβpos : 0 < β := by linarith
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hn_le := WindowSmoothing.cut_le (d := d) hβ1
  have hbad_k : ∀ k : ℕ, k ≤ 2 * n →
      bad k ≤ (2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2) + β ^ (-(2 * (d : ℝ))) := by
    intro k hk
    have hk2β : (k : ℝ) ≤ 2 * β := by
      have : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk
      linarith only [this, hn_le.2]
    have h1 : ((k : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) ≤ (2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2) := by
      calc ((k : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))
          ≤ ((2 * β) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk2β hβpos.le) d) (by positivity)
        _ = (2 : ℝ) ^ d * (β ^ (2 * (d : ℝ)) * β ^ (-((d : ℝ) ^ 2))) := by
            rw [show 2 * β * β = 2 * β ^ 2 by ring, mul_pow, ← pow_mul, ← Real.rpow_natCast β (2 * d)]
            push_cast; ring
        _ = (2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2) := by
            rw [← Real.rpow_add hβpos, sub_eq_add_neg]
    have h2 : Real.exp (-β ^ ξ) ≤ β ^ (-(2 * (d : ℝ))) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hexp2d
    dsimp only [bad]; linarith only [h1, h2]
  have hcard_bound : ((2 * n : ℕ) : ℝ) ^ 2 *
      ((2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2) + β ^ (-(2 * (d : ℝ)))) ≤
      (4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * WindowSmoothing.scale d β) := by
    have hsc := (WindowSmoothing.scale_bounds hd3 hβ1 hlog2β).1
    have h2n_le_2β : ((2 * n : ℕ) : ℝ) ≤ 2 * β := by push_cast; linarith only [hn_le.2]
    have ht2 : ((2 * n : ℕ) : ℝ) ^ 2 * β ^ (-(2 * (d : ℝ))) ≤ 4 * (β ^ (-s) * WindowSmoothing.scale d β) := by
      calc ((2 * n : ℕ) : ℝ) ^ 2 * β ^ (-(2 * (d : ℝ)))
          ≤ (2 * β) ^ 2 * β ^ (-(2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2n_le_2β 2) (by positivity)
        _ = 4 * (β ^ (2 : ℝ) * β ^ (-(2 * (d : ℝ)))) := by
            rw [mul_pow, ← Real.rpow_natCast β 2]; push_cast; ring
        _ = 4 * β ^ (2 - 2 * (d : ℝ)) := by rw [← Real.rpow_add hβpos, sub_eq_add_neg]
        _ ≤ 4 * β ^ (1 - (d : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)) (by norm_num)
        _ = 4 * (β ^ (-s) * β ^ (1 - s)) := by
            rw [← Real.rpow_add hβpos]; congr 2; dsimp only [s]; ring
        _ ≤ 4 * (β ^ (-s) * WindowSmoothing.scale d β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc (by positivity)) (by norm_num)
    have ht1 : ((2 * n : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2)) ≤
        4 * (2 : ℝ) ^ d * (β ^ (-s) * WindowSmoothing.scale d β) := by
      by_cases hd3eq : d = 3
      · subst hd3eq
        have hn_sqrt : (n : ℝ) ≤ Real.sqrt β := by
          dsimp only [n, WindowSmoothing.cut]; simp; exact Nat.floor_le (Real.sqrt_nonneg β)
        have h2n_sq : ((2 * n : ℕ) : ℝ) ^ 2 ≤ 4 * β := by
          have h1 : ((2 * n : ℕ) : ℝ) ≤ 2 * Real.sqrt β := by push_cast; linarith
          calc ((2 * n : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt β) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
            _ = 4 * β := by rw [mul_pow, Real.sq_sqrt hβpos.le]; ring
        have h3err : β ^ (-s) * WindowSmoothing.scale 3 β = β ^ (-(7 : ℝ) / 4) := by
          dsimp only [s, WindowSmoothing.scale]; simp
          rw [← Real.rpow_add hβpos]; congr 1; norm_num
        rw [h3err]
        calc ((2 * n : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ 3 * β ^ (2 * (3 : ℝ) - (3 : ℝ) ^ 2))
            ≤ (4 * β) * ((2 : ℝ) ^ 3 * β ^ (2 * (3 : ℝ) - (3 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right h2n_sq (by positivity)
          _ = 4 * (2 : ℝ) ^ 3 * (β ^ (1 : ℝ) * β ^ (-(3 : ℝ))) := by
              rw [Real.rpow_one, show (2 * (3 : ℝ) - (3 : ℝ) ^ 2) = -(3 : ℝ) by norm_num]; ring
          _ = 4 * (2 : ℝ) ^ 3 * β ^ (-(2 : ℝ)) := by
              rw [← Real.rpow_add hβpos]; congr 2; norm_num
          _ ≤ 4 * (2 : ℝ) ^ 3 * β ^ (-(7 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)) (by positivity)
      · have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
        have hexp_le : 2 + (2 * (d : ℝ) - (d : ℝ) ^ 2) ≤ 1 - (d : ℝ) := by nlinarith
        calc ((2 * n : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2))
            ≤ (2 * β) ^ 2 * ((2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2n_le_2β 2) (by positivity)
          _ = 4 * (2 : ℝ) ^ d * (β ^ (2 : ℝ) * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2)) := by
              rw [mul_pow, ← Real.rpow_natCast β 2]; push_cast; ring
          _ = 4 * (2 : ℝ) ^ d * β ^ (2 + (2 * (d : ℝ) - (d : ℝ) ^ 2)) := by
              rw [← Real.rpow_add hβpos]
          _ ≤ 4 * (2 : ℝ) ^ d * β ^ (1 - (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hexp_le) (by positivity)
          _ = 4 * (2 : ℝ) ^ d * (β ^ (-s) * β ^ (1 - s)) := by
              rw [← Real.rpow_add hβpos]; congr 2; dsimp only [s]; ring
          _ ≤ 4 * (2 : ℝ) ^ d * (β ^ (-s) * WindowSmoothing.scale d β) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc (by positivity)) (by positivity)
    rw [mul_add]; linarith only [ht1, ht2]
  let M_b : ℝ := (2 : ℝ) ^ d * β ^ (2 * (d : ℝ) - (d : ℝ) ^ 2) + β ^ (-(2 * (d : ℝ)))
  calc ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1), (bad i + bad (j - i))
      ≤ ∑ j ∈ Finset.Icc 1 (2 * n), ∑ _i ∈ Finset.Icc 1 (j - 1), (2 * M_b) := by
        apply Finset.sum_le_sum; intro j hj
        have hj2n : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
        apply Finset.sum_le_sum; intro i hi
        have hij : i ≤ j - 1 := (Finset.mem_Icc.mp hi).2
        have h1 := hbad_k i (by omega)
        have h2 := hbad_k (j - i) (by omega)
        dsimp only [M_b]; linarith only [h1, h2]
    _ ≤ ∑ _j ∈ Finset.Icc 1 (2 * n), (((2 * n : ℕ) : ℝ) * (2 * M_b)) := by
        apply Finset.sum_le_sum; intro j hj
        have hj2n : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have hc : ((j - 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ 2 * n)
        have : j - 1 + 1 - 1 = j - 1 := by omega
        rw [this]; exact mul_le_mul_of_nonneg_right hc (by dsimp only [M_b]; positivity)
    _ = 2 * (((2 * n : ℕ) : ℝ) ^ 2 * M_b) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have : 2 * n + 1 - 1 = 2 * n := by omega
        rw [this]; ring
    _ ≤ 2 * ((4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * WindowSmoothing.scale d β)) :=
        mul_le_mul_of_nonneg_left hcard_bound (by norm_num)
    _ = 2 * (4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * WindowSmoothing.scale d β) := by ring

set_option maxHeartbeats 800000 in
/-- Master finite-torus two-point (and single-point, for `T₀ = {0}, x₀ = y₀ = 0`) comparison theorem:
for `d ≥ 3`, `s = d/2`, `err = WindowSmoothing.scale d β`, `n = WindowSmoothing.cut d β`,
produces `C_tor, B_tor, C₁` independent of `(β, q, L, N, T₀, x₀, y₀)` such that for all `β ≥ B_tor`,
all sufficiently small `q ∈ (0, 1)`, all large even `L`, all large `6 ∣ N`:
1. `returnRate s_l T ≤ C₁ * β^(-s)` for every nonempty `T` with `|T| ≤ 2`, and
2. `|cfgProb (nextPin(redT x₀) = redT y₀) - ∑_{j=1}^{2n} (rwPeriodMat^j) (redT y₀) (redT x₀)| ≤ C_tor * β^(-s) * err`. -/
theorem finite_torus_two_point_bound {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_tor B_tor C₁ : ℝ), 0 < C_tor ∧ 1 < B_tor ∧ 0 < C₁ ∧
      ∀ {β : ℝ}, B_tor ≤ β →
        1 ≤ Real.log (2 * β) ∧
        ∀ {q : ℝ}, 0 < q → q < 1 →
          ∃ L₀ : ℝ, 100 ≤ L₀ ∧
            ∀ {L : ℕ} [NeZero L] (hL : Even L), L₀ ≤ (L : ℝ) →
              ∃ N₀ : ℝ, 8 * (d : ℝ) * β ≤ N₀ ∧
                ∀ {N : ℕ} (hN : 0 < N), 6 ∣ N → N₀ ≤ (N : ℝ) →
                  let hd : 0 < d := by omega
                  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
                  (∀ (s_l : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
                    returnRate hL hd hN β q s_l T ≤ C₁ * β ^ (-(d : ℝ) / 2)) ∧
                  ((2 * (WindowSmoothing.cut d β : ℝ)) ^ 2 * q ≤
                      β ^ (-(d : ℝ) / 2) * WindowSmoothing.scale d β →
                    ∀ (T₀ : Finset (Tor d L)) (_hT₀ : T₀.Nonempty), T₀.card ≤ 2 →
                      ∀ (x₀ y₀ : Fin d → ℤ), redT (L := L) x₀ ∈ T₀ → redT (L := L) y₀ ∈ T₀ →
                        |cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
                            nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω
                              (Sum.inl (s₀, redT x₀)) = Sum.inl (s₀, redT y₀)) -
                          ∑ j ∈ Finset.Icc 1 (2 * WindowSmoothing.cut d β),
                            ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)| ≤
                        C_tor * β ^ (-(d : ℝ) / 2) * WindowSmoothing.scale d β) := by
  obtain ⟨bt, B_reg, C₁, C_loc, C_far, c_far, ξ_far, hBreg, hC₁, hCloc, hCfar, hcfar, hξfar, hRegPkg⟩ :=
    torus_bootstrap_improved hd3
  let hd : 0 < d := bt.hd
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  obtain ⟨A₀_rw, C_rw, hA0rw, hCrw, hRwNash⟩ := rwSegBox_pointwise_nash hd3
  let C_A : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop
  have hCA_all : bt.A₀_all ≤ C_A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCA_rw : A₀_rw ≤ C_A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCA_prop : bt.C_prop ≤ C_A := le_max_right _ _
  have hCA1 : 1 ≤ C_A := bt.hC_prop.trans hCA_prop
  let ξ : ℝ := min (ξ_far / 2) (1 / 2)
  have hξ_pos : 0 < ξ := lt_min (by positivity) (by norm_num)
  have hξ_le_half : ξ ≤ 1 / 2 := min_le_right _ _
  have hξ_le_far : ξ ≤ ξ_far / 2 := min_le_left _ _
  let C_reg : ℝ := max (C_loc * C_A ^ d) C_far
  have hCreg_pos : 0 < C_reg := lt_of_lt_of_le hCfar (le_max_right _ _)
  let C_eb : ℝ := 1 + 11 * (1 + C_reg)
  have hCeb_pos : 0 < C_eb := by positivity
  let K_ts : ℝ := max (2 * C_eb) (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) + 1
  have hKts_pos : 0 < K_ts := by have := bt.fc.hC_dual; positivity
  obtain ⟨C_sm, B_sm, hCsm_pos, hBsm_gt1, hSmooth⟩ :=
    Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing d hd3 K_ts ξ hKts_pos hξ_pos
  obtain ⟨B_exp, hBexp_gt1, hExpDec⟩ := WindowSmoothing.exponential_decay (2 * d) hξ_pos
  -- Polynomial * exponential threshold for `exit_j ≤ exp(-β^ξ)` for all `j ≤ 2 * β`:
  have hExitThresh : ∃ B_ex : ℝ, 1 ≤ B_ex ∧ ∀ {β : ℝ}, B_ex ≤ β →
      (2 * β) * (5 * C_A * β ^ 2) ^ d * Real.exp (-bt.c_prop * β) ≤ Real.exp (-β ^ ξ) := by
    have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * d + 1 : ℕ) : ℝ) (bt.c_prop / 2)
      (by have := bt.hc_prop; positivity)
    obtain ⟨B1, hB1⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (5 * C_A) ^ d))))
    let B2 : ℝ := max B1 (max 1 ((2 / bt.c_prop) ^ 2 + 1))
    refine ⟨B2, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
    intro β hβ
    have hβ1 : 1 ≤ β := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ
    have hβpos : 0 < β := by linarith
    have hβ_B1 : B1 ≤ β := (le_max_left _ _).trans hβ
    have h1 := (hB1 β hβ_B1).le
    have hpoly : (2 * β) * (5 * C_A * β ^ 2) ^ d =
        (2 * (5 * C_A) ^ d) * β ^ ((2 * d + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, mul_pow, ← pow_mul]
      ring
    have hpart1 : (2 * β) * (5 * C_A * β ^ 2) ^ d * Real.exp (-(bt.c_prop / 2) * β) ≤ 1 := by
      rw [hpoly, mul_assoc]
      have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (5 * C_A) ^ d)).mp h1
      linarith only [hdiv]
    have hpart2 : Real.exp (-(bt.c_prop / 2) * β) ≤ Real.exp (-β ^ ξ) := by
      apply Real.exp_le_exp.mpr
      have hB2_c : (2 / bt.c_prop) ^ 2 ≤ β := by
        have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ; linarith
      have hsqrt_ge : 2 / bt.c_prop ≤ β ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by have := bt.hc_prop; positivity) hβpos.le).mpr hB2_c
      have hcp_ge : β ^ ((1 : ℝ) / 2) ≤ (bt.c_prop / 2) * β := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (Real.rpow_nonneg hβpos.le ((1 : ℝ) / 2))
        have hsq : β ^ ((1 : ℝ) / 2) * β ^ ((1 : ℝ) / 2) = β := by
          rw [← Real.rpow_add hβpos]; norm_num
        rw [hsq] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by have := bt.hc_prop; positivity : 0 ≤ bt.c_prop / 2)
        have hcancel : (bt.c_prop / 2) * (2 / bt.c_prop * β ^ ((1 : ℝ) / 2)) = β ^ ((1 : ℝ) / 2) := by
          have hcne := bt.hc_prop.ne'; field_simp
        linarith only [hmul2, hcancel]
      have hξ_le : β ^ ξ ≤ β ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 hξ_le_half
      linarith only [hcp_ge, hξ_le]
    have hexp_split : Real.exp (-bt.c_prop * β) =
        Real.exp (-(bt.c_prop / 2) * β) * Real.exp (-(bt.c_prop / 2) * β) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 * β) * (5 * C_A * β ^ 2) ^ d * Real.exp (-bt.c_prop * β)
        = ((2 * β) * (5 * C_A * β ^ 2) ^ d * Real.exp (-(bt.c_prop / 2) * β)) *
            Real.exp (-(bt.c_prop / 2) * β) := by rw [hexp_split]; ring
      _ ≤ 1 * Real.exp (-β ^ ξ) := mul_le_mul hpart1 hpart2 (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-β ^ ξ) := one_mul _
  obtain ⟨B_ex, hBex1, hExit_le⟩ := hExitThresh
  let B_far : ℝ := max 1 ((1 / c_far) ^ (2 / ξ_far) + 1)
  let B_pt : ℝ := max (max 1 ((bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ (2 / (d : ℝ)) + 1))
    ((1 / bt.fc.p₀_sp) ^ ((10 : ℝ) / 9) + 1)
  let B_tor : ℝ := max (max (max B_reg B_sm) (max B_exp B_ex)) (max B_far B_pt)
  have hBtor_gt1 : 1 < B_tor :=
    lt_of_lt_of_le hBsm_gt1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  -- Convergent p-series constant `S_p = ∑' k, (k + 1)^(-d/2)` for the overcount main term:
  let S_p : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-((d : ℝ) / 2))
  let C_mid : ℝ := max (12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2)) (2 + 10 * (1 + C_reg))
  let C_E : ℝ := 1 + 10 * (1 + C_reg)
  let C_ov : ℝ := 2 * ((bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * S_p ^ 2 +
    2 * C_E * (4 * (2 : ℝ) ^ d + 4))
  let C_tor : ℝ := (1 + C_mid) * C_sm + 1 + C_ov
  have hCtor_pos : 0 < C_tor := by
    have := bt.hC_pt; dsimp only [C_tor, C_mid, C_ov, C_E]; positivity
  refine ⟨C_tor, B_tor, C₁, hCtor_pos, hBtor_gt1, hC₁, ?_⟩
  intro β hβ
  have hβ1 : 1 ≤ β := hBtor_gt1.le.trans hβ
  have hβpos : 0 < β := by linarith
  have hβ_reg : B_reg ≤ β :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ
  have hβ_sm : B_sm ≤ β :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ
  have hβ_exp : B_exp ≤ β :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ
  have hβ_ex : B_ex ≤ β :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ
  have hβ_far : B_far ≤ β := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ
  have hβ_pt : B_pt ≤ β := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ
  obtain ⟨hlog2β, hexp2d⟩ := hExpDec β hβ_exp
  refine ⟨hlog2β, ?_⟩
  intro q hq0 hq1
  let s : ℝ := (d : ℝ) / 2
  let err : ℝ := WindowSmoothing.scale d β
  let n : ℕ := WindowSmoothing.cut d β
  let bad : ℕ → ℝ := fun j => ((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)
  let tail_n : ℝ := β ^ (-s) * (n : ℝ) ^ (1 - s)
  have hn_le := WindowSmoothing.cut_le (d := d) hβ1
  have hn1 : 1 ≤ n := hn_le.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_pos : 0 < tail_n := by dsimp only [tail_n]; positivity
  obtain ⟨L₀_reg, hL0reg_ge, hRegAtβ⟩ := hRegPkg hβ1 hβ_reg
  let L_abs : ℝ := (1 / (q * tail_n)) ^ (1 / (d : ℝ)) + 1
  let L₀ : ℝ := max (max L₀_reg (1 / q)) (max (100 * (2 * (n : ℝ) * (C_A * β) + 1)) L_abs)
  have hL0_100 : 100 ≤ L₀ := le_trans hL0reg_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨L₀, hL0_100, ?_⟩
  intro L _ hL hL_ge
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_reg : L₀_reg ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hq_lo : 1 / (L : ℝ) ≤ q := by
    have h1 : 1 / q ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
    rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hq0).mp h1; linarith
  have hLA_2n : 100 * (2 * (n : ℝ) * (C_A * β) + 1) ≤ (L : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
  have hL_absorb : (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤ Real.sqrt tail_n := by
    have h1 : (1 / (q * tail_n)) ^ (1 / (d : ℝ)) ≤ (L : ℝ) := by
      have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
      dsimp only [L_abs] at this; linarith
    have hpow_d : 1 / (q * tail_n) ≤ (L : ℝ) ^ (d : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (d : ℝ))
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : (d : ℝ) ≠ 0),
        Real.rpow_one] at h2
    have hinv_d : (L : ℝ) ^ (-(d : ℝ)) ≤ q * tail_n := by
      rw [Real.rpow_neg hL_pos.le, inv_eq_one_div]
      rw [div_le_iff₀ (by positivity : 0 < q * tail_n)] at hpow_d
      rw [div_le_iff₀ (by positivity : 0 < (L : ℝ) ^ (d : ℝ))]
      linarith
    have hsq_le : ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) ^ 2 ≤ (Real.sqrt tail_n) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt htail_pos.le,
        ← Real.rpow_natCast ((L : ℝ) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hL_pos.le]
      have hexp : -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
      rw [hexp, div_le_iff₀ hq0]; linarith
    have hLHS_nn : 0 ≤ (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q := by positivity
    nlinarith only [hsq_le, hLHS_nn, Real.sqrt_nonneg tail_n]
  let N₀ : ℝ := max (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d))
    ((d : ℝ) * (L : ℝ) ^ d * β * Real.exp (β ^ ξ))
  have hN0_8 : 8 * (d : ℝ) * β ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨N₀, hN0_8, ?_⟩
  intro N hN hN6 hN_ge
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := hN0_8.trans hN_ge
  have hN_reg : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) :=
    (le_max_left _ _).trans hN_ge
  have hN_exp : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ Real.exp (-β ^ ξ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 : (d : ℝ) * (L : ℝ) ^ d * β * Real.exp (β ^ ξ) ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
    rw [div_le_iff₀ hNpos, Real.exp_neg]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-β ^ ξ)).le
    rw [Real.exp_neg] at h2
    have hcancel : (d : ℝ) * (L : ℝ) ^ d * β * Real.exp (β ^ ξ) * (Real.exp (β ^ ξ))⁻¹ =
        (d : ℝ) * (L : ℝ) ^ d * β := by
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    linarith only [h2, hcancel]
  obtain ⟨hBoot_all, hRetDir, hBlk1, hRegAll⟩ := hRegAtβ hL hN hN6 hL_reg hN_reg hq0 hq1 hq_lo
  have hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
    have h1 : (1 / bt.fc.p₀_sp) ^ ((10 : ℝ) / 9) ≤ β := by
      have := (le_max_right _ _).trans hβ_pt; linarith
    have hp0_pos := bt.fc.hp₀_pos
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [← Real.rpow_mul (by positivity), show ((10 : ℝ) / 9) * ((9 : ℝ) / 10) = 1 by norm_num,
      Real.rpow_one] at h2
    rw [neg_div, Real.rpow_neg hβpos.le]
    have h3 := (div_le_iff₀ hp0_pos).mp h2
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)
  have hRet2 : ∀ (s_l : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL bt.hd hN β q s_l T ≤ C₁ * β ^ (-(d : ℝ) / 2) := by
    intro s_l T hT hTc
    have h1 := hRetDir s_l T hT hTc
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletT hL bt.hd hN β q s_l T ω
          ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s_l T hT ω).f - etaT T)) := by
      apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
      have hco := (mkKilledData hL bt.hd hN hβpos hq0 hq1 s_l T hT ω).hD_coercive
        ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s_l T hT ω).f - etaT T)
      have hip_nn : 0 ≤ ipT ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s_l T hT ω).f - etaT T)
          ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s_l T hT ω).f - etaT T) :=
        Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
      nlinarith only [hco, hip_nn, hq0]
    linarith only [h1, hD_nn]
  -- Helper bounds for ANY `1 ≤ j ≤ 2 * n`:
  have hexit_le_bad : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n →
      (j : ℝ) * ((2 * Nat.floor ((j : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤
      Real.exp (-β ^ ξ) := by
    intro j hj1 hj2n
    have hj_le_2β : (j : ℝ) ≤ 2 * β := by
      have h1 : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hj2n
      linarith only [h1, hn_le.2]
    have hfl : ((2 * Nat.floor ((j : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ≤ 5 * C_A * β ^ 2 := by
      have h1 : (Nat.floor ((j : ℝ) * (C_A * β)) : ℝ) ≤ (j : ℝ) * (C_A * β) := Nat.floor_le (by positivity)
      have h2 : (j : ℝ) * (C_A * β) ≤ 2 * C_A * β ^ 2 := by
        calc (j : ℝ) * (C_A * β) ≤ (2 * β) * (C_A * β) := mul_le_mul_of_nonneg_right hj_le_2β (by positivity)
          _ = 2 * C_A * β ^ 2 := by ring
      have h3 : (1 : ℝ) ≤ C_A * β ^ 2 := by nlinarith only [hCA1, hβ1]
      push_cast; linarith only [h1, h2, h3]
    calc (j : ℝ) * ((2 * Nat.floor ((j : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
        ≤ (2 * β) * (5 * C_A * β ^ 2) ^ d * Real.exp (-bt.c_prop * β) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul hj_le_2β (pow_le_pow_left₀ (by positivity) hfl d) (by positivity) (by positivity)
      _ ≤ Real.exp (-β ^ ξ) := hExit_le hβ_ex
  have hreg_le_bad : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n →
      C_loc * ((j : ℝ) * (C_A * β)) ^ d * β ^ (-((d : ℝ) ^ 2)) +
        C_far * Real.exp (-c_far * ((j : ℝ) * (C_A * β)) ^ ξ_far) ≤ C_reg * bad j := by
    intro j hj1 _
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h1 : C_loc * ((j : ℝ) * (C_A * β)) ^ d * β ^ (-((d : ℝ) ^ 2)) ≤
        C_reg * (((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))) := by
      have heq : C_loc * ((j : ℝ) * (C_A * β)) ^ d * β ^ (-((d : ℝ) ^ 2)) =
          (C_loc * C_A ^ d) * (((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))) := by
        rw [show (j : ℝ) * (C_A * β) = C_A * ((j : ℝ) * β) by ring, mul_pow]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : C_far * Real.exp (-c_far * ((j : ℝ) * (C_A * β)) ^ ξ_far) ≤ C_reg * Real.exp (-β ^ ξ) := by
      have hAj_ge_β : β ≤ (j : ℝ) * (C_A * β) := by
        have : β ≤ C_A * β := le_mul_of_one_le_left hβpos.le hCA1
        exact this.trans (le_mul_of_one_le_left (by positivity) hj1R)
      have hpow_ge : β ^ ξ_far ≤ ((j : ℝ) * (C_A * β)) ^ ξ_far :=
        Real.rpow_le_rpow hβpos.le hAj_ge_β hξfar.le
      have hcf_ge1 : 1 ≤ c_far * β ^ (ξ_far / 2) := by
        have hβf : (1 / c_far) ^ (2 / ξ_far) ≤ β := by
          have := (le_max_right _ _).trans hβ_far; linarith
        have hpow := Real.rpow_le_rpow (by positivity) hβf (by positivity : 0 ≤ ξ_far / 2)
        rw [← Real.rpow_mul (by positivity), show (2 / ξ_far) * (ξ_far / 2) = 1 by field_simp,
          Real.rpow_one] at hpow
        have := (div_le_iff₀ hcfar).mp hpow; linarith
      have hexp_ge : β ^ ξ ≤ c_far * ((j : ℝ) * (C_A * β)) ^ ξ_far := by
        have hβξ : β ^ ξ ≤ β ^ (ξ_far / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 hξ_le_far
        have hsplit : β ^ ξ_far = β ^ (ξ_far / 2) * β ^ (ξ_far / 2) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        calc β ^ ξ ≤ β ^ (ξ_far / 2) := hβξ
          _ = 1 * β ^ (ξ_far / 2) := (one_mul _).symm
          _ ≤ (c_far * β ^ (ξ_far / 2)) * β ^ (ξ_far / 2) :=
              mul_le_mul_of_nonneg_right hcf_ge1 (by positivity)
          _ = c_far * β ^ ξ_far := by rw [hsplit]; ring
          _ ≤ c_far * ((j : ℝ) * (C_A * β)) ^ ξ_far := mul_le_mul_of_nonneg_left hpow_ge hcfar.le
      exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hCreg_pos.le
    dsimp only [bad]; rw [mul_add]; linarith only [h1, h2]
  have hLA_of_le : ∀ j : ℕ, j ≤ 2 * n → 100 * ((j : ℝ) * (C_A * β) + 1) ≤ (L : ℝ) := by
    intro j hj2n
    have hjR : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hj2n
    have hmul : (j : ℝ) * (C_A * β) ≤ 2 * (n : ℝ) * (C_A * β) :=
      mul_le_mul_of_nonneg_right hjR (by positivity)
    linarith only [hmul, hLA_2n]
  refine ⟨fun s_l T hT hTc => hRet2 s_l T hT hTc, ?_⟩
  intro hq_small T₀ hT₀ hT₀_card x₀ y₀ hx₀ hy₀
  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
  let P := softPins d L N ∪ testPins s₀ T₀
  let K := fun ω => Kext hL hd hN β s₀ T₀ ω
  let U := fun ω => Uext hL hd hN β q s₀ T₀ ω
  let f := fun ω => (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f
  let v := fun ω => ((U ω)ᵀ ^ n) *ᵥ f ω
  let E_val := cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirichletT hL hd hN β q s₀ T₀ ω (v ω))
  let L_val := cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (((U ω) ^ (2 * n)) *ᵥ etaT T₀) (f ω))
  -- Step 1: Apply `two_sided_delayed_tail_ineqs` and `TothDelayedTwoSidedSmoothing`!
  have hReg_j : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n →
      ∀ (z₀ : Fin d → ℤ) (s_l : Fin (numLayers d N)),
        cfgProb (L := L) (N := N) (hd := hd) β q
          (fun ω => ¬ regSliceZ bt.fc.Mstar
            (liftBlocked (L := L) z₀ (blockedAtLayer hL hd hN P s_l ω))
            z₀ ((j : ℝ) * (C_A * β))) ≤ C_reg * bad j := by
    intro j hj1 hj2n z₀ s_l
    have hAj1 : 1 ≤ (j : ℝ) * (C_A * β) := by
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hCAβ : 1 ≤ C_A * β := by nlinarith only [hCA1, hβ1]
      nlinarith only [hj1R, hCAβ]
    have hsub : ∀ ω, blockedAtLayer hL hd hN P s_l ω ⊆ blockedEAt hL hd hN s_l ω :=
      fun ω => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s_l T₀ ω
    exact (hRegAll s_l (blockedAtLayer hL hd hN P s_l) hsub z₀ hAj1
      (hLA_of_le j hj2n)).trans (hreg_le_bad j hj1 hj2n)
  have htail_eq : β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2) = tail_n := by
    dsimp only [tail_n, s]; rw [neg_div]
  have hTS := two_sided_delayed_tail_ineqs bt hL hN hN6 hβ1 hq0 hq1 hN_big hCA_all hCA_prop hp_le
    hBoot_all s₀ T₀ hT₀ hT₀_card n hn1 (hLA_of_le n (by omega))
    (mul_nonneg hCreg_pos.le (by dsimp only [bad]; positivity))
    (hReg_j n hn1 (by omega)) (htail_eq.symm ▸ hL_absorb)
  have hbad_nn : ∀ j, 0 ≤ bad j := fun j => by dsimp only [bad]; positivity
  have herrBad_n : (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d *
      Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad n) ≤
      C_eb * bad n := by
    have h1 := hexit_le_bad n hn1 (by omega)
    have h2 : Real.exp (-β ^ ξ) ≤ bad n := by
      dsimp only [bad]; linarith only [show (0 : ℝ) ≤ ((n : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) by positivity]
    dsimp only [C_eb]; linarith only [h1, hN_exp, h2]
  have hE_ineq : E_val ≤ K_ts * (bad n + Real.sqrt tail_n * Real.sqrt E_val) := by
    have hK1 : 2 * C_eb ≤ K_ts := le_trans (le_max_left _ _) (by dsimp only [K_ts]; linarith)
    have hK2 : Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual ≤ K_ts :=
      le_trans (le_max_right _ _) (by dsimp only [K_ts]; linarith)
    have ht1 : 2 * ((n : ℝ) * ((2 * Nat.floor ((n : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d *
        Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad n)) ≤
        K_ts * bad n := by
      calc _ ≤ 2 * (C_eb * bad n) := mul_le_mul_of_nonneg_left herrBad_n (by norm_num)
        _ = (2 * C_eb) * bad n := by ring
        _ ≤ K_ts * bad n := mul_le_mul_of_nonneg_right hK1 (hbad_nn n)
    have ht2 : (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val ≤
        K_ts * (Real.sqrt tail_n * Real.sqrt E_val) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hK2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hE0 : E_val ≤ 2 * ((n : ℝ) * ((2 * Nat.floor ((n : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d *
        Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad n)) +
        (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
      rw [← htail_eq]; exact hTS.2.2.1
    rw [mul_add]; linarith only [hE0, ht1, ht2]
  have hL_ineq : L_val ≤ K_ts * (bad n + Real.sqrt tail_n * Real.sqrt E_val) := by
    have hK1 : 2 * C_eb ≤ K_ts := le_trans (le_max_left _ _) (by dsimp only [K_ts]; linarith)
    have hK2 : Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual ≤ K_ts :=
      le_trans (le_max_right _ _) (by dsimp only [K_ts]; linarith)
    have ht1 : 2 * ((n : ℝ) * ((2 * Nat.floor ((n : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d *
        Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad n)) ≤
        K_ts * bad n := by
      calc _ ≤ 2 * (C_eb * bad n) := mul_le_mul_of_nonneg_left herrBad_n (by norm_num)
        _ = (2 * C_eb) * bad n := by ring
        _ ≤ K_ts * bad n := mul_le_mul_of_nonneg_right hK1 (hbad_nn n)
    have ht2 : (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val ≤
        K_ts * (Real.sqrt tail_n * Real.sqrt E_val) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hK2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hL0 : L_val ≤ 2 * ((n : ℝ) * ((2 * Nat.floor ((n : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d *
        Real.exp (-bt.c_prop * β) + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad n)) +
        (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
      rw [← htail_eq]; exact hTS.2.2.2
    rw [mul_add]; linarith only [hL0, ht1, ht2]
  have hSm := hSmooth β hβ_sm E_val L_val hTS.1 hTS.2.1 hE_ineq hL_ineq
  have hL_sum_le : L_val + ∑ j ∈ Finset.Icc 1 (2 * n),
      (((j : ℝ) * β) ^ (-s) * (j : ℝ) * β ^ (1 - s) + bad j) ≤ C_sm * β ^ (-s) * err := by
    have hE_ge0 : 0 ≤ E_val := hTS.1
    have ht_ge0 : 0 ≤ tail_n := htail_pos.le
    dsimp only [s, err, n, bad, tail_n, WindowSmoothing.cut, WindowSmoothing.scale] at hE_ge0 ht_ge0 hSm ⊢
    linarith only [hSm, hE_ge0, ht_ge0]
  -- Step 2: `2*n`-step decomposition from `OffDiagSchur.nextPin_nstep_decomp`:
  have h2n_ge1 : 1 ≤ 2 * n := by omega
  have hdecomp := nextPin_nstep_decomp hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ hx₀ hy₀ (2 * n) h2n_ge1
  -- Step 3: Midpoint-splitting sum bound over `j ∈ Icc 1 (2 * n)`:
  have hmid_sum : |∑ j ∈ Finset.Icc 1 (2 * n), cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ((K ω) ^ j) (redT y₀) (redT x₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)| ≤
      C_mid * ∑ j ∈ Finset.Icc 1 (2 * n),
        (((j : ℝ) * β) ^ (-s) * (j : ℝ) * β ^ (1 - s) + bad j) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2n : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
    have hconst_rw : ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀) =
        cfgExp (L := L) (N := N) (hd := hd) β q
          (fun _ => ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)) := by
      unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
    have habs_le : |cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ j) (redT y₀) (redT x₀)) -
        ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)| ≤
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          |((K ω) ^ j) (redT y₀) (redT x₀) - ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)|) := by
      conv_lhs => rw [hconst_rw]
      unfold cfgExp; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro ω _
      rw [← mul_sub, abs_mul, abs_of_nonneg (cfgMass_nonneg hβpos hN hq0.le hq1.le ω)]
    refine habs_le.trans ?_
    have hcmp := cfgExp_Kext_pow_sub_rwPeriodMat_offdiag_le bt hL hN hN6 hβ1 hq0 hq1 hN_big hC₁
      hA0rw hCrw hCA_all hCA_rw hCA_prop
      (fun ω z₀ {_} hA {_} hRA hRL s_s {_} hR => hRwNash hL hN hβpos hN_big ω z₀ hA hRA hRL s_s hR)
      hBlk1 hRet2 T₀ j hj1 (hLA_of_le j hj2n) (hReg_j j hj1 hj2n) x₀ y₀ hx₀ hy₀
    refine hcmp.trans ?_
    have hex1 := hexit_le_bad j hj1 hj2n
    have hexp_le_bad : Real.exp (-β ^ ξ) ≤ bad j := by
      dsimp only [bad]; linarith only [show (0 : ℝ) ≤ ((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) by positivity]
    have hC1_le : 12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) ≤ C_mid := le_max_left _ _
    have hC2_le : 2 + 10 * (1 + C_reg) ≤ C_mid := le_max_right _ _
    have hkern_nn : 0 ≤ ((j : ℝ) * β) ^ (-s) * (j : ℝ) * β ^ (1 - s) := by positivity
    have ht1 : 12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) *
        (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) ≤
        C_mid * (((j : ℝ) * β) ^ (-s) * (j : ℝ) * β ^ (1 - s)) := by
      have : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC1_le hkern_nn
    have ht2 : 2 * ((j : ℝ) * ((2 * Nat.floor ((j : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)) +
        10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad j) ≤ C_mid * bad j := by
      have hsub : 2 * ((j : ℝ) * ((2 * Nat.floor ((j : ℝ) * (C_A * β)) + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)) +
          10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + C_reg * bad j) ≤
          (2 + 10 * (1 + C_reg)) * bad j := by linarith only [hex1, hN_exp, hexp_le_bad]
      exact hsub.trans (mul_le_mul_of_nonneg_right hC2_le (hbad_nn j))
    rw [mul_add]; linarith only [ht1, ht2]
  -- Step 4: Overcount triple-sum bound `≤ C_ov * β^(-s) * err`!
  have hover_bound : ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
      cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ((K ω) ^ i) z (redT x₀) * ((K ω) ^ (j - i)) (redT y₀) z) ≤
      C_ov * β ^ (-s) * err := by
    have hCpt_le1 : bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-s) ≤ 1 := by
      have h1 : (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ (2 / (d : ℝ)) ≤ β := by
        have := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ_pt; linarith
      have h2 := Real.rpow_le_rpow (by have := bt.hC_pt; positivity) h1 (by positivity : 0 ≤ (d : ℝ) / 2)
      rw [← Real.rpow_mul (by have := bt.hC_pt; positivity),
        show (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 by field_simp, Real.rpow_one] at h2
      dsimp only [s]; rw [Real.rpow_neg hβpos.le, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact h2
    have hpair_bd : ∀ (i m : ℕ) (_hi1 : 1 ≤ i) (_hi2 : i ≤ 2 * n) (_hm1 : 1 ≤ m) (_hm2 : m ≤ 2 * n)
        (z : Tor d L) (_hz : z ∈ T₀),
        cfgExp (L := L) (N := N) (hd := hd) β q
          (fun ω => ((K ω) ^ i) z (redT x₀) * ((K ω) ^ m) (redT y₀) z) ≤
        (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
          ((i : ℝ) ^ (-s) * (m : ℝ) ^ (-s)) + C_E * (bad i + bad m) := by
      intro i m hi1 hi2 hm1 hm2 z hz
      let z₀ : Fin d → ℤ := fun t => ((z t).val : ℤ)
      have hz₀ : redT (L := L) z₀ = z := by funext t; simp [redT, z₀]
      let C_i : ℝ := bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((i : ℝ) * β) ^ (-s)
      let C_m : ℝ := bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((m : ℝ) * β) ^ (-s)
      let A_i : ℝ := (i : ℝ) * (C_A * β)
      let A_m : ℝ := (m : ℝ) * (C_A * β)
      let R_i : ℕ := i * (N / 2)
      let R_m : ℕ := m * (N / 2)
      let sm_i := cycLayer s₀ (2 * d * R_i)
      let sm_m := cycLayer s₀ (2 * d * R_m)
      let E_i : SwCfg d L N hd → ℝ := fun ω =>
        exitMassBwd hL hd hN β P ω z₀ A_i sm_i (2 * d * R_i) (redT z₀) +
        (if ¬ nashGood hL hd hN P z₀ A_i bt.M_nash sm_i R_i ω then (1 : ℝ) else 0)
      let E_m : SwCfg d L N hd → ℝ := fun ω =>
        exitMassBwd hL hd hN β P ω y₀ A_m sm_m (2 * d * R_m) (redT y₀) +
        (if ¬ nashGood hL hd hN P y₀ A_m bt.M_nash sm_m R_m ω then (1 : ℝ) else 0)
      have hCm_le1 : C_m ≤ 1 := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h1 : ((m : ℝ) * β) ^ (-s) ≤ β ^ (-s) :=
          (Real.rpow_le_rpow_iff_of_neg (by positivity) hβpos (by dsimp only [s]; linarith)).mpr
            (le_mul_of_one_le_left hβpos.le hmR)
        calc C_m ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-s) :=
              mul_le_mul_of_nonneg_left h1 (by have := bt.hC_pt; positivity)
          _ ≤ 1 := hCpt_le1
      have hpt : ∀ ω : SwCfg d L N hd,
          ((K ω) ^ i) z (redT x₀) * ((K ω) ^ m) (redT y₀) z ≤ C_i * C_m + E_i ω + E_m ω := by
        intro ω
        have hKds := Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω
        have hKnn : ∀ r a b, 0 ≤ ((K ω) ^ r) a b := by
          intro r; induction r with
          | zero => intro a b; by_cases h : a = b <;> simp [h]
          | succ r ih =>
            intro a b; rw [pow_succ', Matrix.mul_apply]
            exact Finset.sum_nonneg (fun w _ => mul_nonneg (hKds.1 a w) (ih w b))
        have hKcol : ∀ r b, ∑ a : Tor d L, ((K ω) ^ r) a b = 1 := by
          intro r; induction r with
          | zero => intro b; simp [Matrix.one_apply]
          | succ r ih =>
            intro b; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
            calc ∑ w : Tor d L, ∑ a : Tor d L, K ω a w * ((K ω) ^ r) w b
                = ∑ w : Tor d L, (∑ a : Tor d L, K ω a w) * ((K ω) ^ r) w b := by
                  apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_mul]
              _ = ∑ w : Tor d L, ((K ω) ^ r) w b := by
                  apply Finset.sum_congr rfl; intro w _; rw [hKds.2.2 w, one_mul]
              _ = 1 := ih b
        have hp1_nn : 0 ≤ ((K ω) ^ i) z (redT x₀) := hKnn i z (redT x₀)
        have hp1_le1 : ((K ω) ^ i) z (redT x₀) ≤ 1 := by
          have h := Finset.single_le_sum (fun w _ => hKnn i w (redT x₀)) (Finset.mem_univ z)
          rwa [hKcol i (redT x₀)] at h
        have hp1_bd : ((K ω) ^ i) z (redT x₀) ≤ C_i + E_i ω := by
          have h := Kext_pow_pt_bound bt hL hN hN6 hβ1 hN_big hCA_all hCA_prop s₀ T₀ i hi1
            (hLA_of_le i hi2) (redT x₀) z₀ (hz₀.symm ▸ hz) ω
          rw [hz₀] at h
          have : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
          rw [this] at h
          dsimp only [C_i, E_i, A_i, R_i, sm_i] at h ⊢; rw [hz₀]; linarith only [h]
        have hp2_bd : ((K ω) ^ m) (redT y₀) z ≤ C_m + E_m ω := by
          have h := Kext_pow_pt_bound bt hL hN hN6 hβ1 hN_big hCA_all hCA_prop s₀ T₀ m hm1
            (hLA_of_le m hm2) z y₀ hy₀ ω
          have : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
          rw [this] at h; dsimp only [C_m, E_m, A_m, R_m, sm_m] at h ⊢; linarith only [h]
        have hEi_nn : 0 ≤ E_i ω := add_nonneg (exitMassBwd_nonneg hL hd hN hβpos P ω _ _ _ _ _)
          (by split_ifs <;> norm_num)
        have hEm_nn : 0 ≤ E_m ω := add_nonneg (exitMassBwd_nonneg hL hd hN hβpos P ω _ _ _ _ _)
          (by split_ifs <;> norm_num)
        have hCm_nn : 0 ≤ C_m := by have := bt.hC_pt; dsimp only [C_m]; positivity
        calc ((K ω) ^ i) z (redT x₀) * ((K ω) ^ m) (redT y₀) z
            ≤ ((K ω) ^ i) z (redT x₀) * (C_m + E_m ω) := mul_le_mul_of_nonneg_left hp2_bd hp1_nn
          _ = ((K ω) ^ i) z (redT x₀) * C_m + ((K ω) ^ i) z (redT x₀) * E_m ω := mul_add _ _ _
          _ ≤ (C_i + E_i ω) * C_m + 1 * E_m ω := by
              exact add_le_add (mul_le_mul_of_nonneg_right hp1_bd hCm_nn)
                (mul_le_mul_of_nonneg_right hp1_le1 hEm_nn)
          _ = C_i * C_m + C_m * E_i ω + E_m ω := by ring
          _ ≤ C_i * C_m + 1 * E_i ω + E_m ω := by
              nlinarith only [hCm_le1, hEi_nn]
          _ = C_i * C_m + E_i ω + E_m ω := by ring
      have hCiCm : C_i * C_m = (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
          ((i : ℝ) ^ (-s) * (m : ℝ) ^ (-s)) := by
        dsimp only [C_i, C_m]
        rw [Real.mul_rpow (Nat.cast_nonneg i) hβpos.le, Real.mul_rpow (Nat.cast_nonneg m) hβpos.le]
        have hβ2 : β ^ (-s) * β ^ (-s) = β ^ (-(d : ℝ)) := by
          rw [← Real.rpow_add hβpos]; congr 1; dsimp only [s]; ring
        calc bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((i : ℝ) ^ (-s) * β ^ (-s)) *
              (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((m : ℝ) ^ (-s) * β ^ (-s)))
            = (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * (β ^ (-s) * β ^ (-s)) *
                ((i : ℝ) ^ (-s) * (m : ℝ) ^ (-s)) := by ring
          _ = _ := by rw [hβ2]
      have hEi_exp : cfgExp (L := L) (N := N) (hd := hd) β q E_i ≤ C_E * bad i := by
        dsimp only [E_i]; rw [cfgExp_add, cfgExp_indicator_eq_cfgProb]
        have hRi_le : R_i ≤ i * N := Nat.mul_le_mul_left i (Nat.div_le_self N 2)
        have hRi_pos : 0 < R_i := by
          obtain ⟨k6, hk6⟩ := hN6; dsimp only [R_i]; have : 3 ≤ N / 2 := by omega
          exact Nat.mul_pos (by omega) (by omega)
        have h1 := (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P z₀
          (mul_le_mul_of_nonneg_right hCA_prop hβpos.le) sm_i i hRi_le).2
        have h2 := cfgProb_not_nashGood_of_reg bt hL hN hβpos hq0.le hq1.le s₀ T₀ z₀
          (hReg_j i hi1 hi2 z₀) sm_i (R := R_i) hRi_pos
        have h3 := hexit_le_bad i hi1 hi2
        have h4 : Real.exp (-β ^ ξ) ≤ bad i := by
          dsimp only [bad]; linarith only [show (0 : ℝ) ≤ ((i : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) by positivity]
        dsimp only [C_E, A_i] at h1 h2 ⊢; linarith only [h1, h2, h3, hN_exp, h4]
      have hEm_exp : cfgExp (L := L) (N := N) (hd := hd) β q E_m ≤ C_E * bad m := by
        dsimp only [E_m]; rw [cfgExp_add, cfgExp_indicator_eq_cfgProb]
        have hRm_le : R_m ≤ m * N := Nat.mul_le_mul_left m (Nat.div_le_self N 2)
        have hRm_pos : 0 < R_m := by
          obtain ⟨k6, hk6⟩ := hN6; dsimp only [R_m]; have : 3 ≤ N / 2 := by omega
          exact Nat.mul_pos (by omega) (by omega)
        have h1 := (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P y₀
          (mul_le_mul_of_nonneg_right hCA_prop hβpos.le) sm_m m hRm_le).2
        have h2 := cfgProb_not_nashGood_of_reg bt hL hN hβpos hq0.le hq1.le s₀ T₀ y₀
          (hReg_j m hm1 hm2 y₀) sm_m (R := R_m) hRm_pos
        have h3 := hexit_le_bad m hm1 hm2
        have h4 : Real.exp (-β ^ ξ) ≤ bad m := by
          dsimp only [bad]; linarith only [show (0 : ℝ) ≤ ((m : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) by positivity]
        dsimp only [C_E, A_m] at h1 h2 ⊢; linarith only [h1, h2, h3, hN_exp, h4]
      refine (cfgExp_mono hβpos hN hq0.le hq1.le hpt).trans ?_
      rw [cfgExp_add, cfgExp_add]
      have hconst : cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => C_i * C_m) = C_i * C_m := by
        unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
      rw [hconst, hCiCm]; linarith only [hEi_exp, hEm_exp]
    -- Bound each inner sum over `z ∈ T₀` (`|T₀| ≤ 2`) and sum over `j, i`:
    have hsum_z : ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
        cfgExp (L := L) (N := N) (hd := hd) β q
          (fun ω => ((K ω) ^ i) z (redT x₀) * ((K ω) ^ (j - i)) (redT y₀) z) ≤
        2 * ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1),
          ((bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
            ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) + C_E * (bad i + bad (j - i))) := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
      have hj2n : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hij : i ≤ j - 1 := (Finset.mem_Icc.mp hi).2
      have hm1 : 1 ≤ j - i := by omega
      have hm2 : j - i ≤ 2 * n := by omega
      have hi2 : i ≤ 2 * n := by omega
      have hterm_nn : 0 ≤ (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
          ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) + C_E * (bad i + bad (j - i)) := by
        have := hbad_nn i; have := hbad_nn (j - i); dsimp only [C_E]; positivity
      calc ∑ z ∈ T₀, cfgExp (L := L) (N := N) (hd := hd) β q
              (fun ω => ((K ω) ^ i) z (redT x₀) * ((K ω) ^ (j - i)) (redT y₀) z)
          ≤ ∑ _z ∈ T₀, ((bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
              ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) + C_E * (bad i + bad (j - i))) :=
            Finset.sum_le_sum (fun z hz => hpair_bd i (j - i) hi1 hi2 hm1 hm2 z hz)
        _ = (T₀.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT₀_card) hterm_nn
    -- Split the double sum into the `p`-series part and the `bad` part:
    have hp_double : ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1),
        ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) ≤ S_p ^ 2 :=
      pseries_double_sum_le (show 1 < s by dsimp only [s]; linarith) (2 * n)
    have hβ_negd_le : β ^ (-(d : ℝ)) ≤ β ^ (-s) * err := by
      have hsc := (WindowSmoothing.scale_bounds hd3 hβ1 hlog2β).1
      have h1 : β ^ (-(d : ℝ)) = β ^ (-s) * β ^ (-s) := by
        rw [← Real.rpow_add hβpos]; congr 1; dsimp only [s]; ring
      have h2 : β ^ (-s) ≤ β ^ (1 - s) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      rw [h1]; exact mul_le_mul_of_nonneg_left (h2.trans hsc) (by positivity)
    have hbad_double : ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1),
        (bad i + bad (j - i)) ≤ 2 * (4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * err) :=
      bad_double_sum_le hd3 hβ1 hlog2β hexp2d
    refine hsum_z.trans ?_
    have hsplit_sum : ∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1),
        ((bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
          ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s)) + C_E * (bad i + bad (j - i))) =
        (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
          (∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1),
            ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s))) +
        C_E * (∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1), (bad i + bad (j - i))) := by
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
      congr 1 <;> simp_rw [← Finset.mul_sum]
    rw [hsplit_sum]
    have hpartA : (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) *
        (∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1),
          ((i : ℝ) ^ (-s) * ((j - i : ℕ) : ℝ) ^ (-s))) ≤
        (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * S_p ^ 2 * (β ^ (-s) * err) := by
      calc _ ≤ (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * β ^ (-(d : ℝ)) * S_p ^ 2 :=
            mul_le_mul_of_nonneg_left hp_double (by positivity)
        _ = (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * S_p ^ 2 * β ^ (-(d : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hβ_negd_le (by positivity)
    have hpartB : C_E * (∑ j ∈ Finset.Icc 1 (2 * n), ∑ i ∈ Finset.Icc 1 (j - 1), (bad i + bad (j - i))) ≤
        2 * C_E * (4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * err) := by
      calc _ ≤ C_E * (2 * (4 * (2 : ℝ) ^ d + 4) * (β ^ (-s) * err)) :=
            mul_le_mul_of_nonneg_left hbad_double (by dsimp only [C_E]; positivity)
        _ = _ := by ring
    dsimp only [C_ov]; linarith only [hpartA, hpartB]
  -- Step 5: Final triangle inequality!
  have htri : |cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, redT x₀)) = Sum.inl (s₀, redT y₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)| ≤
      |cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, redT x₀)) = Sum.inl (s₀, redT y₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ((K ω) ^ j) (redT y₀) (redT x₀))| +
      |∑ j ∈ Finset.Icc 1 (2 * n), cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ((K ω) ^ j) (redT y₀) (redT x₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)| := by
    have := abs_add_le
      (cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, redT x₀)) = Sum.inl (s₀, redT y₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ((K ω) ^ j) (redT y₀) (redT x₀)))
      (∑ j ∈ Finset.Icc 1 (2 * n), cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ((K ω) ^ j) (redT y₀) (redT x₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀))
    simpa using this
  have hq_term : ((2 * n : ℕ) : ℝ) ^ 2 * q ≤ β ^ (-s) * err := by
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hcast]; dsimp only [s, err, n]; rw [← neg_div]; exact hq_small
  have hCmid_nn : 0 ≤ C_mid := by dsimp only [C_mid]; positivity
  have hL_ge0 : 0 ≤ L_val := hTS.2.1
  have hsum_ge0 : 0 ≤ ∑ j ∈ Finset.Icc 1 (2 * n), (((j : ℝ) * β) ^ (-s) * (j : ℝ) * β ^ (1 - s) + bad j) :=
    Finset.sum_nonneg (fun j _ => add_nonneg (by positivity) (hbad_nn j))
  have hcomb_sm : L_val + C_mid * ∑ j ∈ Finset.Icc 1 (2 * n),
      (((j : ℝ) * β) ^ (-s) * (j : ℝ) * β ^ (1 - s) + bad j) ≤
      (1 + C_mid) * (C_sm * β ^ (-s) * err) := by
    nlinarith only [hL_sum_le, hCmid_nn, hL_ge0, hsum_ge0]
  have hs_eq : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
  rw [hs_eq]
  change |cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, redT x₀)) = Sum.inl (s₀, redT y₀)) -
      ∑ j ∈ Finset.Icc 1 (2 * n), ((rwPeriodMat (L := L) hd hN β) ^ j) (redT y₀) (redT x₀)| ≤
    C_tor * β ^ (-s) * err
  dsimp only [C_tor]
  linarith only [htri, hdecomp, hmid_sum, hq_term, hover_bound, hcomb_sm]

end
end TothNCO

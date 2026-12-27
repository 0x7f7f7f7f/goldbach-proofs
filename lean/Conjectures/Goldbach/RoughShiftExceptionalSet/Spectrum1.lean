import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model6

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird.Goldbach。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Defs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def ModelL2Bound : Prop :=
  ∀ (Q0 N : ℕ) (Wm : ℝ), 1 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) →
    ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 ≤ (N : ℝ) * selbergG Q0 + 2 * ((Q0 : ℝ) * Wm) ^ 2

def SelbergGLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ C * (1 + Real.log Q0)

end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ExceptionalAuxArith (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Exc

open Finset
open scoped Classical

theorem norm_vM (m : ℕ) : ‖vM m‖ = ArithmeticFunction.vonMangoldt m := by
  unfold vM
  exact Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg

theorem sum_vM_sq_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hpsi : ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc]
  have hpsile : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2
      ≤ ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m * Real.log N := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [mem_Icc] at hm
        rw [norm_vM, sq]
        have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.2))
        exact mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi N * Real.log N := by rw [← Finset.sum_mul, hpsi]
    _ ≤ (Real.log 4 + 4) * N * Real.log N := mul_le_mul_of_nonneg_right hpsile hlogN

end Goldbach.Exc

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Fourier (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset

namespace Fourier

lemma parseval_expSum (u : ℕ → ℂ) (N M : ℕ) (hNM : N < M) :
    ∑ k ∈ range M, ‖expSum u N ((k : ℝ) / M)‖ ^ 2 = (M : ℝ) * ∑ m ∈ Icc 1 N, ‖u m‖ ^ 2 := by
  have hM : 0 < M := by omega
  have h := parseval_gen M hM (Icc 1 N) u (fun m => (m : ℤ)) (by
    intro s hs t ht hdvd
    rw [mem_Icc] at hs ht
    have hdvd' : (M : ℤ) ∣ (s : ℤ) - (t : ℤ) := hdvd
    have h0 : (s : ℤ) - (t : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd'
      rw [abs_lt]
      constructor <;> omega
    omega)
  have hx : ∀ m k : ℕ, e ((m : ℝ) * ((k : ℝ) / M)) = e ((((m : ℤ)) : ℝ) * k / M) := by
    intro m k
    congr 1
    push_cast
    ring
  unfold expSum
  simp only [hx]
  exact h

lemma addCount_inversion (f : ℕ → ℂ) (N M n : ℕ) (hNM : 2 * N < M) (hn : n < M) :
    ∑ k ∈ range M, expSum f N ((k : ℝ) / M) ^ 2 * e (-((n : ℝ) * ((k : ℝ) / M))) =
      (M : ℂ) * addCount f f N n := by
  have hM : 0 < M := by omega
  have key := kernel_sum M hM (Icc 1 N) (Icc 1 N) f f
    (fun s k => e ((s : ℝ) * ((k : ℝ) / M))) (fun t k => e ((t : ℝ) * ((k : ℝ) / M)))
    (fun k => e (-((n : ℝ) * ((k : ℝ) / M)))) (fun s t => (s : ℤ) + (t : ℤ) - (n : ℤ)) (by
      intro s t k
      show e ((s : ℝ) * ((k : ℝ) / M)) * e ((t : ℝ) * ((k : ℝ) / M)) *
          e (-((n : ℝ) * ((k : ℝ) / M))) = e ((((s : ℤ) + (t : ℤ) - (n : ℤ) : ℤ) : ℝ) * k / M)
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring)
  calc ∑ k ∈ range M, expSum f N ((k : ℝ) / M) ^ 2 * e (-((n : ℝ) * ((k : ℝ) / M)))
      = ∑ k ∈ range M, (∑ s ∈ Icc 1 N, f s * e ((s : ℝ) * ((k : ℝ) / M))) *
          (∑ t ∈ Icc 1 N, f t * e ((t : ℝ) * ((k : ℝ) / M))) *
          e (-((n : ℝ) * ((k : ℝ) / M))) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sq]
        rfl
    _ = ∑ s ∈ Icc 1 N, ∑ t ∈ Icc 1 N, f s * f t *
          (if (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) then (M : ℂ) else 0) := key
    _ = ∑ s ∈ Icc 1 N, (if s < n ∧ n - s ≤ N then (M : ℂ) * (f s * f (n - s)) else 0) := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_Icc] at hs
        by_cases hc : s < n ∧ n - s ≤ N
        · rw [if_pos hc, sum_eq_single (n - s)]
          · have h0 : (s : ℤ) + ((n - s : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            rw [h0, if_pos (dvd_zero _)]
            ring
          · intro t ht hne
            rw [mem_Icc] at ht
            have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
              intro hdvd
              have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
                apply Int.eq_zero_of_abs_lt_dvd hdvd
                rw [abs_lt]
                constructor <;> omega
              omega
            rw [if_neg hnd, mul_zero]
          · intro hnot
            exact absurd (mem_Icc.mpr ⟨by omega, hc.2⟩) hnot
        · rw [if_neg hc]
          refine sum_eq_zero fun t ht => ?_
          rw [mem_Icc] at ht
          have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
            intro hdvd
            have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              constructor <;> omega
            omega
          rw [if_neg hnd, mul_zero]
    _ = (M : ℂ) * addCount f f N n := by
        unfold addCount
        rw [mul_sum, sum_filter]

lemma expSum_add (f g : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    expSum (fun m => f m + g m) N α = expSum f N α + expSum g N α := by
  unfold expSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  ring

end Fourier

end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.WeightedRow (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def diffCount (A : Finset ℤ) (h : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 - p.2 = h)).card

noncomputable def weightedRow (A : Finset ℤ) (M N : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      fejerW (2 * M) j * (diffCount A (j * n') : ℝ) * (e ((j : ℝ) * n * α)).re

def tripleSet (A : Finset ℤ) (N : ℕ) : Finset ((ℤ × ℤ) × ℕ) :=
  ((A ×ˢ A) ×ˢ Ico N (2 * N)).filter
    (fun t => t.1.1 ≠ t.1.2 ∧ (t.2 : ℤ) ∣ t.1.1 - t.1.2)

noncomputable def fineTriples (A : Finset ℤ) (N : ℕ) (α w : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (tripleSet A N).filter (fun t =>
    let θ := (((t.1.1 - t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
    |θ - round θ| ≤ w)

lemma card_dyadic_block (N : ℕ) : (Ico N (2 * N)).card = N := by
  rw [Nat.card_Ico]
  omega

lemma weighted_e_zero : e 0 = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨0, by simp⟩

lemma fejerW_nonneg (L : ℕ) (j : ℤ) : 0 ≤ fejerW L j :=
  le_max_left _ _

lemma fejerW_le_one (L : ℕ) (j : ℤ) : fejerW L j ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

noncomputable def weighted_fejerSeries (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * θ)

lemma weighted_fejerSeries_re (L : ℕ) (θ : ℝ) : (weighted_fejerSeries L θ).re = fejerKernel L θ := by
  simp [weighted_fejerSeries, fejerKernel, Complex.re_sum, Complex.mul_re]

lemma fejerKernel_neg (L : ℕ) (θ : ℝ) :
    fejerKernel L (-θ) = fejerKernel L θ := by
  unfold fejerKernel
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, ← Fourier.conj_e, Complex.conj_re]

lemma weighted_fejer_difference_card (L : ℕ) (j : ℤ) (hj : j ∈ Icc (-(L : ℤ)) L) :
    (((range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)).card : ℝ) =
      (L : ℝ) - |(j : ℝ)| := by
  rw [mem_Icc] at hj
  let pairs := (range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)
  let seconds := Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))
  have hcard : pairs.card = seconds.card := by
    refine card_nbij' (fun p => (p.2 : ℤ)) (fun q => ((q + j).toNat, q.toNat)) ?_ ?_ ?_ ?_
    · intro p hp
      change p ∈ pairs at hp
      change (p.2 : ℤ) ∈ seconds
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff]
      omega
    · intro q hq
      change q ∈ seconds at hq
      change ((q + j).toNat, q.toNat) ∈ pairs
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      simp only [pairs, mem_filter, mem_product, mem_range]
      omega
    · intro p hp
      change p ∈ pairs at hp
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      exact Prod.ext (by dsimp; omega) (by simp)
    · intro q hq
      change q ∈ seconds at hq
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      change (q.toNat : ℤ) = q
      omega
  have hends : max 0 (-j) ≤ min (L : ℤ) ((L : ℤ) - j) := by
    simp only [le_min_iff, max_le_iff]
    omega
  have hcardInt : (pairs.card : ℤ) = (L : ℤ) - |j| := by
    rw [hcard]
    change ((Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))).card : ℤ) = (L : ℤ) - |j|
    rw [Int.card_Ico_of_le _ _ hends]
    by_cases h : 0 ≤ j
    · rw [abs_of_nonneg h, max_eq_left (by omega), min_eq_right (by omega)]
      omega
    · rw [abs_of_neg (by omega : j < 0), max_eq_right (by omega), min_eq_left (by omega)]
  change (pairs.card : ℝ) = (L : ℝ) - |(j : ℝ)|
  exact_mod_cast hcardInt

lemma weighted_fejerSeries_mul (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    (L : ℂ) * weighted_fejerSeries L θ =
      ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ : ℝ) : ℂ) ^ 2 := by
  let difference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    (L : ℂ) * weighted_fejerSeries L θ =
        ∑ j ∈ Icc (-(L : ℤ)) L, ∑ _ ∈ (range L ×ˢ range L).filter (fun p => difference p = j),
          e ((j : ℝ) * θ) := by
      rw [weighted_fejerSeries, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hcount := weighted_fejer_difference_card L j hj
      have hsub : 0 ≤ (L : ℝ) - |(j : ℝ)| := by rw [← hcount]; positivity
      have hratio : 1 - |(j : ℝ)| / L = ((L : ℝ) - |(j : ℝ)|) / L := by
        rw [sub_div, div_self hLr.ne']
      have hweight : (L : ℝ) * fejerW L j =
          (((range L ×ˢ range L).filter (fun p => difference p = j)).card : ℝ) := by
        rw [fejerW, hratio, max_eq_right (div_nonneg hsub hLr.le), hcount]
        field_simp
      exact_mod_cast hweight
    _ = ∑ p ∈ range L ×ˢ range L, e ((difference p : ℝ) * θ) := by
      refine sum_fiberwise_of_maps_to' (s := range L ×ˢ range L) (t := Icc (-(L : ℤ)) L)
        (g := difference) (fun p hp => ?_) (fun j => e ((j : ℝ) * θ))
      simp only [mem_product, mem_range] at hp
      rw [mem_Icc]
      dsimp [difference]
      omega
    _ = _ := by
      rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [Fourier.conj_e, ← Fourier.e_add]
      congr 1
      push_cast [difference]
      ring

lemma weighted_fejerSeries_eq_norm_sq_div (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    weighted_fejerSeries L θ = ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ ^ 2 / (L : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    eq_div_iff (Nat.cast_ne_zero.mpr hL.ne'), mul_comm]
  exact weighted_fejerSeries_mul L hL θ

lemma fejerSeries_eq_ofReal (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    weighted_fejerSeries L θ = (fejerKernel L θ : ℂ) := by
  rw [weighted_fejerSeries_eq_norm_sq_div L hL, fejerKernel_eq_norm_sq_div L hL]

lemma fejer_energy_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (L : ℕ) (hL : 0 < L) :
    ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∑ r ∈ S, c r * e ((j : ℝ) * x r)‖ ^ 2 ≤
      ∑ r ∈ S, ∑ s ∈ S, ‖c r‖ * ‖c s‖ * fejerKernel L (x r - x s) := by
  let energy : ℝ :=
    ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∑ r ∈ S, c r * e ((j : ℝ) * x r)‖ ^ 2
  have hexpand : (energy : ℂ) =
      ∑ r ∈ S, ∑ s ∈ S, c r * (starRingEnd ℂ) (c s) * (fejerKernel L (x r - x s) : ℂ) := by
    calc
      (energy : ℂ) =
          ∑ j ∈ Icc (-(L : ℤ)) L, ∑ r ∈ S, ∑ s ∈ S,
            (c r * (starRingEnd ℂ) (c s)) *
              ((fejerW L j : ℂ) * e ((j : ℝ) * (x r - x s))) := by
        simp only [energy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine sum_congr rfl fun j _ => ?_
        rw [← Complex.mul_conj', map_sum, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [map_mul, Fourier.conj_e]
        have hphase : e ((j : ℝ) * x r) * e (-((j : ℝ) * x s)) =
            e ((j : ℝ) * (x r - x s)) := by
          rw [← Fourier.e_add]
          congr 1
          ring
        rw [← hphase]
        ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum, ← fejerSeries_eq_ofReal L hL]
        rfl
  calc
    energy = ‖(energy : ℂ)‖ :=
      (Complex.norm_of_nonneg (sum_nonneg fun j _ =>
        mul_nonneg (fejerW_nonneg L j) (sq_nonneg _))).symm
    _ = ‖∑ r ∈ S, ∑ s ∈ S, c r * (starRingEnd ℂ) (c s) * (fejerKernel L (x r - x s) : ℂ)‖ := by
      rw [hexpand]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_)
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (fejerKernel_nonneg _ _)]

lemma block_energy_le_fejer (M : ℕ) (hM : 2 ≤ M) (f : ℤ → ℂ) :
    ∑ m ∈ Ico M (2 * M), ‖f (m : ℤ)‖ ^ 2 ≤
      4 * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * ‖f (j + ((3 * M / 2 : ℕ) : ℤ))‖ ^ 2 := by
  let center : ℕ := 3 * M / 2
  let shift (m : ℕ) : ℤ := (m : ℤ) - (center : ℤ)
  let g (j : ℤ) : ℝ := fejerW (2 * M) j * ‖f (j + (center : ℤ))‖ ^ 2
  have hshift (m : ℕ) (hm : m ∈ Ico M (2 * M)) : -(M : ℤ) ≤ shift m ∧ shift m ≤ (M : ℤ) := by
    rw [mem_Ico] at hm
    dsimp [shift, center]
    omega
  have hsubset : (Ico M (2 * M)).image shift ⊆
      Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    have := hshift m hm
    rw [mem_Icc]
    omega
  have hinj : Function.Injective shift := by
    intro m m' h
    dsimp [shift] at h
    omega
  have hweight (m : ℕ) (hm : m ∈ Ico M (2 * M)) : 1 ≤ 4 * fejerW (2 * M) (shift m) := by
    have h := hshift m hm
    have habs : |(shift m : ℝ)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hL : 0 < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    have hhalf : |(shift m : ℝ)| / ((2 * M : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hL]
      push_cast
      linarith
    have hmax := le_max_right (0 : ℝ) (1 - |(shift m : ℝ)| / ((2 * M : ℕ) : ℝ))
    unfold fejerW
    linarith
  calc
    _ ≤ ∑ m ∈ Ico M (2 * M), 4 * g (shift m) := by
      refine sum_le_sum fun m hm => ?_
      dsimp [g]
      rw [show shift m + (center : ℤ) = (m : ℤ) by exact sub_add_cancel _ _, ← mul_assoc]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hweight m hm) (sq_nonneg ‖f (m : ℤ)‖)
    _ = 4 * ∑ j ∈ (Ico M (2 * M)).image shift, g j := by
      rw [mul_sum, sum_image hinj.injOn]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ =>
          mul_nonneg (fejerW_nonneg (2 * M) j) (sq_nonneg _))) (by norm_num)

noncomputable def fejerRowKernel (M N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    fejerKernel (2 * M) ((n : ℝ) * x - (n' : ℝ) * y)

lemma fejerRowKernel_nonneg (M N : ℕ) (x y : ℝ) : 0 ≤ fejerRowKernel M N x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg _ _

lemma fejerRowKernel_symm (M N : ℕ) (x y : ℝ) :
    fejerRowKernel M N x y = fejerRowKernel M N y x := by
  unfold fejerRowKernel
  rw [sum_comm]
  refine sum_congr rfl fun n' _ => sum_congr rfl fun n _ => ?_
  simpa only [neg_sub] using
    (fejerKernel_neg (2 * M) ((n : ℝ) * x - (n' : ℝ) * y)).symm

lemma fejer_schur {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (w : ι → ℝ)
    (hK : ∀ r s, 0 ≤ K r s) (hSymm : ∀ r s, K r s = K s r)
    (B : ℝ) (hB : ∀ r, ∑ s, K r s ≤ B) :
    ∑ r, ∑ s, w r * w s * K r s ≤ B * ∑ r, w r ^ 2 := by
  have hswap : (∑ r, ∑ s, w s ^ 2 * K r s) = ∑ r, ∑ s, w r ^ 2 * K r s := by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hSymm r s]
  calc
    _ ≤ ∑ r, ∑ s, (w r ^ 2 + w s ^ 2) / 2 * K r s := by
      refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w r - w s)]) (hK r s)
    _ = ((∑ r, ∑ s, w r ^ 2 * K r s) + (∑ r, ∑ s, w s ^ 2 * K r s)) / 2 := by
      simp_rw [div_mul_eq_mul_div₀, add_mul, ← sum_div, sum_add_distrib]
    _ = ∑ r, w r ^ 2 * ∑ s, K r s := by
      rw [hswap]
      simp only [mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB r) (sq_nonneg _)

lemma fejer_dual_energy_le {ι : Type*} [Fintype ι] (b : ℕ → ℂ) (M N : ℕ) (hM : 2 ≤ M)
    (Bb : ℝ) (hb : ∀ n, ‖b n‖ ≤ Bb) (α : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (hB : ∀ r, ∑ s, fejerRowKernel M N (α r) (α s) ≤ B) :
    ∑ m ∈ Ico M (2 * M),
      ‖∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r))‖ ^ 2 ≤
      4 * Bb ^ 2 * (B * ∑ r, ‖c r‖ ^ 2) := by
  let S : Finset (ι × ℕ) := univ ×ˢ Ico N (2 * N)
  let x (p : ι × ℕ) : ℝ := (p.2 : ℝ) * α p.1
  let u (m : ℤ) : ℂ := ∑ p ∈ S, (c p.1 * b p.2) * e ((m : ℝ) * x p)
  let center : ℕ := 3 * M / 2
  let cShift (p : ι × ℕ) : ℂ := (c p.1 * b p.2) * e ((center : ℝ) * x p)
  have hL : 0 < 2 * M := by omega
  have hBb : 0 ≤ Bb := (norm_nonneg _).trans (hb 0)
  have huNat (m : ℕ) :
      u (m : ℤ) = ∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r)) := by
    simp only [u, S, x, sum_product, Int.cast_natCast, mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← mul_assoc (m : ℝ) (n : ℝ)]
  have huShift (j : ℤ) :
      u (j + (center : ℤ)) = ∑ p ∈ S, cShift p * e ((j : ℝ) * x p) := by
    unfold u cShift
    refine sum_congr rfl fun p _ => ?_
    simp only [Int.cast_add, Int.cast_natCast, add_mul, Fourier.e_add]
    ring
  have hcShift (p : ι × ℕ) : ‖cShift p‖ = ‖c p.1‖ * ‖b p.2‖ := by
    simp [cShift, norm_e]
  let K (r s : ι) := fejerRowKernel M N (α r) (α s)
  have hgroup :
      (∑ p ∈ S, ∑ q ∈ S, ‖c p.1‖ * ‖c q.1‖ * fejerKernel (2 * M) (x p - x q)) =
        ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * K r s := by
    simp only [S, x, sum_product]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [K, fejerRowKernel, mul_sum]
  simp_rw [← huNat]
  calc
    _ ≤ 4 * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * ‖u (j + (center : ℤ))‖ ^ 2 :=
      block_energy_le_fejer M hM u
    _ ≤ 4 * ∑ p ∈ S, ∑ q ∈ S, ‖cShift p‖ * ‖cShift q‖ * fejerKernel (2 * M) (x p - x q) := by
      simp_rw [huShift]
      exact mul_le_mul_of_nonneg_left (fejer_energy_le S cShift x (2 * M) hL) (by norm_num)
    _ ≤ 4 * (Bb ^ 2 *
        ∑ p ∈ S, ∑ q ∈ S, ‖c p.1‖ * ‖c q.1‖ * fejerKernel (2 * M) (x p - x q)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [mul_sum]
      refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      rw [hcShift, hcShift, pow_two, mul_mul_mul_comm, mul_right_comm _ (‖b p.2‖ * ‖b q.2‖)]
      rw [mul_comm (Bb * Bb)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (norm_nonneg _) hBb)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fejerKernel_nonneg _ _))
    _ = 4 * Bb ^ 2 * (∑ r, ∑ s, ‖c r‖ * ‖c s‖ * K r s) := by rw [hgroup]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fejer_schur K (fun r => ‖c r‖) (fun r s => fejerRowKernel_nonneg M N (α r) (α s))
        (fun r s => fejerRowKernel_symm M N (α r) (α s)) B hB) (by positivity)

theorem fejer_bilinear_sieve {ι : Type*} [Fintype ι] (a b : ℕ → ℂ) (M N : ℕ)
    (hM : 2 ≤ M) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb)
    (α : ι → ℝ) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ r, ∑ s, ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
      fejerKernel (2 * M) ((n : ℝ) * α r - (n' : ℝ) * α s) ≤ B) :
    ∑ r, ‖bilinSum a b M N (α r)‖ ^ 2 ≤ 4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * B := by
  let T (r : ι) : ℂ := bilinSum a b M N (α r)
  let c (r : ι) : ℂ := (starRingEnd ℂ) (T r)
  let u (m : ℕ) : ℂ := ∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r))
  let total : ℝ := ∑ r, ‖T r‖ ^ 2
  have htotal : 0 ≤ total := sum_nonneg fun _ _ => sq_nonneg _
  have hdual : (total : ℂ) = ∑ m ∈ Ico M (2 * M), a m * u m := by
    calc
      (total : ℂ) = ∑ r, c r * T r := by
        simp only [total, Complex.ofReal_sum, Complex.ofReal_pow, c, Complex.conj_mul']
      _ = _ := by
        simp only [T, bilinSum, u, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
        ring
  have hcoeff : ∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2 ≤ (M : ℝ) * Ba ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ Ico M (2 * M), Ba ^ 2 :=
        sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_dyadic_block]
  have henergy : ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 ≤ 4 * Bb ^ 2 * (B * total) := by
    simpa only [u, c, Complex.norm_conj, total] using
      fejer_dual_energy_le b M N hM Bb hb α c B hB
  have htotalSq : total ^ 2 ≤ (4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * B) * total := by
    calc
      total ^ 2 = ‖∑ m ∈ Ico M (2 * M), a m * u m‖ ^ 2 := by
        rw [← hdual, Complex.norm_of_nonneg htotal]
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ * ‖u m‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [norm_mul] using norm_sum_le (Ico M (2 * M)) (fun m => a m * u m)) 2
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2) * ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (M : ℝ) * Ba ^ 2 * (4 * Bb ^ 2 * (B * total)) :=
        mul_le_mul hcoeff henergy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  change total ≤ _
  by_cases ht : total = 0
  · rw [ht]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htotalSq)
      (lt_of_le_of_ne htotal (Ne.symm ht))

lemma grid_correlation (A : Finset ℤ) (D : ℤ) (P : ℕ)
    (hA : A ⊆ Icc 0 D) (h : ℤ) (hsize : D + |h| < (P : ℤ)) :
    ∑ k ∈ range P, ((‖gridFourier A P k‖ ^ 2 : ℝ) : ℂ) * e (-((h : ℝ) * k / P)) =
      (P : ℂ) * (diffCount A h : ℂ) := by
  by_cases hP : 0 < P
  · have horth := Fourier.kernel_sum P hP A A (fun _ => 1) (fun _ => 1)
      (fun x k => e ((x : ℝ) * k / P))
      (fun y k => (starRingEnd ℂ) (e ((y : ℝ) * k / P)))
      (fun k => e (-((h : ℝ) * k / P))) (fun x y => x - y - h) (by
        intro x y k
        rw [Fourier.conj_e, ← Fourier.e_add, ← Fourier.e_add]
        congr 1
        push_cast
        ring)
    calc
      _ = ∑ k ∈ range P, (∑ x ∈ A, e ((x : ℝ) * k / P)) *
          (∑ y ∈ A, (starRingEnd ℂ) (e ((y : ℝ) * k / P))) * e (-((h : ℝ) * k / P)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← map_sum, Complex.ofReal_pow, ← Complex.mul_conj', gridFourier]
      _ = ∑ x ∈ A, ∑ y ∈ A, if (P : ℤ) ∣ x - y - h then (P : ℂ) else 0 := by
        simpa only [one_mul] using horth
      _ = ∑ p ∈ A ×ˢ A, if p.1 - p.2 = h then (P : ℂ) else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have hx' := mem_Icc.mp (hA hx)
        have hy' := mem_Icc.mp (hA hy)
        have hwrap : (P : ℤ) ∣ x - y - h ↔ x - y = h := by
          constructor
          · intro hdvd
            have hz : x - y - h = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              have hh₁ := le_abs_self h
              have hh₂ := neg_le_abs h
              omega
            omega
          · intro hh
            rw [hh, sub_self]
            exact dvd_zero _
        simp only [hwrap]
      _ = _ := by
        rw [← sum_filter]
        simp [diffCount, nsmul_eq_mul, mul_comm]
  · have hzero : P = 0 := by omega
    simp [hzero]

theorem weightedRow_identity (A : Finset ℤ) (D : ℤ) (P M N : ℕ)
    (hA : A ⊆ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N)
    (γ : ℝ) (n' : ℕ) (hn' : n' ∈ Ico N (2 * N)) :
    ∑ k ∈ range P, ‖gridFourier A P k‖ ^ 2 *
        fejerKernel (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
      (P : ℝ) * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * (diffCount A (j * n') : ℝ) * (e ((j : ℝ) * γ)).re := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  have hprod (j : ℤ) (hj : j ∈ J) : |j * (n' : ℤ)| ≤ 4 * (M : ℤ) * (N : ℤ) := by
    have hj' := abs_le.mpr (mem_Icc.mp hj)
    have hn'pos : 0 < (n' : ℤ) := by
      have := (mem_Ico.mp hn').1
      omega
    have hn'le : (n' : ℤ) ≤ ((2 * N : ℕ) : ℤ) := by exact_mod_cast (mem_Ico.mp hn').2.le
    rw [abs_mul, abs_of_pos hn'pos]
    calc
      _ ≤ ((2 * M : ℕ) : ℤ) * ((2 * N : ℕ) : ℤ) :=
        mul_le_mul hj' hn'le hn'pos.le (by positivity)
      _ = _ := by push_cast; ring
  have hcomplex :
      ∑ k ∈ range P, ((‖gridFourier A P k‖ ^ 2 : ℝ) : ℂ) *
          weighted_fejerSeries (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
        (P : ℂ) * ∑ j ∈ J, (fejerW (2 * M) j : ℂ) *
          (diffCount A (j * n') : ℂ) * e ((j : ℝ) * γ) := by
    calc
      _ = ∑ k ∈ range P, ∑ j ∈ J, ((fejerW (2 * M) j : ℂ) * e ((j : ℝ) * γ)) *
          (((‖gridFourier A P k‖ ^ 2 : ℝ) : ℂ) * e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P))) := by
        simp only [weighted_fejerSeries, mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        have hphase : e ((j : ℝ) * (γ - (n' : ℝ) * ((k : ℝ) / P))) =
            e ((j : ℝ) * γ) * e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P)) := by
          rw [← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [hphase]
        ring
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, grid_correlation A D P hA _ (by linarith only [hprod j hj, hP])]
        ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, zero_add, sub_zero, weighted_fejerSeries_re] using
    congrArg Complex.re hcomplex

theorem weightedRow_grid_identity (A : Finset ℤ) (D : ℤ) (P M N : ℕ)
    (hA : A ⊆ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N) (α : ℝ) :
    ∑ k ∈ range P, ‖gridFourier A P k‖ ^ 2 *
        (∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
          fejerKernel (2 * M) ((n : ℝ) * α - (n' : ℝ) * ((k : ℝ) / P))) =
      (P : ℝ) * weightedRow A M N α := by
  simp only [weightedRow, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n' hn' => ?_
  simpa only [mul_assoc, mul_sum] using
    weightedRow_identity A D P M N hA hP hN ((n : ℝ) * α) n' hn'

theorem weighted_schur (A : Finset ℤ) (D : ℤ) (P M N : ℕ)
    (hA : A ⊆ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ))
    (hM : 2 ≤ M) (hN : 1 ≤ N) (E : Finset ℕ) (hE : E ⊆ range P)
    (η W : ℝ) (hη : 0 < η) (hW : 0 ≤ W) (hAne : A.Nonempty)
    (hSpec : ∀ k ∈ E, η * (A.card : ℝ) ≤ ‖gridFourier A P k‖)
    (hRow : ∀ k ∈ E, weightedRow A M N ((k : ℝ) / P) ≤ W)
    (a b : ℕ → ℂ) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb) :
    ∑ k ∈ E, ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2 ≤
      4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * (P : ℝ) * W / (η * (A.card : ℝ)) ^ 2 := by
  let α (k : E) : ℝ := ((k : ℕ) : ℝ) / P
  let C : ℝ := (η * (A.card : ℝ)) ^ 2
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hAne
  have hC : 0 < C := by dsimp [C]; positivity
  have hrows (r : E) :
      ∑ s : E, fejerRowKernel M N (α r) (α s) ≤ (P : ℝ) * W / C := by
    rw [le_div_iff₀ hC]
    calc
      _ = ∑ k ∈ E, C * fejerRowKernel M N (α r) ((k : ℝ) / P) := by
        rw [mul_comm, mul_sum]
        exact E.sum_coe_sort (fun k => C * fejerRowKernel M N (α r) ((k : ℝ) / P))
      _ ≤ ∑ k ∈ E, ‖gridFourier A P k‖ ^ 2 *
          fejerRowKernel M N (α r) ((k : ℝ) / P) := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (fejerRowKernel_nonneg _ _ _ _)
        exact pow_le_pow_left₀ (by positivity) (hSpec k hk) 2
      _ ≤ ∑ k ∈ range P, ‖gridFourier A P k‖ ^ 2 *
          fejerRowKernel M N (α r) ((k : ℝ) / P) :=
        sum_le_sum_of_subset_of_nonneg hE (fun k _ _ =>
          mul_nonneg (sq_nonneg _) (fejerRowKernel_nonneg _ _ _ _))
      _ = (P : ℝ) * weightedRow A M N (α r) :=
        weightedRow_grid_identity A D P M N hA hP hN (α r)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRow r r.property) (Nat.cast_nonneg P)
  have hB : 0 ≤ (P : ℝ) * W / C := by positivity
  have hsieve := fejer_bilinear_sieve a b M N hM Ba Bb ha hb α _ hB hrows
  change (∑ r : E, (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2) r) ≤ _ at hsieve
  rw [E.sum_coe_sort (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2)] at hsieve
  simpa only [C, div_eq_mul_inv, mul_assoc] using hsieve

lemma diffCount_zero (A : Finset ℤ) : diffCount A 0 = A.card := by
  have hdiag : (A ×ˢ A).filter (fun p => p.1 - p.2 = 0) = A.diag := by
    ext p
    simp only [mem_filter, mem_product, sub_eq_zero, mem_diag]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp, he ▸ hp⟩, he⟩
  rw [diffCount, hdiag, diag_card]

lemma dirBlock_zero (N : ℕ) : dirBlock N 0 = (N : ℂ) := by
  simp only [dirBlock, mul_zero, weighted_e_zero, sum_const, nsmul_eq_mul, mul_one, card_dyadic_block]

def dividingPairs (A : Finset ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ (n : ℤ) ∣ p.1 - p.2)

lemma sum_tripleSet {R : Type*} [AddCommMonoid R] (A : Finset ℤ) (N : ℕ)
    (f : (ℤ × ℤ) × ℕ → R) :
    ∑ t ∈ tripleSet A N, f t =
      ∑ n ∈ Ico N (2 * N), ∑ p ∈ dividingPairs A n, f (p, n) := by
  simp only [tripleSet, dividingPairs, sum_filter, sum_product_right]

lemma quotient_fiber (A : Finset ℤ) (n : ℕ) (hn : 0 < n) (j : ℤ) (hj : j ≠ 0) :
    (dividingPairs A n).filter (fun p => (p.1 - p.2) / (n : ℤ) = j) =
      (A ×ˢ A).filter (fun p => p.1 - p.2 = j * n) := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  ext p
  simp only [dividingPairs, mem_filter]
  constructor
  · rintro ⟨⟨hp, _, hdvd⟩, hquot⟩
    refine ⟨hp, ?_⟩
    rw [← hquot, Int.ediv_mul_cancel hdvd]
  · rintro ⟨hp, hdiff⟩
    have hne : p.1 ≠ p.2 := by
      intro he
      rw [he, sub_self] at hdiff
      exact (mul_ne_zero hj hnz) hdiff.symm
    refine ⟨⟨hp, hne, ⟨j, ?_⟩⟩, ?_⟩
    · rw [hdiff, mul_comm]
    · rw [hdiff, Int.mul_ediv_cancel _ hnz]

lemma sum_nonzero_differences_le (A : Finset ℤ) (n : ℕ) (hn : 0 < n)
    (J : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ J.erase 0, (diffCount A (j * n) : ℝ) * f j ≤
      ∑ p ∈ dividingPairs A n, f ((p.1 - p.2) / (n : ℤ)) := by
  let quotient (p : ℤ × ℤ) := (p.1 - p.2) / (n : ℤ)
  calc
    _ = ∑ j ∈ J.erase 0, ∑ _ ∈ (dividingPairs A n).filter (fun p => quotient p = j), f j := by
      refine sum_congr rfl fun j hj => ?_
      change _ = ∑ _ ∈ (dividingPairs A n).filter (fun p => (p.1 - p.2) / (n : ℤ) = j), f j
      rw [quotient_fiber A n hn j (mem_erase.mp hj).1, sum_const, nsmul_eq_mul, diffCount]
    _ = ∑ p ∈ (dividingPairs A n).filter (fun p => quotient p ∈ J.erase 0), f (quotient p) :=
      sum_fiberwise_eq_sum_filter' (dividingPairs A n) (J.erase 0) quotient f
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hf (quotient p))

lemma weightedRow_le_blockNorms (A : Finset ℤ) (M N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    weightedRow A M N α ≤ (N : ℝ) * ((N : ℝ) * (A.card : ℝ)) +
      ∑ t ∈ tripleSet A N,
        ‖dirBlock N ((((t.1.1 - t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α)‖ := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  let U (j : ℤ) := dirBlock N ((j : ℝ) * α)
  have hrow : weightedRow A M N α =
      ∑ n ∈ Ico N (2 * N), ∑ j ∈ J, fejerW (2 * M) j * (diffCount A (j * n) : ℝ) * (U j).re := by
    unfold weightedRow
    rw [sum_comm]
    refine sum_congr rfl fun n' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [U, dirBlock, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) * ((j : ℝ) * α) = (j : ℝ) * n * α by ring]
  have hJ0 : (0 : ℤ) ∈ J := by
    change (0 : ℤ) ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
    rw [mem_Icc]
    omega
  have hdiag (n : ℕ) : fejerW (2 * M) 0 * (diffCount A (0 * n) : ℝ) * (U 0).re =
      (N : ℝ) * (A.card : ℝ) := by
    simp [U, fejerW, diffCount_zero, dirBlock_zero, mul_comm]
  rw [hrow, sum_tripleSet]
  calc
    _ ≤ ∑ n ∈ Ico N (2 * N), ((N : ℝ) * (A.card : ℝ) +
        ∑ p ∈ dividingPairs A n, ‖U ((p.1 - p.2) / (n : ℤ))‖) := by
      refine sum_le_sum fun n hn => ?_
      have hnpos : 0 < n := hN.trans (mem_Ico.mp hn).1
      rw [← add_sum_erase _ _ hJ0, hdiag]
      refine add_le_add le_rfl ((sum_le_sum fun j _ => ?_).trans
        (sum_nonzero_differences_le A n hnpos J (fun j => ‖U j‖) (fun _ => norm_nonneg _)))
      have hW : fejerW (2 * M) j * (U j).re ≤ ‖U j‖ :=
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (fejerW_nonneg _ _)).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (fejerW_le_one (2 * M) j) (norm_nonneg (U j)))
      calc
        _ = (diffCount A (j * n) : ℝ) * (fejerW (2 * M) j * (U j).re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_dyadic_block]

theorem weightedRow_bound (A : Finset ℤ) (M N : ℕ) (hN : 1 ≤ N) (Λ : ℝ) (hΛ : 0 < Λ) (α : ℝ) :
    weightedRow A M N α ≤
      (N : ℝ) * ((N : ℝ) * (A.card : ℝ) + (fineTriples A N α (Λ / (N : ℝ))).card +
        ((tripleSet A N).card : ℝ) / (2 * Λ)) := by
  let θ (t : (ℤ × ℤ) × ℕ) := (((t.1.1 - t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
  let close (t : (ℤ × ℤ) × ℕ) : Prop := |θ t - round (θ t)| ≤ Λ / (N : ℝ)
  have hFine : (tripleSet A N).filter close = fineTriples A N α (Λ / (N : ℝ)) := by
    ext t
    simp only [fineTriples, mem_filter, close, θ]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcut : 0 < Λ / (N : ℝ) := div_pos hΛ hNr
  have hfar (t : (ℤ × ℤ) × ℕ) (ht : ¬ close t) :
      ‖dirBlock N (θ t)‖ ≤ (N : ℝ) / (2 * Λ) := by
    have hdist : Λ / (N : ℝ) < |θ t - round (θ t)| := lt_of_not_ge ht
    have hne : θ t - round (θ t) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hdist
      exact (not_lt_of_ge hcut.le) hdist
    calc
      _ ≤ 1 / (2 * |θ t - round (θ t)|) := dirBlock_norm_le_inv N (θ t) hne
      _ ≤ 1 / (2 * (Λ / (N : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hdist.le (by norm_num))
      _ = _ := by field_simp
  have hnorms : ∑ t ∈ tripleSet A N, ‖dirBlock N (θ t)‖ ≤
      (N : ℝ) * (fineTriples A N α (Λ / (N : ℝ))).card +
        ((N : ℝ) / (2 * Λ)) * (tripleSet A N).card := by
    rw [← sum_filter_add_sum_filter_not (tripleSet A N) close]
    refine add_le_add ?_ ?_
    · calc
        _ ≤ ∑ _ ∈ (tripleSet A N).filter close, (N : ℝ) :=
          sum_le_sum fun t _ => dirBlock_norm_le N (θ t)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm, hFine]
    · calc
        _ ≤ ∑ _ ∈ (tripleSet A N).filter (fun t => ¬ close t), (N : ℝ) / (2 * Λ) :=
          sum_le_sum fun t ht => hfar t (mem_filter.mp ht).2
        _ = ((N : ℝ) / (2 * Λ)) * ((tripleSet A N).filter (fun t => ¬ close t)).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
          (by positivity)
  calc
    _ ≤ (N : ℝ) * ((N : ℝ) * (A.card : ℝ)) + ∑ t ∈ tripleSet A N, ‖dirBlock N (θ t)‖ :=
      weightedRow_le_blockNorms A M N hN α
    _ ≤ (N : ℝ) * ((N : ℝ) * (A.card : ℝ)) +
        ((N : ℝ) * (fineTriples A N α (Λ / (N : ℝ))).card +
          ((N : ℝ) / (2 * Λ)) * (tripleSet A N).card) := add_le_add le_rfl hnorms
    _ = _ := by ring

theorem tripleSet_card_le (A : Finset ℤ) (D : ℤ) (N Dv : ℕ) (hA : A ⊆ Icc 0 D)
    (hDv : ∀ h : ℤ, 1 ≤ |h| → |h| ≤ D →
      ((Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ h)).card ≤ Dv) :
    (tripleSet A N).card ≤ Dv * A.card ^ 2 := by
  calc
    _ = ∑ p ∈ A ×ˢ A,
        ((Ico N (2 * N)).filter (fun n : ℕ => p.1 ≠ p.2 ∧ (n : ℤ) ∣ p.1 - p.2)).card := by
      simp only [tripleSet, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ A ×ˢ A, Dv := by
      refine sum_le_sum fun p hp => ?_
      by_cases he : p.1 = p.2
      · simp [he]
      · have hsub :
            (Ico N (2 * N)).filter (fun n : ℕ => p.1 ≠ p.2 ∧ (n : ℤ) ∣ p.1 - p.2) ⊆
              (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ p.1 - p.2) := by
          intro n hn
          obtain ⟨hn', _, hdvd⟩ := mem_filter.mp hn
          exact mem_filter.mpr ⟨hn', hdvd⟩
        have hx := mem_Icc.mp (hA (mem_product.mp hp).1)
        have hy := mem_Icc.mp (hA (mem_product.mp hp).2)
        refine (card_le_card hsub).trans (hDv (p.1 - p.2) ?_ ?_)
        · have hpos := abs_pos.mpr (sub_ne_zero.mpr he)
          omega
        · rw [abs_le]
          omega
    _ = _ := by simp [sum_const, card_product, pow_two, mul_comm]

end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PeriodClosing (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def tripleQuot (t : (ℤ × ℤ) × ℕ) : ℤ := (t.1.1 - t.1.2) / (t.2 : ℤ)

end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

def fineWidth (X N : ℕ) (p : PSExponents := fixedExponents) : ℝ := Λ X p / (N : ℝ)

def chosenArc (X k : ℕ) : {d : ArcData // 3 ≤ X → Arc (Q X) (α_k X k) d} :=
  Classical.choice <| by
    by_cases hX : 3 ≤ X
    · have hQ : 0 < Q X := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr
        (show 1 ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)))
      obtain ⟨q, n, β, i, hq, hqQ, hn, hβ, hα⟩ := Exc.exists_approx (α_k X k) hQ
      exact ⟨⟨⟨q, n, β, i⟩, fun _ => ⟨hq, hqQ, hn, hβ, hα⟩⟩⟩
    · exact ⟨⟨⟨1, 0, 0, 0⟩, fun h => (hX h).elim⟩⟩

def B_k (X k : ℕ) : ℝ := B X (chosenArc X k).val

def Spec (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (grid (P X)).filter fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖

def ℋ (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (Spec X A p).filter fun k => B₀ X p ≤ B_k X k

def Admissible (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : Prop :=
  2 ≤ T.M ∧ 1 ≤ T.N ∧ T.M * T.N ≤ Y X ∧
    x X ^ r p ≤ (T.N : ℝ) ∧ (T.N : ℝ) ≤ m A * x X ^ (-p.s) ∧
    (∀ h i : ℕ, ‖T.a h i‖ ≤ Bcoef X p ∧ ‖T.b h i‖ ≤ Bcoef X p) ∧
    (∑ h ∈ range (U_N T.N), modeWeight T.N h) ≤ Bcoef X p

def pieceRow (X : ℕ) (A : Finset ℕ) (T : Piece) (k : ℕ) : ℝ :=
  weightedRow (Aℤ A) T.M T.N (α_k X k)

def W_T (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : ℝ :=
  v X p * (T.N : ℝ) * (m A) ^ 2

def 𝒢_T (X : ℕ) (A : Finset ℕ) (T : Piece) (E : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ℕ :=
  E.filter fun k => W_T X A T p ≤ pieceRow X A T k

def witnessCount (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) : ℕ :=
  (Θ.filter fun k => torusDist ((h : ℝ) * gridPoint modulus k) ≤ width).card

def commonTriples (X : ℕ) (A : Finset ℕ) (N : ℕ) (Θ : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ((ℤ × ℤ) × ℕ) :=
  (tripleSet (Aℤ A) N).filter fun t =>
    ω X p * Θ.card ≤ (witnessCount (P X) Θ (tripleQuot t) (fineWidth X N p) : ℝ)

def commonQuotients (X : ℕ) (A : Finset ℕ) (N : ℕ) (Θ : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ℤ :=
  (commonTriples X A N Θ p).image tripleQuot

def ps_grid_norm : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    gridMean (P X) (grid (P X)) (F X) ≤ x X ^ (1 + ξ p / 2)

def ps_box_discard : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (box : Box X) (k : ℕ), box.U ≤ Y X → k < P X → B₀ X p ≤ B_k X k →
      ((box.U : ℝ) ≤ x X ^ u p ∨
        ∃ i : Fin (box.j + box.j), box.j ≤ i.val ∧ x X ^ b p ≤ (box.D i : ℝ)) →
      ‖box.val (α_k X k)‖ ≤ V X p

def ps_group_lengths : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (l : ℕ) (length : Fin l → ℕ), 1 ≤ l → l ≤ 8 →
      (∀ i, 1 ≤ length i ∧ (length i : ℝ) ≤ x X ^ b p) →
      x X ^ u p < ∏ i, (length i : ℝ) →
      ∃ I : Finset (Fin l), I.Nonempty ∧ Iᶜ.Nonempty ∧
        x X ^ r p ≤ (∏ i ∈ I, (length i : ℝ)) ∧
        (∏ i ∈ I, (length i : ℝ)) ≤ x X ^ u p ∧ 2 ≤ ∏ i ∈ Iᶜ, length i

def rankSlack (c : ℝ) : ℝ := rangeGap c / 20
def highShell (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (ℋ X A p).filter fun k => 2 * V X p ≤ ‖F X (α_k X k)‖

def ps_unit_on_shell : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k d : ℕ, k < P X → B₀ X p ≤ B_k X k → 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + 2 * ξ p)

end
end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset

def GTargets (X : ℕ) (A : Finset ℕ) (p : PSExponents) : Prop :=
  (∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) ∧ A.card = ⌈x X ^ a p⌉₊

namespace GeneralTargets

noncomputable section

def coefficientSaving (p : PSExponents) : ℝ := ξ p / 4

def gapSize (X : ℕ) (p : PSExponents) : ℝ := x X ^ (1 - coefficientSaving p)

def CoeffGap (X : ℕ) (A : Finset ℕ) (level : ℝ) : Prop :=
  (∀ n ∈ A, level ≤ (addCount (f X) (f X) (Y X) n).re) ∨
  (∀ n ∈ A, (addCount (f X) (f X) (Y X) n).re ≤ -level)

def goodCount (X : ℕ) (p : PSExponents) : ℝ :=
  (P X : ℝ) * x X ^ (-1 / 2 - 3 * ξ p - coefficientSaving p) / 16

def ShellBounds (X : ℕ) (A : Finset ℕ) (p : PSExponents) : Prop :=
  ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) ∧
  ∀ k ∈ ℋ X A p, ‖Sg X (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

def ShellMass : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, GTargets X A p → CoeffGap X A (gapSize X p) →
      ShellBounds X A p ∧ gapSize X p / 4 ≤ gridMean (P X) (ℋ X A p) (F X)

def BoxRectangles : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (box : Box X), x X ^ a p ≤ m A →
      x X ^ u p < (box.U : ℝ) → box.U ≤ Y X → (∀ i, (box.D i : ℝ) ≤ x X ^ b p) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, box.val α = ∑ i, (T i).val α

def BoxPackage : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, x X ^ a p ≤ m A → ShellBounds X A p →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X A (T i) p) ∧
        gridMean (P X) (ℋ X A p) (residual X T) ≤ gapSize X p / 256

def GoodPiece : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), GTargets X A p → ShellBounds X A p → E ⊆ ℋ X A p →
      gapSize X p / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X A T p ∧ goodCount X p ≤ ((𝒢_T X A T E p).card : ℝ)

def HighShell : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, x X ^ a p ≤ m A → ShellBounds X A p →
      gapSize X p / 4 ≤ gridMean (P X) (ℋ X A p) (F X) →
      gapSize X p / 8 ≤ gridMean (P X) (highShell X A p) (F X) ∧
      ∀ k ∈ highShell X A p, ∀ d : ℕ, 1 ≤ d → d ≤ X → V X p ≤ ‖stepError X d (α_k X k)‖

lemma target_card_lower {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    x X ^ a p ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

lemma gapSize_pos {X : ℕ} (hx : 0 < x X) (p : PSExponents) : 0 < gapSize X p :=
  Real.rpow_pos_of_pos hx _

lemma mass_budget {X : ℕ} (p : PSExponents) (hx : 0 < x X) {C K loss : ℝ} (hK : 0 < K)
    (h : C * K ≤ x X ^ (loss - coefficientSaving p)) :
    C * x X ^ (1 - loss) ≤ gapSize X p / K := by
  apply (le_div_iff₀ hK).mpr
  calc
    _ = (C * K) * x X ^ (1 - loss) := by ring
    _ ≤ x X ^ (loss - coefficientSaving p) * x X ^ (1 - loss) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, gapSize]; congr 1; ring

lemma dyadic_card (X : ℕ) : (Icc X (2 * X)).card = X + 1 := by
  rw [Nat.card_Icc]
  omega

lemma dyadic_bound_of_eventually {B : ℕ → Finset ℕ} {θ C : ℝ} {X₁ : ℕ}
    (hB : ∀ X, B X ⊆ Icc X (2 * X)) (hθ : 0 ≤ θ) (hC : 0 < C)
    (h : ∀ X, 3 ≤ X → X₁ ≤ X → ((B X).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 3 ≤ X → ((B X).card : ℝ) ≤ C' * (X : ℝ) ^ θ := by
  refine ⟨max C ((X₁ : ℝ) + 1), hC.trans_le (le_max_left _ _), ?_⟩
  intro X hX
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hpow : 1 ≤ (X : ℝ) ^ θ := Real.one_le_rpow hx hθ
  by_cases hlarge : X₁ ≤ X
  · exact (h X hX hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hpow))
  · calc
      _ ≤ ((Icc X (2 * X)).card : ℝ) := Nat.cast_le.mpr (card_le_card (hB X))
      _ = (X : ℝ) + 1 := by rw [dyadic_card, Nat.cast_add, Nat.cast_one]
      _ ≤ (X₁ : ℝ) + 1 := by
        have hcast : (X : ℝ) ≤ (X₁ : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [hcast]
      _ ≤ max C ((X₁ : ℝ) + 1) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end
end GeneralTargets
end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ModelCountAux1 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.ModelCount

open Finset

lemma l2_count_bound (N d1 d2 : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ)
      - (N : ℝ) * gterm d1 d2 0| ≤ 1 := by
  have hset : (Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)
      = {x ∈ Ioc 0 N | x ≡ 0 [MOD d1] ∧ x ≡ 0 [MOD d2]} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
    · rintro ⟨⟨hm0, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
  rw [hset]
  have hb := card_pair_bound 0 N d1 d2 0 h1 h2 (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at hb
  exact hb

lemma model_norm_sq (Q0 m : ℕ) : ‖model Q0 m‖ ^ 2 = modelR Q0 m * modelR Q0 m := by
  unfold model
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

theorem model_l2_approx (Q0 N : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    |∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 - (N : ℝ) * sing Q0 0| ≤ 1 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m _ => model_norm_sq Q0 m]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => m) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 0) (N : ℝ) 1 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact l2_count_bound N d1 d2 (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

end Goldbach.ModelCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ModelCount (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

theorem modelL2Bound : ModelL2Bound := by
  intro Q0 N Wm _ hW
  have happ := ModelCount.model_l2_approx Q0 N Wm hW
  rw [ModelCount.sing_zero] at happ
  have h1 := (abs_le.mp happ).2
  have h2 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

theorem selbergGLog : SelbergGLog :=
  ⟨3, by norm_num, fun Q0 hQ => ModelCount.selbergG_le Q0 hQ⟩

end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingShellAuxFourier (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.PowerSavingShell

open Finset
open scoped Classical

lemma P_pos (X : ℕ) : 0 < (P X : ℝ) :=
  Nat.cast_pos.mpr ((Nat.zero_le (2 * Y X)).trans_lt (twice_Y_lt_P X))

lemma full_grid_mean (X : ℕ) :
    gridMean (P X) (grid (P X)) (F X) = ∑ n ∈ Icc 1 (Y X), ‖f X n‖ ^ 2 := by
  have hY : Y X < P X := by have := twice_Y_lt_P X; omega
  unfold gridMean grid gridPoint F
  rw [Fourier.parseval_expSum _ _ _ hY, mul_div_cancel_left₀ _ (P_pos X).ne']

lemma gridMean_filter_add (M : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    gridMean M (E.filter pred) Z + gridMean M (E.filter (fun k => ¬pred k)) Z =
      gridMean M E Z := by
  unfold gridMean
  rw [← add_div, sum_filter_add_sum_filter_not]

end Goldbach.PowerSavingShell

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingShell (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset PowerSavingShell
open scoped Classical

theorem ps_grid_norm_of (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_grid_norm := by
  intro p
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let E := 4 * (Real.log 4 + 4) + 4 * C + 36
  have hlog4 := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  have hE : 0 < E := by dsimp [E]; positivity
  have hξ : 0 < ξ p / 2 := div_pos (xi_pos p) (by norm_num)
  obtain ⟨X₁, hX₁, hBudget⟩ := hLog E (ξ p / 2) 4 hξ
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hL : L X ≤ L X ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 4)
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hR := cutoff_pos hX1
  have hRle := cutoff_le_sqrt hX1
  have hRlog : 1 + Real.log (Q₀ X : ℝ) ≤ L X :=
    one_add_log_le_L hR (hRle.trans ((Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX1))).trans (by
      linarith only [hx])))
  have hR2 : (Q₀ X : ℝ) ^ 2 ≤ x X :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2).trans_eq (Real.sq_sqrt hx.le)
  have hW2 : W X ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold W weightBound; positivity) (weight_le hX1) 2).trans_eq (by ring)
  have hError : 2 * ((Q₀ X : ℝ) * W X) ^ 2 ≤ 18 * x X * L X ^ 4 := by
    rw [mul_pow]
    calc
      _ ≤ 2 * (x X * (9 * L X ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) hx.le) (by norm_num)
      _ = _ := by ring
  have hPrime : ∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2 ≤ 2 * (Real.log 4 + 4) * x X * L X ^ 4 := by
    have hlog : Real.log (Y X : ℝ) ≤ L X ^ 4 := by
      rw [hY]
      exact (show Real.log (2 * x X) ≤ L X by unfold L; linarith).trans hL
    calc
      _ ≤ (Real.log 4 + 4) * (Y X : ℝ) * Real.log (Y X) := Exc.sum_vM_sq_le _
      _ ≤ (Real.log 4 + 4) * (Y X : ℝ) * L X ^ 4 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [hY]; ring
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖g X n‖ ^ 2 ≤ (2 * C + 18) * x X * L X ^ 4 := by
    have hG : selbergG (Q₀ X) ≤ C * L X ^ 4 :=
      (hSelberg _ hR).trans (mul_le_mul_of_nonneg_left (hRlog.trans hL) hC.le)
    calc
      _ ≤ (Y X : ℝ) * selbergG (Q₀ X) + 2 * ((Q₀ X : ℝ) * W X) ^ 2 :=
        modelL2Bound (Q₀ X) (Y X) (W X) hR (hWeights _ hR).1
      _ ≤ (Y X : ℝ) * (C * L X ^ 4) + 18 * x X * L X ^ 4 :=
        (add_le_add) (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) hError
      _ = _ := by rw [hY]; ring
  have hLoss : E * L X ^ 4 ≤ x X ^ (ξ p / 2) := by
    simpa only [abs_of_pos hE] using hBudget X hX
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖f X n‖ ^ 2 := full_grid_mean X
    _ ≤ ∑ n ∈ Icc 1 (Y X), 2 * (‖vM n‖ ^ 2 + ‖g X n‖ ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      simpa only [f, sub_eq_add_neg, norm_neg] using Fourier.norm_add_sq_le_two (vM n) (-g X n)
    _ = 2 * ((∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2) + ∑ n ∈ Icc 1 (Y X), ‖g X n‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * (2 * (Real.log 4 + 4) * x X * L X ^ 4 + (2 * C + 18) * x X * L X ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hPrime hModel) (by norm_num)
    _ = (E * L X ^ 4) * x X := by dsimp only [E]; ring
    _ ≤ x X ^ (ξ p / 2) * x X := mul_le_mul_of_nonneg_right hLoss hx.le
    _ = _ := by rw [← Real.rpow_add_one hx.ne', add_comm]

end Goldbach

end RoughShiftExceptionalLibrary

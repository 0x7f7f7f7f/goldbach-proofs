import Mathlib
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.DiscriminantVolume

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
/-!
# Vertical strip convexity and anchor bounds for the Dedekind zeta function

For every number field `K` of degree `n = finrank ℚ K` and discriminant `D = |discr K|`,
and its entire pole-removed Dedekind zeta function `g : ℂ → ℂ` (`IsContinuation K g`):
1. For `3/2 ≤ s.re`, `‖dedekindZeta K s‖ ≤ 3 ^ n`, and for `2 ≤ s.re`, `(1/2) ^ n ≤ ‖dedekindZeta K s‖`.
2. Combining `DiscriminantVolume.norm_Z_standard_neg_half`, `norm_invArch_ratio_neg_half`,
   Tate's centered-integral representation (plus Maximum Modulus on periodic rectangles),
   and `PhragmenLindelof.vertical_strip` on `Re(z) ∈ [-1/2, 3/2]`, we prove for all `-1/2 ≤ z.re ≤ 4`:
     `‖g z‖ ≤ 6 ^ n * D * (6 + |z.im|) ^ (n + 1)`.
3. On every disk `closedBall ⟨2, t⟩ (15/8)`, we deduce the Jensen ratio bound
     `‖g w‖ ≤ (12 ^ n * D * (8 + |t|) ^ (n + 1)) * ‖g ⟨2, t⟩‖`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real

namespace G2C1Beal55Split

section EulerBounds

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_nonneg (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf

lemma prod_le_one_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg (s := s) (f := f) (g := fun _ => (1 : ℝ)) hf0 hf1

/-- Telescoping bound `∑' m : ℕ, (m : ℝ) ^ (-(3/2)) ≤ 3`. -/
lemma tsum_rpow_neg_three_halves_le :
    (∑' m : ℕ, ((m : ℝ) ^ (-(3 / 2 : ℝ)))) ≤ 3 := by
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using h
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt k - 2 / Real.sqrt (k + 1) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
    have hsk1 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1
    have hsk_le : Real.sqrt k ≤ Real.sqrt (k + 1) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : 2 / Real.sqrt k - 2 / Real.sqrt (k + 1) =
        2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) := by
      have hsq : (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt (k + 1) + Real.sqrt k) = 1 := by
        nlinarith [Real.sq_sqrt hk0.le, Real.sq_sqrt hk1.le]
      field_simp [hsk.ne', hsk1.ne', (add_pos hsk1 hsk).ne']
      linarith
    rw [hdiff]
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        1 / ((k + 1 : ℝ) * Real.sqrt (k + 1)) := by
      push_cast
      rw [Real.rpow_neg hk1.le, one_div, Real.sqrt_eq_rpow]
      congr 1
      conv_rhs => arg 1; rw [show (k + 1 : ℝ) = (k + 1 : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hk1]
      norm_num
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.sqrt k * Real.sqrt (k + 1) ≤ (k + 1 : ℝ) := by
      calc
        Real.sqrt k * Real.sqrt (k + 1) ≤ Real.sqrt (k + 1) * Real.sqrt (k + 1) :=
          mul_le_mul_of_nonneg_right hsk_le hsk1.le
        _ = k + 1 := Real.mul_self_sqrt hk1.le
    have h2 : Real.sqrt (k + 1) + Real.sqrt k ≤ 2 * Real.sqrt (k + 1) := by linarith
    have h3 : Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k) ≤
        (k + 1 : ℝ) * (2 * Real.sqrt (k + 1)) :=
      mul_le_mul h1 h2 (by positivity) hk1.le
    linarith
  have hmain : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 2), (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      3 - 2 / Real.sqrt ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, Real.sqrt_one, div_one]
      rw [Real.zero_rpow (by norm_num)]
      norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep (M + 1) (by omega)
      have hcast1 : ((M + 1 + 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) := by norm_cast
      have hcast2 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2] at hs
      have hgoal : (((M + 1 : ℕ) : ℝ) + 1) = ((M : ℝ) + 1 + 1) := by push_cast; ring
      rw [hgoal]
      linarith
  rcases N with _ | _ | M
  · simp
  · simp [Real.zero_rpow (by norm_num : (-(3 / 2 : ℝ)) ≠ 0)]
  · have h := hmain M
    have hpos : 0 ≤ 2 / Real.sqrt ((M : ℝ) + 1) := by positivity
    linarith

/-- Telescoping bound `∑' m : ℕ, (m : ℝ) ^ (-2) ≤ 2`. -/
lemma tsum_rpow_neg_two_le :
    (∑' m : ℕ, ((m : ℝ) ^ (-2 : ℝ))) ≤ 2 := by
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    simp [Real.rpow_neg (Nat.cast_nonneg _)]
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  have hmain : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 2), (m : ℝ) ^ (-2 : ℝ) ≤
      2 - 1 / ((M + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, div_one]
      rw [Real.zero_rpow (by norm_num)]
      norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
      have hstep : ((M + 2 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
          1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 2 : ℕ) : ℝ) := by
        rw [Real.rpow_neg hm2.le, Real.rpow_two, ← one_div]
        have hdiff : 1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 2 : ℕ) : ℝ) =
            1 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) := by
          field_simp [hm1.ne', hm2.ne']
          push_cast; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hm2.le)
      linarith
  rcases N with _ | _ | M
  · simp
  · simp
  · have h := hmain M
    have hpos : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Any finite Euler subproduct over primes for `σ > 1` is bounded by `∑' m, m ^ (-σ)`. -/
lemma prod_prime_euler_le {σ : ℝ} (hσ : 1 < σ) (P : Finset Nat.Primes) :
    ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-σ))⁻¹ ≤ ∑' m : ℕ, (m : ℝ) ^ (-σ) := by
  have hre : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hp := riemannZeta_eulerProduct_hasProd hre
  have hre_t := (Complex.continuous_re.tendsto _).comp hp
  have hreal_prod : ∀ S : Finset Nat.Primes,
      (∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹).re =
        ∏ p ∈ S, (1 - (p.val : ℝ) ^ (-σ))⁻¹ := by
    intro S
    have hcast : ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((∏ p ∈ S, (1 - (p.val : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp0 : (0 : ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp0]
    rw [hcast, Complex.ofReal_re]
  have hge_one : ∀ p : Nat.Primes, 1 ≤ (1 - (p.val : ℝ) ^ (-σ))⁻¹ := by
    intro p
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hlt1 : (p.val : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    have hpos : 0 < 1 - (p.val : ℝ) ^ (-σ) := by linarith
    have hle1 : 1 - (p.val : ℝ) ^ (-σ) ≤ 1 := by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-σ)]
    exact one_le_inv_iff₀.mpr ⟨hpos, hle1⟩
  have hle_zeta : ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-σ))⁻¹ ≤ (riemannZeta (σ : ℂ)).re := by
    refine ge_of_tendsto hre_t ?_
    filter_upwards [eventually_ge_atTop P] with S hPS
    dsimp only [Function.comp_apply]
    rw [hreal_prod S, ← Finset.prod_sdiff hPS]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun p _ => le_trans zero_le_one (hge_one p))
      (one_le_prod_real fun p _ => hge_one p)
  have hzeta_eq : (riemannZeta (σ : ℂ)).re = ∑' m : ℕ, (m : ℝ) ^ (-σ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hre]
    have hsummR : Summable (fun m : ℕ => (m : ℝ) ^ (-σ)) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using h
    have hsumm : Summable (fun m : ℕ => 1 / ((m : ℂ) ^ (σ : ℂ))) := by
      refine (Complex.ofRealCLM.summable hsummR).congr fun m => ?_
      dsimp only [Complex.ofRealCLM_apply]
      rcases m with _ | m
      · simp only [Nat.cast_zero]
        rw [Real.zero_rpow (by linarith), Complex.ofReal_zero,
          Complex.zero_cpow (by exact_mod_cast (by linarith : σ ≠ 0)), div_zero]
      · have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [Real.rpow_neg hm, Complex.ofReal_inv, Complex.ofReal_cpow hm, Complex.ofReal_natCast, one_div]
    rw [Complex.re_tsum hsumm]
    refine tsum_congr fun m => ?_
    rcases m with _ | m
    · simp only [Nat.cast_zero]
      rw [Complex.zero_cpow (by exact_mod_cast (by linarith : σ ≠ 0)), div_zero, Complex.zero_re,
        Real.zero_rpow (by linarith)]
    · have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hm, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.ofReal_re, one_div, Real.rpow_neg hm]
  linarith

variable (K : Type) [Field K] [NumberField K]

/-- Upper bound `‖dedekindZeta K s‖ ≤ 3 ^ finrank ℚ K` for `3/2 ≤ s.re`. -/
theorem norm_dedekindZeta_le_three_pow {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖dedekindZeta K s‖ ≤ (3 : ℝ) ^ Module.finrank ℚ K := by
  have hs1 : 1 < s.re := by linarith
  have heuler := Artin.Dedekind.euler K hs1
  have hnorm_t := (continuous_norm.tendsto _).comp heuler
  refine le_of_tendsto' hnorm_t fun S => ?_
  dsimp only [Function.comp_apply]
  rw [norm_prod]
  let P : Finset Nat.Primes := S.image FinPlace.resPrime
  have hsub : S ⊆ P.biUnion (fun p => pPlaces K p.val) := by
    intro v hv
    rw [Finset.mem_biUnion]
    exact ⟨v.resPrime, Finset.mem_image_of_mem _ hv, mem_pPlaces.mpr rfl⟩
  have hterm : ∀ v : FinPlace K,
      ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖ ≤
        (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
    intro v
    have hp2 : (2 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
    have hf1 : 1 ≤ v.f := FinPlace.f_pos v
    have habs_ge : (v.resPrime.val : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast Nat.le_self_pow (by omega) v.resPrime.val
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by linarith
    have hw_norm : ‖Artin.Dedekind.weight K s v.asIdeal‖ ≤ (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
      simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
      calc
        (v.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) habs_ge (by norm_num)
    have hlt1 : (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    have hden_ge : 1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Artin.Dedekind.weight K s v.asIdeal)
      rw [norm_one] at htri
      linarith
    rw [norm_inv]
    exact inv_anti₀ (by linarith) hden_ge
  have hge1 : ∀ p : Nat.Primes, 1 ≤ (1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
    intro p
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hlt1 : (p.val : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    exact one_le_inv_iff₀.mpr ⟨by linarith, by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-(3 / 2 : ℝ))]⟩
  have hdisj : Set.PairwiseDisjoint (P : Set Nat.Primes) (fun p => pPlaces K p.val) := by
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hne (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
  calc
    ∏ v ∈ S, ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖
      ≤ ∏ v ∈ S, (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ :=
        prod_le_prod_nonneg (fun _ _ => norm_nonneg _) (fun v _ => hterm v)
    _ ≤ ∏ v ∈ P.biUnion (fun p => pPlaces K p.val), (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
        rw [← Finset.prod_sdiff hsub]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun v _ => le_trans zero_le_one (hge1 v.resPrime))
          (one_le_prod_real fun v _ => hge1 v.resPrime)
    _ = ∏ p ∈ P, ∏ v ∈ pPlaces K p.val, (1 - (v.resPrime.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ :=
        Finset.prod_biUnion hdisj
    _ = ∏ p ∈ P, ((1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) ^ (pPlaces K p.val).card := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Finset.prod_congr rfl (fun v hv => by rw [mem_pPlaces.mp hv]), Finset.prod_const]
    _ ≤ ∏ p ∈ P, ((1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) ^ Module.finrank ℚ K := by
        refine prod_le_prod_nonneg (fun p _ => pow_nonneg (le_trans zero_le_one (hge1 p)) _) fun p _ => ?_
        have _ : Fact p.val.Prime := ⟨p.prop⟩
        exact pow_le_pow_right₀ (hge1 p) (card_pPlaces_le K p.val)
    _ = (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) ^ Module.finrank ℚ K := by
        rw [Finset.prod_pow]
    _ ≤ 3 ^ Module.finrank ℚ K :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun p _ => le_trans zero_le_one (hge1 p))
          ((prod_prime_euler_le (by norm_num : (1 : ℝ) < 3 / 2) P).trans tsum_rpow_neg_three_halves_le) _

end EulerBounds

end G2C1Beal55Split

import Mathlib
import Conjectures.SunTwentyFour.LargeProjectionSignedElimination.Stepanov
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CommonDefs

namespace SunHessianInflection

open Finset Metric
open scoped ContDiff

/-!
# Conjunct 4: Cross-modulus mod-4 bilinear sum and entry assembly

Unconditional proof of Conjunct 4 (zero `L`-functions, zero Perron):
1. Elementary subpower bound `B ^ ω(n) ≤ K * n ^ δ` for `B ≥ 1, δ > 0`.
2. Exact finite-product expansion of `beta N r m` and inclusion-exclusion for `Nat.Coprime m Lbad`.
3. 1-line Abel summation on `chi4` with compactly supported `C^∞` weight `Wm`, combined with
   `SunLargeProj.stepanov_rho_bound`, yielding `‖S_m(r)‖ ≤ C_m * (N * D)^(ε/2) / √M`.
4. Compact-support bump `W₀ : SchwartzMap (ℝ × ℝ) ℂ` (`‖W₀ x‖ = 1` on `‖x‖ ≤ 2`) and dyadic-shell
   decomposition (`r < P` vs `r ≥ P`) plugging into Conjunct 3.
-/

/-! ### Section 1: Elementary subpower bound on `B ^ n.primeFactors.card` -/

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (δ : ℝ) : ∏ i ∈ s, f i ^ δ = (∏ i ∈ s, f i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a t hat ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, ih ht,
      Real.mul_rpow ha (Finset.prod_nonneg ht)]

private lemma prod_sqrt_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, ih ht, Real.sqrt_mul ha]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul hga (ih hft hgt) (Finset.prod_nonneg hft) (le_trans hfa hga)

private lemma prod_primeFactors_subset_le {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) : ∏ p ∈ S, p ≤ n := by
  have hdvd : ∏ p ∈ S, p ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id hS).trans (Nat.prod_primeFactors_dvd n)
  exact Nat.le_of_dvd (by omega) hdvd

lemma pow_primeFactors_card_le_const_rpow (B : ℝ) (hB : 1 ≤ B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      B ^ n.primeFactors.card ≤ K * (n : ℝ) ^ δ := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let P0 : ℕ := Nat.ceil (B ^ (1 / δ)) + 1
  refine ⟨B ^ (P0 + 1), by positivity, fun n hn => ?_⟩
  let S := n.primeFactors
  let S1 := S.filter (fun p => p ≤ P0)
  let S2 := S.filter (fun p => ¬ p ≤ P0)
  have hcard : S.card = S1.card + S2.card := by
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    have hun : S1 ∪ S2 = S := by
      ext p
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have hS1_sub : S1 ⊆ Finset.range (P0 + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := (Finset.mem_filter.mp hp).2
    omega
  have hS1_card : S1.card ≤ P0 + 1 :=
    (Finset.card_le_card hS1_sub).trans (by simp)
  have h1 : B ^ S1.card ≤ B ^ (P0 + 1) :=
    pow_le_pow_right₀ hB hS1_card
  have h2 : B ^ S2.card ≤ (n : ℝ) ^ δ := by
    have hprod_le : ∏ _p ∈ S2, B ≤ ∏ p ∈ S2, (p : ℝ) ^ δ := by
      refine prod_le_prod_nonneg S2 _ _ (fun _ _ => hBpos.le) fun p hp => ?_
      have hp_gt : P0 < p := by
        have := (Finset.mem_filter.mp hp).2
        omega
      have hB_le_P0 : B ^ (1 / δ) ≤ (P0 : ℝ) := by
        have hc : B ^ (1 / δ) ≤ (Nat.ceil (B ^ (1 / δ)) : ℝ) := Nat.le_ceil _
        have hP0 : (Nat.ceil (B ^ (1 / δ)) : ℝ) ≤ (P0 : ℝ) := by
          dsimp [P0]; push_cast; linarith
        exact hc.trans hP0
      have hP0_le_p : (P0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
      have hstep : (B ^ (1 / δ)) ^ δ ≤ (p : ℝ) ^ δ :=
        Real.rpow_le_rpow (by positivity) (hB_le_P0.trans hP0_le_p) hδ.le
      have hcancel : (B ^ (1 / δ)) ^ δ = B := by
        rw [← Real.rpow_mul hBpos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      rwa [hcancel] at hstep
    have hprod_eq : ∏ p ∈ S2, (p : ℝ) ^ δ = ((∏ p ∈ S2, p : ℕ) : ℝ) ^ δ := by
      rw [prod_rpow_eq S2 (fun p => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _) δ]
      simp [Nat.cast_prod]
    have hle_n : ((∏ p ∈ S2, p : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast prod_primeFactors_subset_le hn (Finset.filter_subset _ _)
    calc
      B ^ S2.card = ∏ _p ∈ S2, B := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S2, (p : ℝ) ^ δ := hprod_le
      _ = ((∏ p ∈ S2, p : ℕ) : ℝ) ^ δ := hprod_eq
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle_n hδ.le
  rw [show n.primeFactors.card = S1.card + S2.card from hcard, pow_add]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-! ### Section 2: `chi4` multiplicativity and discrete Abel summation -/

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have hmod : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  rw [hmod]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> decide

private lemma abs_chi4_le_one (n : ℕ) : |(chi4 n : ℝ)| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private def chi4Partial (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), chi4 j

private lemma chi4Partial_mod4 (n : ℕ) :
    chi4Partial n = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n with
  | zero => simp [chi4Partial, chi4]
  | succ k ih =>
    unfold chi4Partial at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold chi4
    have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    have hsucc : (k + 1) % 4 = (k % 4 + 1) % 4 := Nat.add_mod k 1 4
    rw [hsucc]
    interval_cases (k % 4) <;> decide

private lemma abs_chi4Partial_le_one (n : ℕ) : |(chi4Partial n : ℝ)| ≤ 1 := by
  rw [chi4Partial_mod4]
  split_ifs <;> norm_num

private lemma chi4_eq_sub_partial {j : ℕ} (hj : 1 ≤ j) :
    (chi4 j : ℝ) = (chi4Partial j : ℝ) - (chi4Partial (j - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h : chi4Partial (k + 1) = chi4Partial k + chi4 (k + 1) := by
    unfold chi4Partial
    rw [Finset.sum_range_succ]
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hR : (chi4Partial (k + 1) : ℝ) = (chi4Partial k : ℝ) + (chi4 (k + 1) : ℝ) := by
    exact_mod_cast h
  linarith

private lemma sum_chi4_abel_eq (a : ℕ) (ha : 1 ≤ a) (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a (a + k), (chi4 j : ℝ) * f j =
      (chi4Partial (a + k) : ℝ) * f (a + k) - (chi4Partial (a - 1) : ℝ) * f a +
        ∑ j ∈ Finset.Ico a (a + k), (chi4Partial j : ℝ) * (f j - f (j + 1)) := by
  induction k with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [chi4_eq_sub_partial ha]
    ring
  | succ m ih =>
    have hIcc : Finset.Icc a (a + (m + 1)) = insert (a + m + 1) (Finset.Icc a (a + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotIcc : a + m + 1 ∉ Finset.Icc a (a + m) := by
      simp only [Finset.mem_Icc]; omega
    have hIco : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotIco : a + m ∉ Finset.Ico a (a + m) := by
      simp only [Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert hnotIcc, ih, hIco, Finset.sum_insert hnotIco]
    have hstep : (chi4 (a + m + 1) : ℝ) =
        (chi4Partial (a + m + 1) : ℝ) - (chi4Partial (a + m) : ℝ) := by
      simpa [Nat.add_sub_cancel] using chi4_eq_sub_partial (j := a + m + 1) (by omega)
    rw [hstep, show a + (m + 1) = a + m + 1 by omega]
    ring

private lemma abs_sum_chi4_mul_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ) :
    |∑ j ∈ Finset.Icc a b, (chi4 j : ℝ) * f j| ≤
      |f b| + |f a| + ∑ j ∈ Finset.Ico a b, |f j - f (j + 1)| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sum_chi4_abel_eq a ha k f]
  have h1 : |(chi4Partial (a + k) : ℝ) * f (a + k)| ≤ |f (a + k)| := by
    rw [abs_mul]
    calc |(chi4Partial (a + k) : ℝ)| * |f (a + k)| ≤ 1 * |f (a + k)| :=
          mul_le_mul_of_nonneg_right (abs_chi4Partial_le_one _) (abs_nonneg _)
      _ = |f (a + k)| := one_mul _
  have h2 : |(chi4Partial (a - 1) : ℝ) * f a| ≤ |f a| := by
    rw [abs_mul]
    calc |(chi4Partial (a - 1) : ℝ)| * |f a| ≤ 1 * |f a| :=
          mul_le_mul_of_nonneg_right (abs_chi4Partial_le_one _) (abs_nonneg _)
      _ = |f a| := one_mul _
  have h3 : |∑ j ∈ Finset.Ico a (a + k), (chi4Partial j : ℝ) * (f j - f (j + 1))| ≤
      ∑ j ∈ Finset.Ico a (a + k), |f j - f (j + 1)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    calc |(chi4Partial j : ℝ)| * |f j - f (j + 1)| ≤ 1 * |f j - f (j + 1)| :=
          mul_le_mul_of_nonneg_right (abs_chi4Partial_le_one _) (abs_nonneg _)
      _ = |f j - f (j + 1)| := one_mul _
  have htri :
      |(chi4Partial (a + k) : ℝ) * f (a + k) - (chi4Partial (a - 1) : ℝ) * f a +
          ∑ j ∈ Finset.Ico a (a + k), (chi4Partial j : ℝ) * (f j - f (j + 1))| ≤
        |(chi4Partial (a + k) : ℝ) * f (a + k)| + |(chi4Partial (a - 1) : ℝ) * f a| +
          |∑ j ∈ Finset.Ico a (a + k), (chi4Partial j : ℝ) * (f j - f (j + 1))| := by
    calc
      _ ≤ |(chi4Partial (a + k) : ℝ) * f (a + k) - (chi4Partial (a - 1) : ℝ) * f a| +
            |∑ j ∈ Finset.Ico a (a + k), (chi4Partial j : ℝ) * (f j - f (j + 1))| :=
          abs_add_le _ _
      _ ≤ (|(chi4Partial (a + k) : ℝ) * f (a + k)| + |(chi4Partial (a - 1) : ℝ) * f a|) +
            |∑ j ∈ Finset.Ico a (a + k), (chi4Partial j : ℝ) * (f j - f (j + 1))| := by
          gcongr; exact abs_sub _ _
  linarith

/-! ### Section 3: Smooth compactly supported `Wm` bounds and `j`-sum estimate -/

private lemma exists_smooth_weight_bounds (Wm : ℝ → ℝ) (hWm : ContDiff ℝ ⊤ Wm)
    (hsupp : ∀ x : ℝ, Wm x ≠ 0 → (1 : ℝ) / 2 < x ∧ x < 4) :
    ∃ B0 B1 : ℝ, 0 ≤ B0 ∧ 0 ≤ B1 ∧
      (∀ x : ℝ, |Wm x| ≤ B0) ∧
      (∀ x y : ℝ, |Wm x - Wm y| ≤ B1 * |x - y|) := by
  have hne : (Set.Icc ((1 : ℝ) / 2) 4).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hcont0 : Continuous (fun x : ℝ => |Wm x|) := hWm.continuous.abs
  obtain ⟨x0, -, hx0⟩ := isCompact_Icc.exists_isMaxOn hne hcont0.continuousOn
  have hderiv_cont : Continuous (deriv Wm) := hWm.continuous_deriv (by simp)
  have hcont1 : Continuous (fun x : ℝ => |deriv Wm x|) := hderiv_cont.abs
  obtain ⟨x1, -, hx1⟩ := isCompact_Icc.exists_isMaxOn hne hcont1.continuousOn
  refine ⟨|Wm x0|, |deriv Wm x1|, abs_nonneg _, abs_nonneg _, ?_, ?_⟩
  · intro x
    by_cases hzero : Wm x = 0
    · rw [hzero, abs_zero]; exact abs_nonneg _
    · have hmem : x ∈ Set.Icc ((1 : ℝ) / 2) 4 := by
        have := hsupp x hzero
        exact ⟨this.1.le, this.2.le⟩
      exact hx0 hmem
  · have hderiv_bound : ∀ x : ℝ, ‖deriv Wm x‖ ≤ |deriv Wm x1| := by
      intro x
      rw [Real.norm_eq_abs]
      by_cases hmem : x ∈ Set.Icc ((1 : ℝ) / 2) 4
      · exact hx1 hmem
      · have hzero_ev : Wm =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          rcases lt_or_ge x ((1 : ℝ) / 2) with hlt | hge
          · filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with y hy
            have hy' : y < (1 : ℝ) / 2 := Set.mem_Iio.mp hy
            by_contra hne0
            linarith [(hsupp y hne0).1]
          · have hgt : (4 : ℝ) < x := by
              by_contra hle
              exact hmem ⟨hge, not_lt.mp hle⟩
            filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)] with y hy
            have hy' : (4 : ℝ) < y := Set.mem_Ioi.mp hy
            by_contra hne0
            linarith [(hsupp y hne0).2]
        have hd0 : deriv Wm x = 0 := by
          rw [hzero_ev.deriv_eq, deriv_const]
        rw [hd0, abs_zero]
        exact abs_nonneg _
    intro x y
    have hdiff : Differentiable ℝ Wm := hWm.differentiable (by simp)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Wm) (s := Set.univ)
      (fun z _ => hdiff.differentiableAt) (fun z _ => hderiv_bound z) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hmv

private lemma sum_inv_sub_succ (a : ℕ) (k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
      1 / (a : ℝ) - 1 / ((a + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hIco : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + m ∉ Finset.Ico a (a + m) := by simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert hnot, ih, show a + (m + 1) = a + m + 1 by omega]
    ring

private lemma abs_sum_chi4_Wm_div_le (Wm : ℝ → ℝ) (B0 B1 : ℝ)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hWm0 : ∀ x : ℝ, |Wm x| ≤ B0) (hWm1 : ∀ x y : ℝ, |Wm x - Wm y| ≤ B1 * |x - y|)
    (M q : ℕ) (hM : 1 ≤ M) (hq : 1 ≤ q) :
    |∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => M ≤ q * j ∧ q * j ≤ 2 * M),
      (chi4 j : ℝ) * (Wm ((q : ℝ) * (j : ℝ) / (M : ℝ)) / (j : ℝ))| ≤
      (3 * B0 + 2 * B1) * ((q : ℝ) / (M : ℝ)) := by
  let a : ℕ := (M + q - 1) / q
  let b : ℕ := (2 * M) / q
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have ha1 : 1 ≤ a := by
    dsimp [a]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hfilter_eq :
      (Finset.Icc 1 (2 * M)).filter (fun j => M ≤ q * j ∧ q * j ≤ 2 * M) = Finset.Icc a b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hlo : M ≤ q * j ↔ a ≤ j := by
      dsimp [a]
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega
    have hhi : q * j ≤ 2 * M ↔ j ≤ b := by
      dsimp [b]
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm]
    have hb_le : b ≤ 2 * M := Nat.div_le_self _ _
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨hlo.mp h1, hhi.mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨le_trans ha1 h1, le_trans h2 hb_le⟩, hlo.mpr h1, hhi.mpr h2⟩
  rw [hfilter_eq]
  by_cases hab : a ≤ b
  · let f : ℕ → ℝ := fun j => Wm ((q : ℝ) * (j : ℝ) / (M : ℝ)) / (j : ℝ)
    have hinv_le : ∀ j : ℕ, a ≤ j → 1 / (j : ℝ) ≤ (q : ℝ) / (M : ℝ) := by
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        have : 1 ≤ j := le_trans ha1 hj
        positivity
      have hMj : M ≤ q * j := by
        have h1 : a ≤ j := hj
        dsimp [a] at h1
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)] at h1
        omega
      have hMjR : (M : ℝ) ≤ (q : ℝ) * (j : ℝ) := by exact_mod_cast hMj
      rw [div_le_div_iff₀ hj_pos hMpos]
      linarith
    have hf_le : ∀ j : ℕ, a ≤ j → |f j| ≤ B0 * ((q : ℝ) / (M : ℝ)) := by
      intro j hj
      dsimp [f]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rw [abs_div, abs_of_nonneg hj_nn]
      calc
        |Wm ((q : ℝ) * (j : ℝ) / (M : ℝ))| / (j : ℝ)
          ≤ B0 / (j : ℝ) := div_le_div_of_nonneg_right (hWm0 _) hj_nn
        _ = B0 * (1 / (j : ℝ)) := by ring
        _ ≤ B0 * ((q : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left (hinv_le j hj) hB0
    have hdiff_le : ∀ j ∈ Finset.Ico a b,
        |f j - f (j + 1)| ≤
          B1 * ((q : ℝ) / (M : ℝ)) ^ 2 +
            B0 * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
      intro j hj
      have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
      have hj1 : 1 ≤ j := le_trans ha1 hja
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hsplit :
          f j - f (j + 1) =
            (Wm ((q : ℝ) * (j : ℝ) / (M : ℝ)) - Wm ((q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ))) /
                (j : ℝ) +
              Wm ((q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ)) *
                ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
        dsimp [f]; push_cast; ring
      rw [hsplit]
      have hsub_pos : (0 : ℝ) ≤ (1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
        have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := one_div_le_one_div_of_le hjpos hle
        linarith
      have harg_diff :
          |(q : ℝ) * (j : ℝ) / (M : ℝ) - (q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ)| =
            (q : ℝ) / (M : ℝ) := by
        have heq :
            (q : ℝ) * (j : ℝ) / (M : ℝ) - (q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ) =
              -((q : ℝ) / (M : ℝ)) := by
          push_cast; ring
        rw [heq, abs_neg, abs_of_pos (div_pos hqpos hMpos)]
      have hterm1 :
          |(Wm ((q : ℝ) * (j : ℝ) / (M : ℝ)) - Wm ((q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ))) /
              (j : ℝ)| ≤ B1 * ((q : ℝ) / (M : ℝ)) ^ 2 := by
        rw [abs_div, abs_of_pos hjpos]
        calc
          |Wm ((q : ℝ) * (j : ℝ) / (M : ℝ)) - Wm ((q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ))| /
              (j : ℝ)
            ≤ (B1 * ((q : ℝ) / (M : ℝ))) / (j : ℝ) := by
                apply div_le_div_of_nonneg_right _ hjpos.le
                have hstep :=
                  hWm1 ((q : ℝ) * (j : ℝ) / (M : ℝ)) ((q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ))
                rwa [harg_diff] at hstep
          _ = B1 * ((q : ℝ) / (M : ℝ)) * (1 / (j : ℝ)) := by ring
          _ ≤ B1 * ((q : ℝ) / (M : ℝ)) * ((q : ℝ) / (M : ℝ)) := by
                exact mul_le_mul_of_nonneg_left (hinv_le j hja) (by positivity)
          _ = B1 * ((q : ℝ) / (M : ℝ)) ^ 2 := by ring
      have hterm2 :
          |Wm ((q : ℝ) * ((j + 1 : ℕ) : ℝ) / (M : ℝ)) *
              ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| ≤
            B0 * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
        rw [abs_mul, abs_of_nonneg hsub_pos]
        exact mul_le_mul_of_nonneg_right (hWm0 _) hsub_pos
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hsum_diff :
        ∑ j ∈ Finset.Ico a b, |f j - f (j + 1)| ≤
          2 * B1 * ((q : ℝ) / (M : ℝ)) + B0 * ((q : ℝ) / (M : ℝ)) := by
      have hcard_le : ((Finset.Ico a b).card : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) := by
        rw [Nat.card_Ico]
        have hle1 : b - a ≤ b := Nat.sub_le b a
        have hqb : q * b ≤ 2 * M := Nat.mul_div_le (2 * M) q
        have hqbR : (q : ℝ) * (b : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hqb
        have hb_le : (b : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) := (le_div_iff₀' hqpos).mpr hqbR
        exact (Nat.cast_le.mpr hle1).trans hb_le
      have htele :
          ∑ j ∈ Finset.Ico a b, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) ≤
            (q : ℝ) / (M : ℝ) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
        rw [hk, sum_inv_sub_succ a k]
        have hnonneg : (0 : ℝ) ≤ 1 / ((a + k : ℕ) : ℝ) := by positivity
        linarith [hinv_le a le_rfl]
      calc
        ∑ j ∈ Finset.Ico a b, |f j - f (j + 1)|
          ≤ ∑ j ∈ Finset.Ico a b,
              (B1 * ((q : ℝ) / (M : ℝ)) ^ 2 +
                B0 * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum hdiff_le
        _ = ((Finset.Ico a b).card : ℝ) * (B1 * ((q : ℝ) / (M : ℝ)) ^ 2) +
              B0 * ∑ j ∈ Finset.Ico a b, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (2 * (M : ℝ) / (q : ℝ)) * (B1 * ((q : ℝ) / (M : ℝ)) ^ 2) +
              B0 * ((q : ℝ) / (M : ℝ)) := by
            gcongr
        _ = 2 * B1 * ((q : ℝ) / (M : ℝ)) + B0 * ((q : ℝ) / (M : ℝ)) := by
            field_simp [hMpos.ne', hqpos.ne']
    have habel := abs_sum_chi4_mul_le a b ha1 hab f
    have hfa := hf_le a le_rfl
    have hfb := hf_le b hab
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity

/-! ### Section 4: Finite-product expansion of `beta`, coprimality sieve, and `m`-sum bound -/

private lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd0 : d ≠ 0) (hsq : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hfac := Nat.prod_primeFactors_pow_factorization hd0
  calc
    ∏ p ∈ d.primeFactors, p
      = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ d.factorization p :=
          (hp_prime.dvd_iff_one_le_factorization hd0).mp (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : d.factorization p ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ d.factorization p := by omega
          have hp2 : p ^ 2 ∣ d :=
            (hp_prime.pow_dvd_iff_le_factorization hd0).mpr h2
          have hu : IsUnit p := hsq p (by simpa [pow_two] using hp2)
          exact hp_prime.ne_one (Nat.isUnit_iff.mp hu)
        have heq1 : d.factorization p = 1 := by omega
        rw [heq1, pow_one]
    _ = d := hfac.symm

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p) ≠ 0 ∧ Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨hT0, hTsq, hTpf⟩ := ih hT
    have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
      rw [hq.coprime_iff_not_dvd]
      intro hdvd
      have hqmem : q ∈ (∏ p ∈ T, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hdvd, hT0⟩
      rw [hTpf] at hqmem
      exact hqT hqmem
    rw [Finset.prod_insert hqT]
    refine ⟨mul_ne_zero hq.ne_zero hT0, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, hTsq⟩
    · rw [Nat.primeFactors_mul hq.ne_zero hT0, hq.primeFactors, hTpf, Finset.singleton_union]

private lemma prod_primes_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : ℕ) :
    (∏ p ∈ S, p) ∣ k ↔ ∀ p ∈ S, p ∣ k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
      rw [hq.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨hT0, -, hTpf⟩ := primeFactors_prod_primes hT
      have hmem : q ∈ (∏ p ∈ T, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hdvd, hT0⟩
      rw [hTpf] at hmem
      exact hqT hmem
    rw [Finset.prod_insert hqT]
    constructor
    · intro hdvd p hp
      rcases Finset.mem_insert.mp hp with rfl | hpT
      · exact (dvd_mul_right _ _).trans hdvd
      · exact (ih hT).mp ((dvd_mul_left _ _).trans hdvd) p hpT
    · intro hall
      have hq_dvd : q ∣ k := hall q (Finset.mem_insert_self q T)
      have hT_dvd : (∏ p ∈ T, p) ∣ k :=
        (ih hT).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp)
      exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hT_dvd

private lemma coprime_indicator_eq_sum_powerset {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    (if Nat.Coprime k L then (1 : ℝ) else 0) =
      ∑ S ∈ L.primeFactors.powerset,
        if (∏ p ∈ S, p) ∣ k then (-1 : ℝ) ^ S.card else 0 := by
  classical
  let T := L.primeFactors.filter (fun p => p ∣ k)
  have hS_dvd : ∀ S ∈ L.primeFactors.powerset,
      ((∏ p ∈ S, p) ∣ k ↔ S ∈ T.powerset) := by
    intro S hS
    have hSsub : S ⊆ L.primeFactors := Finset.mem_powerset.mp hS
    have hSprimes : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
    rw [prod_primes_dvd_iff hSprimes k, Finset.mem_powerset]
    constructor
    · intro h p hp
      exact Finset.mem_filter.mpr ⟨hSsub hp, h p hp⟩
    · intro h p hp
      exact (Finset.mem_filter.mp (h hp)).2
  have hsum_eq :
      (∑ S ∈ L.primeFactors.powerset,
          if (∏ p ∈ S, p) ∣ k then (-1 : ℝ) ^ S.card else 0) =
        ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hS, hd⟩; exact (hS_dvd S hS).mp hd
    · intro hST
      have hSL : S ∈ L.primeFactors.powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _))
      exact ⟨hSL, (hS_dvd S hSL).mpr hST⟩
  rw [hsum_eq]
  have hprod : ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card = ∏ _p ∈ T, ((1 : ℝ) + (-1 : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const]
  rw [hprod]
  have hT_empty : T = ∅ ↔ Nat.Coprime k L := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      refine Nat.coprime_of_dvd fun p hp hpk hpL => ?_
      have hmem : p ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpL, by omega⟩, hpk⟩
      exact h p hmem
    · intro hcop p hp
      obtain ⟨hpL, hpk⟩ := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpL
      exact hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpk (Nat.dvd_of_mem_primeFactors hpL))
  by_cases hc : Nat.Coprime k L
  · simp [hc, hT_empty.mpr hc]
  · simp only [hc, ↓reduceIte]
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt hT_empty.mp hc)
    obtain ⟨p, hp⟩ := hTne
    exact (Finset.prod_eq_zero hp (by norm_num)).symm

private noncomputable def gFun (N r d : ℕ) : ℂ :=
  if Squarefree d ∧ Nat.Coprime d (Lbad N) then
    ∏ p ∈ d.primeFactors, (if p ∣ r then 0 else ((rho p N : ℂ) / (p : ℂ) - 1))
  else 0

private lemma beta_eq_sum_divisors_gFun {N r m : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (Lbad N)) :
    beta N r m = ∑ d ∈ m.divisors, gFun N r d := by
  classical
  let P := m.primeFactors.filter (fun p => ¬ p ∣ r)
  have hbeta :
      beta N r m = ∑ S ∈ P.powerset, ∏ p ∈ S, ((rho p N : ℂ) / (p : ℂ) - 1) := by
    unfold beta
    have hrew : ∀ p ∈ P, ((rho p N : ℂ) / (p : ℂ)) = 1 + ((rho p N : ℂ) / (p : ℂ) - 1) := by
      intro _ _; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_one_add]
  rw [hbeta]
  let φ : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hmaps : ∀ S ∈ P.powerset, φ S ∈ m.divisors := by
    intro S hS
    have hSsub : S ⊆ m.primeFactors := (Finset.mem_powerset.mp hS).trans (Finset.filter_subset _ _)
    have hdvd : φ S ∣ m :=
      (Finset.prod_dvd_prod_of_subset S m.primeFactors id hSsub).trans (Nat.prod_primeFactors_dvd m)
    exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
  have hinj : Set.InjOn φ ↑(P.powerset) := by
    intro S1 hS1 S2 hS2 heq
    have h1 : ∀ p ∈ S1, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.filter_subset _ _) (Finset.mem_powerset.mp hS1 hp))
    have h2 : ∀ p ∈ S2, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.filter_subset _ _) (Finset.mem_powerset.mp hS2 hp))
    have hpf1 := (primeFactors_prod_primes h1).2.2
    have hpf2 := (primeFactors_prod_primes h2).2.2
    calc S1 = (φ S1).primeFactors := hpf1.symm
      _ = (φ S2).primeFactors := by rw [heq]
      _ = S2 := hpf2
  have hval : ∀ S ∈ P.powerset,
      gFun N r (φ S) = ∏ p ∈ S, ((rho p N : ℂ) / (p : ℂ) - 1) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    have hSprimes : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.filter_subset _ _) (hSP hp))
    obtain ⟨-, hsq, hpf⟩ := primeFactors_prod_primes hSprimes
    have hdvd : φ S ∣ m := (Nat.mem_divisors.mp (hmaps S hS)).1
    have hcopS : Nat.Coprime (φ S) (Lbad N) := hcop.coprime_dvd_left hdvd
    unfold gFun
    dsimp only [φ] at hcopS ⊢
    split_ifs with hcond
    · rw [hpf]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnr : ¬ p ∣ r := (Finset.mem_filter.mp (hSP hp)).2
      simp [hnr]
    · exact absurd ⟨hsq, hcopS⟩ hcond
  have hsub_eq :
      ∑ d ∈ m.divisors, gFun N r d = ∑ d ∈ P.powerset.image φ, gFun N r d := by
    symm
    refine Finset.sum_subset (Finset.image_subset_iff.mpr hmaps) fun d hd hnot => ?_
    by_contra hne0
    unfold gFun at hne0
    split_ifs at hne0 with hcond
    · have hd0 : d ≠ 0 := fun h0 => by
        subst h0
        exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hpf_sub : d.primeFactors ⊆ P := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdm, by omega⟩
        · intro hpr
          exact hne0 (Finset.prod_eq_zero hp (by simp [hpr]))
      have hmem_im : d ∈ P.powerset.image φ := by
        refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hpf_sub, ?_⟩
        exact prod_primeFactors_eq_of_squarefree hd0 hcond.1
      exact hnot hmem_im
    · exact hne0 rfl
  rw [hsub_eq, Finset.sum_image (fun S1 hS1 S2 hS2 h => hinj hS1 hS2 h)]
  exact (Finset.sum_congr rfl fun S hS => hval S hS).symm

private lemma norm_gFun_le {N r d : ℕ} (hd : 1 ≤ d) :
    ‖gFun N r d‖ ≤ (1000 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ) := by
  unfold gFun
  split_ifs with hcond
  · rcases hcond with ⟨hsq, hcop⟩
    rw [norm_prod]
    have hprod_le :
        ∏ p ∈ d.primeFactors, ‖if p ∣ r then (0 : ℂ) else (rho p N : ℂ) / (p : ℂ) - 1‖ ≤
          ∏ p ∈ d.primeFactors, (1000 : ℝ) / Real.sqrt (p : ℝ) := by
      refine prod_le_prod_nonneg d.primeFactors _ _ (fun _ _ => norm_nonneg _) fun p hp => ?_
      split_ifs with hpr
      · rw [norm_zero]; positivity
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hp_cop_L : Nat.Coprime p (Lbad N) :=
          hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        have hp_cop : Nat.Coprime p (6 * 577 * N) := by
          have hdvd_L : 6 * 577 * N ∣ Lbad N := ⟨11 * 59, by unfold Lbad; ring⟩
          exact hp_cop_L.coprime_dvd_right hdvd_L
        have hstep := SunLargeProj.stepanov_rho_bound hp_prime hp_cop
        have hrho_eq : (SunLargeProj.rhoCount p N : ℝ) = (rho p N : ℝ) := rfl
        rw [hrho_eq] at hstep
        have hsub :
            ((rho p N : ℂ) / (p : ℂ) - 1) =
              ((((rho p N : ℝ) - (p : ℝ)) / (p : ℝ) : ℝ) : ℂ) := by
          have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
          push_cast
          field_simp [hpC]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
        calc
          |(rho p N : ℝ) - (p : ℝ)| / (p : ℝ)
            ≤ (1000 * Real.sqrt (p : ℝ)) / (p : ℝ) :=
              div_le_div_of_nonneg_right hstep hp_pos.le
          _ = 1000 / Real.sqrt (p : ℝ) := by
              have hsq_p : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
                Real.mul_self_sqrt hp_pos.le
              have hsp0 : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
              field_simp [hsp0, hp_pos.ne']
              nlinarith [hsq_p]
    have hprod_sqrt :
        ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) = Real.sqrt (d : ℝ) := by
      have hmul : ∏ p ∈ d.primeFactors, (p : ℝ) = (d : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree (by omega) hsq]
      rw [← hmul]
      exact prod_sqrt_eq d.primeFactors (fun p => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    calc
      ∏ p ∈ d.primeFactors, ‖if p ∣ r then (0 : ℂ) else (rho p N : ℂ) / (p : ℂ) - 1‖
        ≤ ∏ p ∈ d.primeFactors, (1000 : ℝ) / Real.sqrt (p : ℝ) := hprod_le
      _ = (∏ _p ∈ d.primeFactors, (1000 : ℝ)) / (∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ)) := by
          rw [Finset.prod_div_distrib]
      _ = (1000 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ) := by
          rw [Finset.prod_const, hprod_sqrt]
  · rw [norm_zero]; positivity

private lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hstep :
        1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ hs1_pos]
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
      have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nn
      have hdiff :
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        nlinarith [hsq1, hsqk, (show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring)]
      nlinarith [hsk_le, Real.sqrt_nonneg (k : ℝ), hdiff]
    linarith

private lemma m_sum_bound (Wm : ℝ → ℝ) (hWm : ContDiff ℝ ⊤ Wm)
    (hsupp : ∀ x : ℝ, Wm x ≠ 0 → (1 : ℝ) / 2 < x ∧ x < 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (N R M r : ℕ), 1 ≤ N → 1 ≤ R → 1 ≤ M →
        ‖∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m (Lbad N)),
          (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m‖ ≤
          Cm * ((N : ℝ) * ((R * M : ℕ) : ℝ)) ^ (ε / 2) / Real.sqrt (M : ℝ) := by
  classical
  obtain ⟨B0, B1, hB0, hB1, hWm0, hWm1⟩ := exists_smooth_weight_bounds Wm hWm hsupp
  obtain ⟨K1, hK1, hpow1⟩ := pow_primeFactors_card_le_const_rpow 1000 (by norm_num) (ε / 4) (by linarith)
  obtain ⟨K2, hK2, hpow2⟩ := pow_primeFactors_card_le_const_rpow 2 (by norm_num) (ε / 4) (by linarith)
  let Cconst : ℝ :=
    (3 * B0 + 2 * B1 + 1) * K1 * K2 * ((6 * 11 * 59 * 577 : ℕ) : ℝ) ^ (ε / 4) *
      (2 : ℝ) ^ (ε / 4) * (2 * Real.sqrt 2)
  refine ⟨Cconst, by positivity, fun N R M r hN hR hM => ?_⟩
  let L := Lbad N
  have hLpos : 1 ≤ L := by unfold L Lbad; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Step 1: Expand beta N r m = ∑ d | m, gFun N r d and swap the d-sum outside
  have hstep1 :
      (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m L),
        (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m) =
      ∑ d ∈ Finset.Icc 1 (2 * M),
        gFun N r d *
          (∑ k ∈ (Finset.Icc 1 (2 * M)).filter
              (fun k => M ≤ d * k ∧ d * k ≤ 2 * M ∧ Nat.Coprime (d * k) L),
            (((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ) : ℝ) : ℂ)) := by
    have hexp :
        (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m L),
          (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m) =
        ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m L),
          ∑ d ∈ Finset.Icc 1 (2 * M),
            if d ∣ m then
              gFun N r d *
                (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ)
            else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hmIcc, hmcop⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := le_trans hM (Finset.mem_Icc.mp hmIcc).1
      have hm2 : m ≤ 2 * M := (Finset.mem_Icc.mp hmIcc).2
      rw [beta_eq_sum_divisors_gFun hm1 hmcop, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hdiv_eq : (Finset.Icc 1 (2 * M)).filter (fun d => d ∣ m) = m.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd1, -⟩, hdvd⟩; exact ⟨hdvd, by omega⟩
        · rintro ⟨hdvd, -⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hd2 : d ≤ m := Nat.le_of_dvd (by omega) hdvd
          exact ⟨⟨hd1, le_trans hd2 hm2⟩, hdvd⟩
      rw [hdiv_eq]
      refine Finset.sum_congr rfl fun d _ => mul_comm _ _
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun m => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hdvd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIcc, hmcop⟩ := Finset.mem_filter.mp hm1
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hk1 : 1 ≤ m / d := by
        have : 1 ≤ m := le_trans hM (Finset.mem_Icc.mp hmIcc).1
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hk2 : m / d ≤ 2 * M := (Nat.div_le_self m d).trans (Finset.mem_Icc.mp hmIcc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩,
        by rw [hmul]; exact (Finset.mem_Icc.mp hmIcc).1,
        by rw [hmul]; exact (Finset.mem_Icc.mp hmIcc).2,
        by rw [hmul]; exact hmcop⟩
    · intro m1 hm1 m2 hm2 heq
      have h1 : d ∣ m1 := (Finset.mem_filter.mp hm1).2
      have h2 : d ∣ m2 := (Finset.mem_filter.mp hm2).2
      dsimp only at heq
      calc m1 = d * (m1 / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (m2 / d) := by rw [heq]
        _ = m2 := Nat.mul_div_cancel' h2
    · intro k hk
      obtain ⟨hkIcc, hlo, hhi, hcop_dk⟩ := Finset.mem_filter.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hcop_dk⟩, dvd_mul_right d k⟩, ?_⟩
      exact Nat.mul_div_cancel_left k (by omega)
    · intro m hm
      have hdvd : d ∣ m := (Finset.mem_filter.mp hm).2
      rw [Nat.mul_div_cancel' hdvd]
  -- Step 2: For each d in [1, 2M], bound the inner k-sum via inclusion-exclusion on Lbad and Abel summation
  have hinner_bound : ∀ d ∈ Finset.Icc 1 (2 * M),
      ‖gFun N r d *
        (∑ k ∈ (Finset.Icc 1 (2 * M)).filter
            (fun k => M ≤ d * k ∧ d * k ≤ 2 * M ∧ Nat.Coprime (d * k) L),
          (((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤
        ‖gFun N r d‖ * ((3 * B0 + 2 * B1) * (2 : ℝ) ^ L.primeFactors.card / (M : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    by_cases hcopd : Nat.Coprime d L
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      -- Rewrite inner complex sum as cast of real sum, factor out chi4 d / d, apply inclusion-exclusion
      have hsum_real :
          (∑ k ∈ (Finset.Icc 1 (2 * M)).filter
              (fun k => M ≤ d * k ∧ d * k ≤ 2 * M ∧ Nat.Coprime (d * k) L),
            (((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ) : ℝ) : ℂ)) =
          (((∑ k ∈ (Finset.Icc 1 (2 * M)).filter (fun k => M ≤ d * k ∧ d * k ≤ 2 * M),
              (if Nat.Coprime k L then (1 : ℝ) else 0) *
                ((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        have hfilt :
            (Finset.Icc 1 (2 * M)).filter (fun k => M ≤ d * k ∧ d * k ≤ 2 * M ∧ Nat.Coprime (d * k) L) =
              ((Finset.Icc 1 (2 * M)).filter (fun k => M ≤ d * k ∧ d * k ≤ 2 * M)).filter
                (fun k => Nat.Coprime k L) := by
          ext k
          have hck : Nat.Coprime (d * k) L ↔ Nat.Coprime k L :=
            ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2,
              fun h => Nat.coprime_mul_iff_left.mpr ⟨hcopd, h⟩⟩
          simp only [Finset.mem_filter, hck]
          tauto
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [hsum_real, Complex.norm_real, Real.norm_eq_abs]
      -- Expand indicator via powerset inclusion-exclusion and swap sums
      have hIE :
          (∑ k ∈ (Finset.Icc 1 (2 * M)).filter (fun k => M ≤ d * k ∧ d * k ≤ 2 * M),
            (if Nat.Coprime k L then (1 : ℝ) else 0) *
              ((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ))) =
          ∑ S ∈ L.primeFactors.powerset,
            let e : ℕ := ∏ p ∈ S, p
            ((-1 : ℝ) ^ S.card * ((chi4 (d * e) : ℝ) / ((d * e : ℕ) : ℝ))) *
              (∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => M ≤ (d * e) * j ∧ (d * e) * j ≤ 2 * M),
                (chi4 j : ℝ) * (Wm ((((d * e) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) / (j : ℝ))) := by
        have h1 :
            (∑ k ∈ (Finset.Icc 1 (2 * M)).filter (fun k => M ≤ d * k ∧ d * k ≤ 2 * M),
              (if Nat.Coprime k L then (1 : ℝ) else 0) *
                ((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ))) =
            ∑ k ∈ (Finset.Icc 1 (2 * M)).filter (fun k => M ≤ d * k ∧ d * k ≤ 2 * M),
              ∑ S ∈ L.primeFactors.powerset,
                if (∏ p ∈ S, p) ∣ k then
                  (-1 : ℝ) ^ S.card *
                    ((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ))
                else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [coprime_indicator_eq_sum_powerset hLpos k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs <;> ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S hS => ?_
        dsimp only
        let e : ℕ := ∏ p ∈ S, p
        have he1 : 1 ≤ e := by
          have hSprimes : ∀ p ∈ S, p.Prime := fun p hp =>
            Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
          exact Nat.pos_of_ne_zero (primeFactors_prod_primes hSprimes).1
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun k => k / e) ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨hk1, hdvd⟩ := Finset.mem_filter.mp hk
          obtain ⟨hkIcc, hlo, hhi⟩ := Finset.mem_filter.mp hk1
          have hmul : e * (k / e) = k := Nat.mul_div_cancel' hdvd
          have hj1 : 1 ≤ k / e :=
            Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hkIcc).1 hdvd) (by omega)
          have hj2 : k / e ≤ 2 * M := (Nat.div_le_self k e).trans (Finset.mem_Icc.mp hkIcc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩,
            by rwa [mul_assoc, hmul], by rwa [mul_assoc, hmul]⟩
        · intro k1 hk1 k2 hk2 heq
          have h1' : e ∣ k1 := (Finset.mem_filter.mp hk1).2
          have h2' : e ∣ k2 := (Finset.mem_filter.mp hk2).2
          dsimp only at heq
          calc k1 = e * (k1 / e) := (Nat.mul_div_cancel' h1').symm
            _ = e * (k2 / e) := by rw [heq]
            _ = k2 := Nat.mul_div_cancel' h2'
        · intro j hj
          obtain ⟨hjIcc, hlo, hhi⟩ := Finset.mem_filter.mp hj
          have hej1 : 1 ≤ e * j := Nat.mul_pos (by omega) (Finset.mem_Icc.mp hjIcc).1
          have hej2 : e * j ≤ 2 * M := by
            have h1' : 1 * (e * j) ≤ d * (e * j) := Nat.mul_le_mul_right _ hd1
            have h2' : d * (e * j) ≤ 2 * M := by simpa [e, mul_assoc] using hhi
            omega
          refine ⟨e * j, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hej1, hej2⟩,
              by rwa [← mul_assoc], by rwa [← mul_assoc]⟩, dvd_mul_right e j⟩, ?_⟩
          exact Nat.mul_div_cancel_left j (by omega)
        · intro k hk
          have hdvd : e ∣ k := (Finset.mem_filter.mp hk).2
          have hmul : e * (k / e) = k := Nat.mul_div_cancel' hdvd
          have hdk : d * k = (d * e) * (k / e) := by rw [mul_assoc, hmul]
          have harg_eq :
              (((d * k : ℕ) : ℝ) / (M : ℝ)) =
                (((d * ∏ p ∈ S, p : ℕ) : ℝ) * ((k / e : ℕ) : ℝ) / (M : ℝ)) := by
            rw [hdk]
            dsimp only [e]
            rw [Nat.cast_mul]
          have hden_eq :
              (((d * k : ℕ) : ℝ)) =
                (((d * ∏ p ∈ S, p : ℕ) : ℝ) * ((k / e : ℕ) : ℝ)) := by
            rw [hdk]
            dsimp only [e]
            rw [Nat.cast_mul]
          rw [harg_eq, hden_eq, hdk, chi4_mul]
          dsimp only [e]
          push_cast
          ring
      rw [hIE]
      calc
        |∑ S ∈ L.primeFactors.powerset,
            ((-1 : ℝ) ^ S.card * ((chi4 (d * ∏ p ∈ S, p) : ℝ) / ((d * ∏ p ∈ S, p : ℕ) : ℝ))) *
              (∑ j ∈ (Finset.Icc 1 (2 * M)).filter
                  (fun j => M ≤ (d * ∏ p ∈ S, p) * j ∧ (d * ∏ p ∈ S, p) * j ≤ 2 * M),
                (chi4 j : ℝ) * (Wm ((((d * ∏ p ∈ S, p) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) / (j : ℝ)))|
          ≤ ∑ S ∈ L.primeFactors.powerset,
              |((-1 : ℝ) ^ S.card * ((chi4 (d * ∏ p ∈ S, p) : ℝ) / ((d * ∏ p ∈ S, p : ℕ) : ℝ))) *
                (∑ j ∈ (Finset.Icc 1 (2 * M)).filter
                    (fun j => M ≤ (d * ∏ p ∈ S, p) * j ∧ (d * ∏ p ∈ S, p) * j ≤ 2 * M),
                  (chi4 j : ℝ) *
                    (Wm ((((d * ∏ p ∈ S, p) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) / (j : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ L.primeFactors.powerset, (3 * B0 + 2 * B1) / (M : ℝ) := by
            refine Finset.sum_le_sum fun S hS => ?_
            let e : ℕ := ∏ p ∈ S, p
            have hSprimes : ∀ p ∈ S, p.Prime := fun p hp =>
              Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
            have he1 : 1 ≤ e := Nat.pos_of_ne_zero (primeFactors_prod_primes hSprimes).1
            have hde1 : 1 ≤ d * e := Nat.mul_pos hd1 he1
            have hde_pos : (0 : ℝ) < ((d * e : ℕ) : ℝ) := by positivity
            have habs_pre :
                |(-1 : ℝ) ^ S.card * ((chi4 (d * e) : ℝ) / ((d * e : ℕ) : ℝ))| ≤
                  1 / ((d * e : ℕ) : ℝ) := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
                abs_of_pos hde_pos]
              exact div_le_div_of_nonneg_right (abs_chi4_le_one _) hde_pos.le
            have habel := abs_sum_chi4_Wm_div_le Wm B0 B1 hB0 hB1 hWm0 hWm1 M (d * e) hM hde1
            rw [abs_mul]
            calc
              |(-1 : ℝ) ^ S.card * ((chi4 (d * e) : ℝ) / ((d * e : ℕ) : ℝ))| *
                  |∑ j ∈ (Finset.Icc 1 (2 * M)).filter
                      (fun j => M ≤ (d * e) * j ∧ (d * e) * j ≤ 2 * M),
                    (chi4 j : ℝ) * (Wm (((d * e : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) / (j : ℝ))|
                ≤ (1 / ((d * e : ℕ) : ℝ)) *
                    ((3 * B0 + 2 * B1) * (((d * e : ℕ) : ℝ) / (M : ℝ))) :=
                  mul_le_mul habs_pre habel (abs_nonneg _) (by positivity)
              _ = (3 * B0 + 2 * B1) / (M : ℝ) := by field_simp [hde_pos.ne', hMpos.ne']
        _ = (3 * B0 + 2 * B1) * (2 : ℝ) ^ L.primeFactors.card / (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
    · -- When ¬ Coprime d L, gFun N r d = 0
      have hg0 : gFun N r d = 0 := by
        unfold gFun
        have hcopd' : ¬ Nat.Coprime d (Lbad N) := hcopd
        simp [hcopd']
      rw [hg0, zero_mul, norm_zero, zero_mul]
  -- Step 3: Sum over d ∈ [1, 2M] using Stepanov bound + subpower bounds
  rw [hstep1]
  have hsum_g :
      ∑ d ∈ Finset.Icc 1 (2 * M), ‖gFun N r d‖ ≤
        K1 * (2 : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) * (2 * Real.sqrt 2 * Real.sqrt (M : ℝ)) := by
    have hterm : ∀ d ∈ Finset.Icc 1 (2 * M),
        ‖gFun N r d‖ ≤ K1 * ((2 * M : ℕ) : ℝ) ^ (ε / 4) * (1 / Real.sqrt (d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd2 : d ≤ 2 * M := (Finset.mem_Icc.mp hd).2
      have h1 := norm_gFun_le (N := N) (r := r) hd1
      have h2 := hpow1 d hd1
      have h3 : (d : ℝ) ^ (ε / 4) ≤ ((2 * M : ℕ) : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hd2) (by linarith)
      calc
        ‖gFun N r d‖ ≤ (1000 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ) := h1
        _ ≤ (K1 * (d : ℝ) ^ (ε / 4)) / Real.sqrt (d : ℝ) :=
            div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ ≤ (K1 * ((2 * M : ℕ) : ℝ) ^ (ε / 4)) / Real.sqrt (d : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left h3 hK1.le
        _ = K1 * ((2 * M : ℕ) : ℝ) ^ (ε / 4) * (1 / Real.sqrt (d : ℝ)) := by ring
    have h2M_rpow : ((2 * M : ℕ) : ℝ) ^ (ε / 4) = (2 : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) := by
      push_cast
      exact Real.mul_rpow (by positivity) (Nat.cast_nonneg M)
    have h2M_sqrt : Real.sqrt ((2 * M : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      push_cast
      exact Real.sqrt_mul (by positivity) (M : ℝ)
    calc
      ∑ d ∈ Finset.Icc 1 (2 * M), ‖gFun N r d‖
        ≤ ∑ d ∈ Finset.Icc 1 (2 * M),
            K1 * ((2 * M : ℕ) : ℝ) ^ (ε / 4) * (1 / Real.sqrt (d : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = K1 * ((2 * M : ℕ) : ℝ) ^ (ε / 4) * ∑ d ∈ Finset.Icc 1 (2 * M), 1 / Real.sqrt (d : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ K1 * ((2 * M : ℕ) : ℝ) ^ (ε / 4) * (2 * Real.sqrt ((2 * M : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (2 * M)) (by positivity)
      _ = K1 * (2 : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) * (2 * Real.sqrt 2 * Real.sqrt (M : ℝ)) := by
          rw [h2M_rpow, h2M_sqrt]; ring
  have hL_bound :
      (2 : ℝ) ^ L.primeFactors.card ≤
        K2 * ((6 * 11 * 59 * 577 : ℕ) : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) := by
    have h1 := hpow2 L hLpos
    have hL_eq : (L : ℝ) ^ (ε / 4) =
        ((6 * 11 * 59 * 577 : ℕ) : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) := by
      have : (L : ℝ) = ((6 * 11 * 59 * 577 : ℕ) : ℝ) * (N : ℝ) := by
        unfold L Lbad; push_cast; ring
      rw [this, Real.mul_rpow (by positivity) (Nat.cast_nonneg N)]
    rw [hL_eq] at h1
    linarith
  have hNM_rpow :
      (N : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) ≤ ((N : ℝ) * ((R * M : ℕ) : ℝ)) ^ (ε / 2) := by
    have h1 : (N : ℝ) * (M : ℝ) ≤ (N : ℝ) * ((R * M : ℕ) : ℝ) := by
      have hM_le : (M : ℝ) ≤ ((R * M : ℕ) : ℝ) := by
        have : M ≤ R * M := Nat.le_mul_of_pos_left M (by omega)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg N)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) * ((R * M : ℕ) : ℝ) := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1RM : (1 : ℝ) ≤ ((R * M : ℕ) : ℝ) := by
        have : 1 ≤ R * M := Nat.mul_pos hR hM
        exact_mod_cast this
      nlinarith
    calc
      (N : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4)
        = ((N : ℝ) * (M : ℝ)) ^ (ε / 4) :=
          (Real.mul_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg M)).symm
      _ ≤ ((N : ℝ) * ((R * M : ℕ) : ℝ)) ^ (ε / 4) :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ ≤ ((N : ℝ) * ((R * M : ℕ) : ℝ)) ^ (ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  have hsqrtM : Real.sqrt (M : ℝ) / (M : ℝ) = 1 / Real.sqrt (M : ℝ) := by
    have hsM0 : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
    field_simp [hsM0, hMpos.ne']
    nlinarith [hsqM]
  calc
    ‖∑ d ∈ Finset.Icc 1 (2 * M),
        gFun N r d *
          (∑ k ∈ (Finset.Icc 1 (2 * M)).filter
              (fun k => M ≤ d * k ∧ d * k ≤ 2 * M ∧ Nat.Coprime (d * k) L),
            (((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ) : ℝ) : ℂ))‖
      ≤ ∑ d ∈ Finset.Icc 1 (2 * M),
          ‖gFun N r d *
            (∑ k ∈ (Finset.Icc 1 (2 * M)).filter
                (fun k => M ≤ d * k ∧ d * k ≤ 2 * M ∧ Nat.Coprime (d * k) L),
              (((chi4 (d * k) : ℝ) * Wm (((d * k : ℕ) : ℝ) / (M : ℝ)) / ((d * k : ℕ) : ℝ) : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (2 * M),
          ‖gFun N r d‖ * ((3 * B0 + 2 * B1) * (2 : ℝ) ^ L.primeFactors.card / (M : ℝ)) :=
        Finset.sum_le_sum hinner_bound
    _ = (∑ d ∈ Finset.Icc 1 (2 * M), ‖gFun N r d‖) *
          ((3 * B0 + 2 * B1) * (2 : ℝ) ^ L.primeFactors.card / (M : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ (K1 * (2 : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) * (2 * Real.sqrt 2 * Real.sqrt (M : ℝ))) *
          ((3 * B0 + 2 * B1 + 1) *
            (K2 * ((6 * 11 * 59 * 577 : ℕ) : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4)) / (M : ℝ)) := by
        refine mul_le_mul hsum_g ?_ (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ hMpos.le
        exact mul_le_mul (by linarith) hL_bound (by positivity) (by positivity)
    _ = Cconst * ((N : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4)) * (Real.sqrt (M : ℝ) / (M : ℝ)) := by
        dsimp [Cconst]; ring
    _ = Cconst * ((N : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4)) / Real.sqrt (M : ℝ) := by
        rw [hsqrtM]; ring
    _ ≤ Cconst * ((N : ℝ) * ((R * M : ℕ) : ℝ)) ^ (ε / 2) / Real.sqrt (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hNM_rpow (by positivity)

/-! ### Section 5: Compact-support bump Schwartz map and dyadic shell bound for `S_h(r)` -/

private noncomputable def bump23 : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private noncomputable def bumpSchwartz : SchwartzMap (ℝ × ℝ) ℂ where
  toFun x := (bump23 x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (bump23.contDiff : ContDiff ℝ ∞ (bump23 : ℝ × ℝ → ℝ))
  decay' k n := by
    have hsmooth : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (bump23 x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (bump23.contDiff : ContDiff ℝ ∞ (bump23 : ℝ × ℝ → ℝ))
    have hcs : HasCompactSupport (fun x : ℝ × ℝ => (bump23 x : ℂ)) :=
      bump23.hasCompactSupport.comp_left Complex.ofReal_zero
    obtain ⟨A, hA0, hA⟩ := hcs.exists_bound_iteratedFDeriv hsmooth n
    refine ⟨(3 : ℝ) ^ k * A, fun x => ?_⟩
    by_cases hx : x ∈ closedBall (0 : ℝ × ℝ) 3
    · have hxn : ‖x‖ ≤ 3 := by simpa [mem_closedBall_zero_iff] using hx
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hxn k) (hA n le_rfl x)
        (norm_nonneg _) (by positivity)
    · have hnot_ts : x ∉ tsupport (bump23 : ℝ × ℝ → ℝ) := by
        rwa [bump23.tsupport_eq]
      have hev0 : (fun y : ℝ × ℝ => (bump23 y : ℂ)) =ᶠ[nhds x] (0 : ℝ × ℝ → ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_ts] with y hy
        simp [hy]
      have hiter0 : iteratedFDeriv ℝ n (fun y : ℝ × ℝ => (bump23 y : ℂ)) x = 0 := by
        simp [(hev0.iteratedFDeriv ℝ n).eq_of_nhds]
      rw [hiter0, norm_zero, mul_zero]
      positivity

private lemma bumpSchwartz_norm_eq_one {x : ℝ × ℝ} (hx : ‖x‖ ≤ 2) :
    ‖bumpSchwartz x‖ = 1 := by
  have h1 : bump23 x = 1 := bump23.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  change ‖(bump23 x : ℂ)‖ = 1
  rw [h1, Complex.ofReal_one, norm_one]

private lemma norm_Psi_le (d N : ℕ) (h : ℤ × ℤ) : ‖Psi d N h‖ ≤ (d : ℝ) ^ 2 := by
  unfold Psi
  calc
    ‖∑ z ∈ Finset.range d ×ˢ Finset.range d,
        if F0 z.1 z.2 % d = N % d then
          eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
        else 0‖
      ≤ ∑ z ∈ Finset.range d ×ˢ Finset.range d,
          ‖if F0 z.1 z.2 % d = N % d then
            eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ Finset.range d ×ˢ Finset.range d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs
        · rw [norm_eC]
        · rw [norm_zero]; exact zero_le_one
    _ = (d : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, mul_one,
          Nat.cast_mul, sq]

private lemma sum_Icc_neg_one_div_sq_le (M : ℕ) :
    ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (1 + |(a : ℝ)|) ^ 2 ≤ 3 := by
  have h1d : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 ≤ 1 := by
    intro k
    have hterm : ∀ n ∈ Finset.Icc 1 k,
        (1 : ℝ) / (1 + (n : ℝ)) ^ 2 ≤ (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsub : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
          1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hnpos.ne']; ring
      rw [hsub]
      apply one_div_le_one_div_of_le (mul_pos hnpos hn1pos)
      push_cast
      nlinarith
    have hIco : Finset.Icc 1 k = Finset.Ico 1 (1 + k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    calc
      ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / (1 + (n : ℝ)) ^ 2
        ≤ ∑ n ∈ Finset.Ico 1 (1 + k), ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
          rw [← hIco]; exact Finset.sum_le_sum hterm
      _ = 1 / (1 : ℝ) - 1 / ((1 + k : ℕ) : ℝ) := sum_inv_sub_succ 1 k
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / ((1 + k : ℕ) : ℝ) := by positivity
          linarith
  induction M with
  | zero => simp
  | succ k _ =>
    have hsplit :
        Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (0 : ℤ)
            ((Finset.Icc 1 (k + 1)).image (fun n : ℕ => (n : ℤ)) ∪
              (Finset.Icc 1 (k + 1)).image (fun n : ℕ => -(n : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hz
        rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · right; right
          refine ⟨z.natAbs, ⟨by omega, by omega⟩, ?_⟩
          omega
        · left; rfl
        · right; left
          refine ⟨z.natAbs, ⟨by omega, by omega⟩, ?_⟩
          omega
      · rintro (rfl | ⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩) <;> omega
    have h0not : (0 : ℤ) ∉
        ((Finset.Icc 1 (k + 1)).image (fun n : ℕ => (n : ℤ)) ∪
          (Finset.Icc 1 (k + 1)).image (fun n : ℕ => -(n : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro n hn h0 <;> omega
    have hdisj : Disjoint
        ((Finset.Icc 1 (k + 1)).image (fun n : ℕ => (n : ℤ)))
        ((Finset.Icc 1 (k + 1)).image (fun n : ℕ => -(n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨n1, hn1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨n2, hn2, h2⟩ := Finset.mem_image.mp hz2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj]
    have hpos_sum :
        ∑ a ∈ (Finset.Icc 1 (k + 1)).image (fun n : ℕ => (n : ℤ)),
          (1 : ℝ) / (1 + |(a : ℝ)|) ^ 2 =
        ∑ n ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      rw [Finset.sum_image (g := fun n : ℕ => (n : ℤ))
        (fun x _ y _ h => by dsimp only at h; exact_mod_cast h)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have hneg_sum :
        ∑ a ∈ (Finset.Icc 1 (k + 1)).image (fun n : ℕ => -(n : ℤ)),
          (1 : ℝ) / (1 + |(a : ℝ)|) ^ 2 =
        ∑ n ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      rw [Finset.sum_image (g := fun n : ℕ => -(n : ℤ))
        (fun x _ y _ h => by dsimp only at h; omega)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rw [hpos_sum, hneg_sum]
    have h0val : (1 : ℝ) / (1 + |((0 : ℤ) : ℝ)|) ^ 2 = 1 := by norm_num
    rw [h0val]
    linarith [h1d (k + 1)]

private lemma summable_two_dim_inv_sq :
    Summable (fun h : ℤ × ℤ =>
      ((1 : ℝ) / (1 + |(h.1 : ℝ)|) ^ 2) * ((1 : ℝ) / (1 + |(h.2 : ℝ)|) ^ 2)) := by
  refine summable_of_sum_le (c := 9) (fun _ => by positivity) fun s => ?_
  let M : ℕ := s.sup (fun h => max h.1.natAbs h.2.natAbs)
  have hsub : s ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro h hh
    have hm : max h.1.natAbs h.2.natAbs ≤ M :=
      Finset.le_sup (f := fun h : ℤ × ℤ => max h.1.natAbs h.2.natAbs) hh
    have h1 : h.1.natAbs ≤ M := le_trans (le_max_left _ _) hm
    have h2 : h.2.natAbs ≤ M := le_trans (le_max_right _ _) hm
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc
    ∑ h ∈ s, ((1 : ℝ) / (1 + |(h.1 : ℝ)|) ^ 2) * ((1 : ℝ) / (1 + |(h.2 : ℝ)|) ^ 2)
      ≤ ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((1 : ℝ) / (1 + |(h.1 : ℝ)|) ^ 2) * ((1 : ℝ) / (1 + |(h.2 : ℝ)|) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (1 + |(a : ℝ)|) ^ 2) *
          (∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (1 + |(b : ℝ)|) ^ 2) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
    _ ≤ 3 * 3 := by
        refine mul_le_mul (sum_Icc_neg_one_div_sq_le M) (sum_Icc_neg_one_div_sq_le M) ?_ (by norm_num)
        exact Finset.sum_nonneg fun _ _ => by positivity
    _ = 9 := by norm_num

private lemma summable_schwartz_scale (W : SchwartzMap (ℝ × ℝ) ℂ) (α : ℝ) (hα : 0 < α) :
    Summable (fun h : ℤ × ℤ => ‖W (α * (h.1 : ℝ), α * (h.2 : ℝ))‖) := by
  have h2d := summable_two_dim_inv_sq
  let A0 : ℝ := SchwartzMap.seminorm ℝ 0 0 W
  let A4 : ℝ := SchwartzMap.seminorm ℝ 4 0 W
  let C : ℝ := 16 * (A0 + A4 / α ^ 4)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h2d.mul_left C)
  intro h
  let x : ℝ × ℝ := (α * (h.1 : ℝ), α * (h.2 : ℝ))
  have hnorm_x : ‖x‖ = α * max |(h.1 : ℝ)| |(h.2 : ℝ)| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hα, ← mul_max_of_nonneg _ _ hα.le]
  have h0 : ‖W x‖ ≤ A0 := W.norm_le_seminorm ℝ x
  have h4 : ‖x‖ ^ 4 * ‖W x‖ ≤ A4 := W.norm_pow_mul_le_seminorm ℝ 4 x
  have hmax_ge :
      (1 + |(h.1 : ℝ)|) * (1 + |(h.2 : ℝ)|) ≤ (1 + max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 2 := by
    have h1 : 1 + |(h.1 : ℝ)| ≤ 1 + max |(h.1 : ℝ)| |(h.2 : ℝ)| := by
      linarith [le_max_left |(h.1 : ℝ)| |(h.2 : ℝ)|]
    have h2 : 1 + |(h.2 : ℝ)| ≤ 1 + max |(h.1 : ℝ)| |(h.2 : ℝ)| := by
      linarith [le_max_right |(h.1 : ℝ)| |(h.2 : ℝ)|]
    nlinarith [abs_nonneg (h.1 : ℝ), abs_nonneg (h.2 : ℝ)]
  have hpow4 :
      (1 + max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4 ≤ 16 * (1 + (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4) := by
    set u := max |(h.1 : ℝ)| |(h.2 : ℝ)|
    have hu : 0 ≤ u := le_trans (abs_nonneg _) (le_max_left _ _)
    by_cases hle : u ≤ 1
    · have : (1 + u) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      nlinarith [pow_nonneg hu 4]
    · push Not at hle
      have : (1 + u) ^ 4 ≤ (2 * u) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      nlinarith [pow_nonneg hu 4]
  have hden_pos : (0 : ℝ) < (1 + |(h.1 : ℝ)|) ^ 2 * (1 + |(h.2 : ℝ)|) ^ 2 := by positivity
  have hden_le :
      (1 + |(h.1 : ℝ)|) ^ 2 * (1 + |(h.2 : ℝ)|) ^ 2 ≤
        16 * (1 + (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4) := by
    have hsq : ((1 + |(h.1 : ℝ)|) * (1 + |(h.2 : ℝ)|)) ^ 2 ≤
        ((1 + max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmax_ge 2
    linarith [hsq, hpow4,
      (show ((1 + |(h.1 : ℝ)|) * (1 + |(h.2 : ℝ)|)) ^ 2 =
          (1 + |(h.1 : ℝ)|) ^ 2 * (1 + |(h.2 : ℝ)|) ^ 2 by ring),
      (show ((1 + max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 2) ^ 2 =
          (1 + max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4 by ring)]
  have hnum_le :
      (1 + (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4) * ‖W x‖ ≤ A0 + A4 / α ^ 4 := by
    have h4' : (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4 * ‖W x‖ ≤ A4 / α ^ 4 := by
      rw [le_div_iff₀ (pow_pos hα 4)]
      have hmul : (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4 * ‖W x‖ * α ^ 4 = ‖x‖ ^ 4 * ‖W x‖ := by
        rw [hnorm_x, mul_pow]; ring
      linarith [h4]
    linarith
  have hfinal :
      (1 + |(h.1 : ℝ)|) ^ 2 * (1 + |(h.2 : ℝ)|) ^ 2 * ‖W x‖ ≤ C := by
    calc
      (1 + |(h.1 : ℝ)|) ^ 2 * (1 + |(h.2 : ℝ)|) ^ 2 * ‖W x‖
        ≤ 16 * (1 + (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4) * ‖W x‖ :=
          mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)
      _ = 16 * ((1 + (max |(h.1 : ℝ)| |(h.2 : ℝ)|) ^ 4) * ‖W x‖) := by ring
      _ ≤ 16 * (A0 + A4 / α ^ 4) := by linarith
  have hrhs : C * ((1 / (1 + |(h.1 : ℝ)|) ^ 2) * (1 / (1 + |(h.2 : ℝ)|) ^ 2)) =
      C / ((1 + |(h.1 : ℝ)|) ^ 2 * (1 + |(h.2 : ℝ)|) ^ 2) := by
    have h1p : (1 + |(h.1 : ℝ)|) ^ 2 ≠ 0 := by positivity
    have h2p : (1 + |(h.2 : ℝ)|) ^ 2 ≠ 0 := by positivity
    field_simp [h1p, h2p]
  rw [hrhs, le_div_iff₀ hden_pos]
  linarith

private lemma summable_h_term (W : SchwartzMap (ℝ × ℝ) ℂ) (d N : ℕ) (α : ℝ) (hα : 0 < α) :
    Summable (fun h : ℤ × ℤ =>
      if h = (0, 0) then (0 : ℝ) else ‖W (α * (h.1 : ℝ), α * (h.2 : ℝ)) * Psi d N h‖) := by
  refine Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) ?_
    ((summable_schwartz_scale W α hα).mul_right ((d : ℝ) ^ 2))
  intro h
  split_ifs
  · positivity
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_Psi_le d N h) (norm_nonneg _)

private lemma summable_h_Kd (W : SchwartzMap (ℝ × ℝ) ℂ) (d N : ℕ) (H : ℝ) (hH : 0 < H) :
    Summable (fun h : ℤ × ℤ =>
      if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖) := by
  have h1 := (summable_h_term W d N H⁻¹ (inv_pos.mpr hH)).mul_left ((Real.sqrt (d : ℝ))⁻¹)
  refine Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) ?_ h1
  intro h
  split_ifs
  · simp
  · rw [norm_mul, norm_Kd, norm_mul, div_eq_inv_mul, div_eq_inv_mul]
    linarith [show ‖W (H⁻¹ * (h.1 : ℝ), H⁻¹ * (h.2 : ℝ))‖ *
        ((Real.sqrt (d : ℝ))⁻¹ * ‖Psi d N h‖) =
      (Real.sqrt (d : ℝ))⁻¹ * (‖W (H⁻¹ * (h.1 : ℝ), H⁻¹ * (h.2 : ℝ))‖ * ‖Psi d N h‖) by ring]

private lemma h_sum_bound_of_conjunct3
    (hConj3 :
      ∀ (W : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N d : ℕ) (H : ℝ),
            1 ≤ N → 1 ≤ d → Nat.Coprime d (Lbad N) → 1 ≤ H →
            (∑' h : ℤ × ℤ, if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖) ≤
              C * (d : ℝ) ^ ε * (H ^ 2 + H))
    (Φ : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ch : ℝ, 0 < Ch ∧
      ∀ (N R r : ℕ) (P : ℝ),
        1 ≤ N → 1 ≤ R → 1 ≤ P →
        r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N)) →
        (P ^ 2 / ((r : ℝ) ^ 2)) *
          ‖∑' h : ℤ × ℤ,
            if h = (0, 0) then (0 : ℂ)
            else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h‖ ≤
          Ch * (R : ℝ) ^ (ε / 2) * Real.sqrt (R : ℝ) * (1 + P / (R : ℝ)) := by
  obtain ⟨C1, hC1, hbound1⟩ := hConj3 Φ (ε / 2) (by linarith)
  obtain ⟨C2, hC2, hbound2⟩ := hConj3 bumpSchwartz (ε / 2) (by linarith)
  let A4 : ℝ := SchwartzMap.seminorm ℝ 4 0 Φ
  have hA4 : 0 ≤ A4 := apply_nonneg _ _
  let Ch : ℝ := max (2 * C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2)
    ((8 / 3 : ℝ) * (A4 + 1) * C2 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2)
  refine ⟨Ch, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun N R r P hN hR hP hr => ?_⟩
  obtain ⟨hrIcc, hrcop⟩ := Finset.mem_filter.mp hr
  have hrR : R ≤ r := (Finset.mem_Icc.mp hrIcc).1
  have hr2R : r ≤ 2 * R := (Finset.mem_Icc.mp hrIcc).2
  have hr1 : 1 ≤ r := le_trans hR hrR
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hPpos : (0 : ℝ) < P := by linarith
  have hsqrt_r : Real.sqrt (r : ℝ) ≤ Real.sqrt 2 * Real.sqrt (R : ℝ) := by
    have hle : (r : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hr2R
    calc Real.sqrt (r : ℝ) ≤ Real.sqrt (2 * (R : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt (R : ℝ) := Real.sqrt_mul (by positivity) (R : ℝ)
  have hr_rpow : (r : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2) := by
    have hle : (r : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hr2R
    calc (r : ℝ) ^ (ε / 2) ≤ (2 * (R : ℝ)) ^ (ε / 2) :=
          Real.rpow_le_rpow hrpos.le hle (by linarith)
      _ = (2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2) := Real.mul_rpow (by positivity) hRpos.le
  -- Summability of the complex h-sum
  have hsumm :
      Summable (fun h : ℤ × ℤ =>
        ‖if h = (0, 0) then (0 : ℂ)
          else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h‖) := by
    have hs := summable_h_term Φ r N (P / (r : ℝ)) (div_pos hPpos hrpos)
    refine hs.congr fun h => ?_
    split_ifs
    · simp
    · have harg_eq : (P / (r : ℝ) * (h.1 : ℝ), P / (r : ℝ) * (h.2 : ℝ)) =
          (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) := by ext <;> ring
      rw [harg_eq]
  have hnorm_tsum :
      ‖∑' h : ℤ × ℤ,
        if h = (0, 0) then (0 : ℂ)
        else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h‖ ≤
      Real.sqrt (r : ℝ) *
        ∑' h : ℤ × ℤ,
          if h = (0, 0) then (0 : ℝ)
          else ‖Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Kd r N h‖ := by
    have h1 := norm_tsum_le_tsum_norm hsumm
    rw [← tsum_mul_left]
    refine h1.trans_eq (tsum_congr fun h => ?_)
    split_ifs
    · simp
    · rw [norm_mul, norm_mul, norm_Kd]
      have hsr0 : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
      field_simp [hsr0]
  -- Split into Case 1 (P ≤ r) and Case 2 (r < P)
  by_cases hPr : P ≤ (r : ℝ)
  · -- Case 1: H = r / P ≥ 1, apply Conjunct 3 directly to Φ
    let H : ℝ := (r : ℝ) / P
    have hH1 : 1 ≤ H := (one_le_div hPpos).mpr hPr
    have harg : ∀ h : ℤ × ℤ,
        (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) =
          ((h.1 : ℝ) / H, (h.2 : ℝ) / H) := by
      intro h
      dsimp [H]
      ext <;> field_simp [hrpos.ne', hPpos.ne']
    have hc3 := hbound1 N r H hN hr1 hrcop hH1
    have htsum_le :
        (∑' h : ℤ × ℤ,
          if h = (0, 0) then (0 : ℝ)
          else ‖Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Kd r N h‖) ≤
          C1 * (r : ℝ) ^ (ε / 2) * (H ^ 2 + H) := by
      simpa only [harg] using hc3
    have hcomb : (P ^ 2 / (r : ℝ) ^ 2) * (H ^ 2 + H) ≤ 1 + P / (R : ℝ) := by
      have h1 : (P ^ 2 / (r : ℝ) ^ 2) * (H ^ 2 + H) = 1 + P / (r : ℝ) := by
        dsimp [H]; field_simp [hrpos.ne', hPpos.ne']
      rw [h1]
      have hRr : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR
      have : P / (r : ℝ) ≤ P / (R : ℝ) := div_le_div_of_nonneg_left hPpos.le hRpos hRr
      linarith
    have hCh_ge : 2 * C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2 ≤ Ch := le_max_left _ _
    calc
      (P ^ 2 / ((r : ℝ) ^ 2)) *
          ‖∑' h : ℤ × ℤ,
            if h = (0, 0) then (0 : ℂ)
            else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h‖
        ≤ (P ^ 2 / ((r : ℝ) ^ 2)) *
            (Real.sqrt (r : ℝ) * (C1 * (r : ℝ) ^ (ε / 2) * (H ^ 2 + H))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hnorm_tsum.trans (mul_le_mul_of_nonneg_left htsum_le (Real.sqrt_nonneg _))
      _ = C1 * (r : ℝ) ^ (ε / 2) * Real.sqrt (r : ℝ) * ((P ^ 2 / (r : ℝ) ^ 2) * (H ^ 2 + H)) := by
          ring
      _ ≤ C1 * ((2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) * (Real.sqrt 2 * Real.sqrt (R : ℝ)) *
            (1 + P / (R : ℝ)) := by
          have h1 : C1 * (r : ℝ) ^ (ε / 2) * Real.sqrt (r : ℝ) ≤
              C1 * ((2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) * (Real.sqrt 2 * Real.sqrt (R : ℝ)) := by
            have hA : C1 * (r : ℝ) ^ (ε / 2) ≤ C1 * ((2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left hr_rpow hC1.le
            exact mul_le_mul hA hsqrt_r (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul h1 hcomb (by positivity) (by positivity)
      _ = (C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2) * (R : ℝ) ^ (ε / 2) * Real.sqrt (R : ℝ) *
            (1 + P / (R : ℝ)) := by ring
      _ ≤ Ch * (R : ℝ) ^ (ε / 2) * Real.sqrt (R : ℝ) * (1 + P / (R : ℝ)) := by
          have hle1 : C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2 ≤ Ch := by
            have : C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2 ≤
                2 * C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2 := by
              nlinarith [show (0 : ℝ) ≤ C1 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2 by positivity]
            exact this.trans hCh_ge
          gcongr
  · -- Case 2: r < P — dyadic shell partition 2^k ≤ max |h1| |h2| < 2^(k+1) with bumpSchwartz
    push Not at hPr
    let fKd : ℤ × ℤ → ℝ := fun h =>
      if h = (0, 0) then (0 : ℝ)
      else ‖Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Kd r N h‖
    have hdyadic_tsum :
        (∑' h : ℤ × ℤ, fKd h) ≤ (8 / 3 : ℝ) * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 := by
      refine Real.tsum_le_of_sum_le (fun h => by dsimp [fKd]; split_ifs <;> positivity) fun s => ?_
      let shell : ℤ × ℤ → ℕ := fun h => Nat.log 2 (max h.1.natAbs h.2.natAbs)
      let K : ℕ := s.sup shell
      have hmaps : ∀ h ∈ s, shell h ∈ Finset.range (K + 1) := by
        intro h hh
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := shell) hh)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hshell_le : ∀ k ∈ Finset.range (K + 1),
          (∑ h ∈ s.filter (fun h => shell h = k), fKd h) ≤
            2 * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 * ((1 / 4 : ℝ) ^ k) := by
        intro k _
        let Hk : ℝ := (2 : ℝ) ^ k
        have hHk1 : 1 ≤ Hk := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hHk_pos : 0 < Hk := by positivity
        have hterm_le : ∀ h ∈ s.filter (fun h => shell h = k),
            fKd h ≤
              (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) *
                (if h = (0, 0) then (0 : ℝ)
                  else ‖bumpSchwartz ((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk) * Kd r N h‖) := by
          intro h hh
          have hsk : shell h = k := (Finset.mem_filter.mp hh).2
          dsimp [fKd]
          split_ifs with h0
          · simp
          · let m : ℕ := max h.1.natAbs h.2.natAbs
            have hm1 : 1 ≤ m := by
              by_contra hlt
              have hm0 : m = 0 := by omega
              have h10 : h.1.natAbs = 0 := Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) hm0.le)
              have h20 : h.2.natAbs = 0 := Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hm0.le)
              apply h0
              ext
              · exact Int.natAbs_eq_zero.mp h10
              · exact Int.natAbs_eq_zero.mp h20
            have hlo_nat : 2 ^ k ≤ m := by
              rw [← hsk]; exact Nat.pow_log_le_self 2 (by omega)
            have hhi_nat : m < 2 ^ (k + 1) := by
              rw [← hsk]; exact Nat.lt_pow_succ_log_self (by norm_num) m
            have hm_norm : ‖((h.1 : ℝ), (h.2 : ℝ))‖ = (m : ℝ) := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
              have ha1 : |(h.1 : ℝ)| = (h.1.natAbs : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              have ha2 : |(h.2 : ℝ)| = (h.2.natAbs : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [ha1, ha2, Nat.cast_max]
            have hnorm_scaled_le2 : ‖((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk)‖ ≤ 2 := by
              have hsc : ‖((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk)‖ = (m : ℝ) / Hk := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
                  abs_of_pos hHk_pos, div_eq_inv_mul, div_eq_inv_mul,
                  ← mul_max_of_nonneg _ _ (inv_pos.mpr hHk_pos).le, ← div_eq_inv_mul]
                have ha1 : |(h.1 : ℝ)| = (h.1.natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                have ha2 : |(h.2 : ℝ)| = (h.2.natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                rw [ha1, ha2, Nat.cast_max]
              rw [hsc, div_le_iff₀ hHk_pos]
              have : (m : ℝ) ≤ (2 ^ (k + 1) : ℕ) := by exact_mod_cast hhi_nat.le
              simpa [Hk, pow_succ, mul_comm] using this
            have hbump1 : ‖bumpSchwartz ((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk)‖ = 1 :=
              bumpSchwartz_norm_eq_one hnorm_scaled_le2
            have hnorm_Phi_arg :
                (P / (r : ℝ)) * Hk ≤ ‖(P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))‖ := by
              have heq :
                  ‖(P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))‖ =
                    (P / (r : ℝ)) * (m : ℝ) := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                have hrw1 : P * (h.1 : ℝ) / (r : ℝ) = (P / (r : ℝ)) * (h.1 : ℝ) := by ring
                have hrw2 : P * (h.2 : ℝ) / (r : ℝ) = (P / (r : ℝ)) * (h.2 : ℝ) := by ring
                rw [hrw1, hrw2, abs_mul, abs_mul, abs_of_pos (div_pos hPpos hrpos),
                  ← mul_max_of_nonneg _ _ (div_pos hPpos hrpos).le]
                have ha1 : |(h.1 : ℝ)| = (h.1.natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                have ha2 : |(h.2 : ℝ)| = (h.2.natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                rw [ha1, ha2, Nat.cast_max]
              rw [heq]
              have hloR : Hk ≤ (m : ℝ) := by dsimp [Hk]; exact_mod_cast hlo_nat
              exact mul_le_mul_of_nonneg_left hloR (div_pos hPpos hrpos).le
            have hPhi_le :
                ‖Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))‖ ≤
                  (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) := by
              have hdec := Φ.norm_pow_mul_le_seminorm ℝ 4
                (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))
              have hpow_ge : ((P / (r : ℝ)) * Hk) ^ 4 ≤
                  ‖(P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))‖ ^ 4 :=
                pow_le_pow_left₀ (by positivity) hnorm_Phi_arg 4
              have h1 : ((P / (r : ℝ)) * Hk) ^ 4 *
                  ‖Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))‖ ≤ A4 + 1 := by
                have := mul_le_mul_of_nonneg_right hpow_ge
                  (norm_nonneg (Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ))))
                linarith
              have hpos4 : (0 : ℝ) < ((P / (r : ℝ)) * Hk) ^ 4 := by positivity
              have h2 := (le_div_iff₀' hpos4).mpr h1
              have heq_rhs : (A4 + 1) / ((P / (r : ℝ)) * Hk) ^ 4 =
                  (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) := by
                field_simp [hPpos.ne', hrpos.ne', hHk_pos.ne']
              rwa [heq_rhs] at h2
            rw [norm_mul, norm_mul, hbump1, one_mul]
            exact mul_le_mul_of_nonneg_right hPhi_le (norm_nonneg _)
        have hsumm_b := summable_h_Kd bumpSchwartz r N Hk hHk_pos
        have htsum_b := hbound2 N r Hk hN hr1 hrcop hHk1
        have hHk_comb : (1 / Hk ^ 4) * (Hk ^ 2 + Hk) ≤ 2 * ((1 / 4 : ℝ) ^ k) := by
          have hle2 : Hk ^ 2 + Hk ≤ 2 * Hk ^ 2 := by nlinarith [hHk1]
          calc
            (1 / Hk ^ 4) * (Hk ^ 2 + Hk) ≤ (1 / Hk ^ 4) * (2 * Hk ^ 2) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
            _ = 2 * ((1 / 4 : ℝ) ^ k) := by
              dsimp [Hk]
              rw [one_div_pow, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
              field_simp [hHk_pos.ne']
        calc
          ∑ h ∈ s.filter (fun h => shell h = k), fKd h
            ≤ ∑ h ∈ s.filter (fun h => shell h = k),
                (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) *
                  (if h = (0, 0) then (0 : ℝ)
                    else ‖bumpSchwartz ((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk) * Kd r N h‖) :=
              Finset.sum_le_sum hterm_le
          _ = (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) *
                ∑ h ∈ s.filter (fun h => shell h = k),
                  (if h = (0, 0) then (0 : ℝ)
                    else ‖bumpSchwartz ((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk) * Kd r N h‖) := by
              rw [← Finset.mul_sum]
          _ ≤ (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) *
                ∑' h : ℤ × ℤ,
                  (if h = (0, 0) then (0 : ℝ)
                    else ‖bumpSchwartz ((h.1 : ℝ) / Hk, (h.2 : ℝ) / Hk) * Kd r N h‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hsumm_b.sum_le_tsum _ (fun h _ => by split_ifs <;> positivity)
          _ ≤ (A4 + 1) * ((r : ℝ) / P) ^ 4 * (1 / Hk ^ 4) *
                (C2 * (r : ℝ) ^ (ε / 2) * (Hk ^ 2 + Hk)) :=
              mul_le_mul_of_nonneg_left htsum_b (by positivity)
          _ = (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 *
                ((1 / Hk ^ 4) * (Hk ^ 2 + Hk)) := by ring
          _ ≤ (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 *
                (2 * ((1 / 4 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left hHk_comb (by positivity)
          _ = 2 * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 * ((1 / 4 : ℝ) ^ k) := by
              ring
      have hgeom : ∑ k ∈ Finset.range (K + 1), ((1 / 4 : ℝ) ^ k) ≤ 4 / 3 := by
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hrew : ((1 / 4 : ℝ) ^ (K + 1) - 1) / (1 / 4 - 1) =
            (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K + 1)) := by ring
        rw [hrew]
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (K + 1) := by positivity
        linarith
      calc
        ∑ k ∈ Finset.range (K + 1), ∑ h ∈ s.filter (fun h => shell h = k), fKd h
          ≤ ∑ k ∈ Finset.range (K + 1),
              2 * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 * ((1 / 4 : ℝ) ^ k) :=
            Finset.sum_le_sum hshell_le
        _ = 2 * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 *
              ∑ k ∈ Finset.range (K + 1), ((1 / 4 : ℝ) ^ k) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 * (4 / 3) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (8 / 3 : ℝ) * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4 := by ring
    have hrP_sq : (P ^ 2 / (r : ℝ) ^ 2) * ((r : ℝ) / P) ^ 4 ≤ 1 + P / (R : ℝ) := by
      have heq : (P ^ 2 / (r : ℝ) ^ 2) * ((r : ℝ) / P) ^ 4 = ((r : ℝ) / P) ^ 2 := by
        field_simp [hrpos.ne', hPpos.ne']
      have hlt1 : (r : ℝ) / P ≤ 1 := (div_le_one hPpos).mpr hPr.le
      have hsq1 : ((r : ℝ) / P) ^ 2 ≤ 1 := by
        have := mul_le_mul hlt1 hlt1 (div_nonneg hrpos.le hPpos.le) zero_le_one
        linarith [show ((r : ℝ) / P) ^ 2 = ((r : ℝ) / P) * ((r : ℝ) / P) by ring]
      have hPR_nn : 0 ≤ P / (R : ℝ) := by positivity
      linarith
    have hCh_ge : (8 / 3 : ℝ) * (A4 + 1) * C2 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2 ≤ Ch :=
      le_max_right _ _
    calc
      (P ^ 2 / ((r : ℝ) ^ 2)) *
          ‖∑' h : ℤ × ℤ,
            if h = (0, 0) then (0 : ℂ)
            else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h‖
        ≤ (P ^ 2 / ((r : ℝ) ^ 2)) *
            (Real.sqrt (r : ℝ) *
              ((8 / 3 : ℝ) * (A4 + 1) * C2 * (r : ℝ) ^ (ε / 2) * ((r : ℝ) / P) ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hnorm_tsum.trans (mul_le_mul_of_nonneg_left hdyadic_tsum (Real.sqrt_nonneg _))
      _ = ((8 / 3 : ℝ) * (A4 + 1) * C2) * (r : ℝ) ^ (ε / 2) * Real.sqrt (r : ℝ) *
            ((P ^ 2 / (r : ℝ) ^ 2) * ((r : ℝ) / P) ^ 4) := by ring
      _ ≤ ((8 / 3 : ℝ) * (A4 + 1) * C2) * ((2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) *
            (Real.sqrt 2 * Real.sqrt (R : ℝ)) * (1 + P / (R : ℝ)) := by
          have h1 :
              ((8 / 3 : ℝ) * (A4 + 1) * C2) * (r : ℝ) ^ (ε / 2) * Real.sqrt (r : ℝ) ≤
                ((8 / 3 : ℝ) * (A4 + 1) * C2) * ((2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) *
                  (Real.sqrt 2 * Real.sqrt (R : ℝ)) := by
            have hA :
                ((8 / 3 : ℝ) * (A4 + 1) * C2) * (r : ℝ) ^ (ε / 2) ≤
                  ((8 / 3 : ℝ) * (A4 + 1) * C2) * ((2 : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left hr_rpow (by positivity)
            exact mul_le_mul hA hsqrt_r (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul h1 hrP_sq (by positivity) (by positivity)
      _ = ((8 / 3 : ℝ) * (A4 + 1) * C2 * (2 : ℝ) ^ (ε / 2) * Real.sqrt 2) *
            (R : ℝ) ^ (ε / 2) * Real.sqrt (R : ℝ) * (1 + P / (R : ℝ)) := by ring
      _ ≤ Ch * (R : ℝ) ^ (ε / 2) * Real.sqrt (R : ℝ) * (1 + P / (R : ℝ)) := by gcongr

/-! ### Section 6: Final assembly of Conjunct 4 -/

theorem conjunct4_of_conjunct3
    (hConj3 :
      ∀ (W : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N d : ℕ) (H : ℝ),
            1 ≤ N → 1 ≤ d → Nat.Coprime d (Lbad N) → 1 ≤ H →
            (∑' h : ℤ × ℤ, if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖) ≤
              C * (d : ℝ) ^ ε * (H ^ 2 + H)) :
    ∀ (Φ : SchwartzMap (ℝ × ℝ) ℂ) (Wm : ℝ → ℝ),
      ContDiff ℝ ⊤ Wm →
      (∀ x : ℝ, Wm x ≠ 0 → (1 : ℝ) / 2 < x ∧ x < 4) →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N R M : ℕ) (P : ℝ),
            1 ≤ N → 1 ≤ R → 1 ≤ M → 1 ≤ P →
            let D : ℝ := ((R * M : ℕ) : ℝ)
            ‖∑ r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N)),
              (((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ) *
                (∑' h : ℤ × ℤ,
                  if h = (0, 0) then (0 : ℂ)
                  else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h) *
                (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m (Lbad N)),
                  (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m)‖ ≤
              C * ((N : ℝ) * D) ^ ε * (((R : ℝ) ^ 2) / Real.sqrt D + P * (R : ℝ) / Real.sqrt D) := by
  intro Φ Wm hWm hsupp ε hε
  obtain ⟨Ch, hCh, hbound_h⟩ := h_sum_bound_of_conjunct3 hConj3 Φ ε hε
  obtain ⟨Cm, hCm, hbound_m⟩ := m_sum_bound Wm hWm hsupp ε hε
  refine ⟨2 * Ch * Cm, by positivity, fun N R M P hN hR hM hP => ?_⟩
  dsimp only
  let D : ℝ := ((R * M : ℕ) : ℝ)
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrtD : Real.sqrt D = Real.sqrt (R : ℝ) * Real.sqrt (M : ℝ) := by
    have hD : D = (R : ℝ) * (M : ℝ) := by dsimp [D]; push_cast; ring
    rw [hD, Real.sqrt_mul hRpos.le]
  have hR_rpow_le : (R : ℝ) ^ (ε / 2) ≤ ((N : ℝ) * D) ^ (ε / 2) := by
    have h1 : (R : ℝ) ≤ (N : ℝ) * D := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hD : D = (R : ℝ) * (M : ℝ) := by dsimp [D]; push_cast; ring
      have hRD : (R : ℝ) ≤ D := by rw [hD]; nlinarith
      nlinarith
    exact Real.rpow_le_rpow hRpos.le h1 (by linarith)
  have hcard_r :
      (((Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N))).card : ℝ) ≤
        2 * (R : ℝ) := by
    have h1 : ((Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N))).card ≤
        (Finset.Icc R (2 * R)).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc R (2 * R)).card = R + 1 := by
      rw [Nat.card_Icc]; omega
    have h3 : R + 1 ≤ 2 * R := by omega
    exact_mod_cast (h1.trans (h2 ▸ h3))
  have hterm :
      ∀ r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N)),
        ‖(((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ) *
          (∑' h : ℤ × ℤ,
            if h = (0, 0) then (0 : ℂ)
            else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h) *
          (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m (Lbad N)),
            (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m)‖ ≤
          Ch * Cm * ((N : ℝ) * D) ^ ε *
            (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ))) := by
    intro r hr
    have hnorm_pre :
        ‖(((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ)‖ ≤ P ^ 2 / (r : ℝ) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc (P ^ 2 / (r : ℝ) ^ 2) * |(chi4 r : ℝ)| ≤ (P ^ 2 / (r : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (abs_chi4_le_one r) (by positivity)
        _ = P ^ 2 / (r : ℝ) ^ 2 := mul_one _
    have hh := hbound_h N R r P hN hR hP hr
    have hm := hbound_m N R M r hN hR hM
    have hrpow_mul :
        ((N : ℝ) * D) ^ (ε / 2) * ((N : ℝ) * D) ^ (ε / 2) = ((N : ℝ) * D) ^ ε := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ) * D), add_halves]
    rw [norm_mul, norm_mul]
    calc
      ‖(((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ)‖ *
          ‖∑' h : ℤ × ℤ,
            if h = (0, 0) then (0 : ℂ)
            else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h‖ *
          ‖∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m (Lbad N)),
            (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m‖
        ≤ (Ch * (R : ℝ) ^ (ε / 2) * Real.sqrt (R : ℝ) * (1 + P / (R : ℝ))) *
            (Cm * ((N : ℝ) * D) ^ (ε / 2) / Real.sqrt (M : ℝ)) := by
          refine mul_le_mul ?_ hm (norm_nonneg _) (by positivity)
          exact (mul_le_mul_of_nonneg_right hnorm_pre (norm_nonneg _)).trans hh
      _ ≤ (Ch * ((N : ℝ) * D) ^ (ε / 2) * Real.sqrt (R : ℝ) * (1 + P / (R : ℝ))) *
            (Cm * ((N : ℝ) * D) ^ (ε / 2) / Real.sqrt (M : ℝ)) := by
          gcongr
      _ = Ch * Cm * (((N : ℝ) * D) ^ (ε / 2) * ((N : ℝ) * D) ^ (ε / 2)) *
            (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ))) := by ring
      _ = Ch * Cm * ((N : ℝ) * D) ^ ε *
            (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ))) := by rw [hrpow_mul]
  have halg :
      (2 * (R : ℝ)) * (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ))) =
        2 * (((R : ℝ) ^ 2) / Real.sqrt D + P * (R : ℝ) / Real.sqrt D) := by
    rw [hsqrtD]
    have hsR0 : Real.sqrt (R : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
    have hsM0 : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt hRpos.le
    field_simp [hsR0, hsM0, hRpos.ne']
    nlinarith [hsqR]
  calc
    ‖∑ r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N)),
        (((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ) *
          (∑' h : ℤ × ℤ,
            if h = (0, 0) then (0 : ℂ)
            else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h) *
          (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m (Lbad N)),
            (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m)‖
      ≤ ∑ r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N)),
          ‖(((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ) *
            (∑' h : ℤ × ℤ,
              if h = (0, 0) then (0 : ℂ)
              else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h) *
            (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m (Lbad N)),
              (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N)),
          Ch * Cm * ((N : ℝ) * D) ^ ε *
            (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r (Lbad N))).card : ℝ) *
          (Ch * Cm * ((N : ℝ) * D) ^ ε *
            (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (R : ℝ)) *
          (Ch * Cm * ((N : ℝ) * D) ^ ε *
            (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = Ch * Cm * ((N : ℝ) * D) ^ ε *
          ((2 * (R : ℝ)) * (Real.sqrt (R : ℝ) / Real.sqrt (M : ℝ) * (1 + P / (R : ℝ)))) := by ring
    _ = (2 * Ch * Cm) * ((N : ℝ) * D) ^ ε *
          (((R : ℝ) ^ 2) / Real.sqrt D + P * (R : ℝ) / Real.sqrt D) := by
        rw [halg]; ring

end SunHessianInflection

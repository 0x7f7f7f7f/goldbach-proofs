import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.InnerWindowReduction
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.RationalBudgetCert
import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open Finset Filter MeasureTheory
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open scoped Classical Topology

def modelRatio : ℝ := 5 / 4

private lemma ratio_gt : 1 < modelRatio := by
  norm_num [modelRatio]

private lemma ratio_pos : 0 < modelRatio :=
  zero_lt_one.trans ratio_gt

private lemma block_exists (x : ℕ) :
    ∃ j : ℕ, (x : ℝ) ^ (1 / 5 : ℝ) ≤ modelRatio ^ j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((x : ℝ) ^ (1 / 5 : ℝ)) ratio_gt
  exact ⟨j, hj.le⟩

def modelBlockCount (x : ℕ) := Nat.find (block_exists x)

def modelBlockScale (x j : ℕ) : ℝ :=
  (x : ℝ) * modelRatio ^ j

def modelWindow (x j k : ℕ) : ℝ :=
  smoothModulusWeight modelRatio ((k : ℝ) / modelBlockScale x j)

theorem modelBlockCount_spec (x : ℕ) :
    (x : ℝ) ^ (1 / 5 : ℝ) ≤ modelRatio ^ modelBlockCount x ∧
    ∀ j < modelBlockCount x, modelRatio ^ j < (x : ℝ) ^ (1 / 5 : ℝ) :=
  ⟨Nat.find_spec (block_exists x), fun _ hj =>
    lt_of_not_ge (Nat.find_min (block_exists x) hj)⟩

private lemma window_nn (x j k : ℕ) : 0 ≤ modelWindow x j k :=
  ((smoothModulusWeight_properties ratio_gt).2.1 _).1

private lemma window_total (x k : ℕ) :
    (∑ j ∈ range (modelBlockCount x), modelWindow x j k) ≤ 1 := by
  unfold modelWindow modelBlockScale
  simp_rw [← div_div]
  rw [sum_smoothModulusWeight_eq ratio_pos]
  unfold modulusStep
  exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
    (Real.smoothTransition.le_one _)

theorem modelWindow_cover {x k : ℕ} (hx : 0 < x)
    (hl : modelRatio * x ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ (x : ℝ) ^ (6 / 5 : ℝ)) :
    (∑ j ∈ range (modelBlockCount x), modelWindow x j k) = 1 := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  unfold modelWindow modelBlockScale
  simp_rw [← div_div]
  apply sum_smoothModulusWeight_eq_one ratio_gt ((le_div_iff₀ h).mpr hl)
  rw [div_le_iff₀ h]
  rw [show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num, Real.rpow_add h,
    Real.rpow_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (modelBlockCount_spec x).1 h.le)

theorem modelWindow_support {x j k : ℕ} (hx : 0 < x)
    (hj : j < modelBlockCount x) (hw : modelWindow x j k ≠ 0) :
    modelBlockScale x j < (k : ℝ) ∧
    (k : ℝ) < modelRatio ^ 2 * modelBlockScale x j ∧
    modelBlockScale x j < (x : ℝ) ^ (6 / 5 : ℝ) := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  have hp : 0 < modelBlockScale x j :=
    mul_pos h (pow_pos ratio_pos _)
  have ht : (k : ℝ) / modelBlockScale x j ∈ Set.Ioo 1 (modelRatio ^ 2) :=
    Classical.byContradiction fun hn =>
      hw ((smoothModulusWeight_properties ratio_gt).2.2 _ hn)
  refine ⟨(one_lt_div hp).mp ht.1, (div_lt_iff₀ hp).mp ht.2, ?_⟩
  rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.rpow_add h,
    Real.rpow_one]
  exact mul_lt_mul_of_pos_left ((modelBlockCount_spec x).2 j hj) h

theorem quadHitCount_le_two {x p : ℕ} (hp : p.Prime) (hxp : x < p) :
    quadHitCount x p ≤ 2 := by
  rw [quadHitCount]
  refine le_trans (b := (quadRoots 1 p).card) ?_ ?_
  · apply Finset.card_le_card_of_injOn (fun n => n % p)
    · intro n hn
      have hd := (mem_filter.mp hn).2
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      simpa only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_mod] using hd
    · intro m hm n hn he
      have hm' := mem_Ioc.mp (mem_filter.mp hm).1
      have hn' := mem_Ioc.mp (mem_filter.mp hn).1
      have hmod : Nat.ModEq p m n := he
      exact le_antisymm (hmod.le_of_lt_add (by omega))
        (hmod.symm.le_of_lt_add (by omega))
  · simpa only [rho_eq_card, quadRoots] using rho_prime_le_two hp

def firstModelPrimes (x : ℕ) : Finset ℕ :=
  (Ioc x ⌊modelRatio * (x : ℝ)⌋₊).filter Nat.Prime

theorem model_first_edge (x : ℕ) :
    (∑ p ∈ firstModelPrimes x, (quadHitCount x p : ℝ) * Real.log p) ≤
      (2 * Real.log 4 * modelRatio) * x := by
  have h := mul_nonneg ratio_pos.le (Nat.cast_nonneg (α := ℝ) x)
  calc
    _ ≤ 2 * ∑ p ∈ firstModelPrimes x, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast quadHitCount_le_two hpr (mem_Ioc.mp hi).1)
        hpr.log_pos.le
    _ ≤ 2 * Chebyshev.theta (modelRatio * x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold Chebyshev.theta
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hi, hpr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, (mem_Ioc.mp hi).2⟩, hpr⟩
      · exact fun p _ _ => Real.log_natCast_nonneg p
    _ ≤ _ := by
      have ht := Chebyshev.theta_le_log4_mul_x h
      linarith only [ht]

theorem finite_inverse_square_tail {y : ℝ} (hy : 0 < y) (S : Finset ℕ)
    (hs : ∀ p ∈ S, y < (p : ℝ)) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 / y := by
  have hsub : S ⊆ Ioo ⌊y⌋₊ (S.sup id + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨(Nat.floor_lt hy.le).mpr (hs p hp),
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by positivity)).trans ?_
  simp_rw [one_div]
  exact (sum_Ioo_inv_sq_le (α := ℝ) _ _).trans
    (div_le_div_of_nonneg_left (by norm_num) hy (Nat.lt_floor_add_one y).le)

theorem prime_inverse_square_tail {y : ℝ} (hy : 0 < y) :
    (∑' p : ℕ, if y < (p : ℝ) ∧ p.Prime then
      (1 : ℝ) / (p : ℝ) ^ 2 else 0) ≤ 2 / y := by
  refine Real.tsum_le_of_sum_le ?_ ?_
  · intro p
    change 0 ≤ if y < (p : ℝ) ∧ p.Prime then
      (1 : ℝ) / (p : ℝ) ^ 2 else 0
    split <;> positivity
  · intro S
    rw [← sum_filter]
    exact finite_inverse_square_tail hy _ fun _ hp => (mem_filter.mp hp).2.1

def splitModelPrimes (X a b : ℝ) : Finset ℕ :=
  (fourthPrimeExponents X a b).filter (fun p => p % 4 = 1)

private lemma split_rewrite {X a b : ℝ} (h : 2 ≤ X ^ a) (f : ℕ → ℝ) :
    (∑ p ∈ splitModelPrimes X a b, 2 / (p : ℝ) * f p) =
      ∑ p ∈ fourthPrimeExponents X a b, fourthPrimeWeight p * f p := by
  rw [splitModelPrimes, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi, hpr⟩ := mem_filter.mp hp
  have h2 : 2 < p :=
    lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast h)) (mem_Ioc.mp hi).1
  rw [fourthPrimeWeight, rho_prime_formula hpr, if_neg h2.ne']
  by_cases hh : p % 4 = 1 <;> simp [hh]

theorem split_prime_mertens {a b ε : ℝ} (ha : 0 < a) (hab : a < b)
    (_hb : b ≤ 2) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ splitModelPrimes x a b, 2 / (p : ℝ)) ≤
        Real.log (b / a) + ε := by
  have ht := (tendsto_root_prime_reciprocal_on_powers ha hab.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h₂.eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds
      (lt_add_of_pos_right (Real.log (b / a)) he))] with x hx hu
  have hr := split_rewrite (X := x) (a := a) (b := b) hx (fun _ => 1)
  simp only [mul_one] at hr
  rw [hr]
  exact le_of_lt hu

private def splitTerm (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 4 = 1 then 2 * Real.log (p : ℝ) else 0

private def splitMean (n : ℕ) : ℝ :=
  (∑ p ∈ Ioc 0 n, splitTerm p) / n

private lemma split_mean_limit : Tendsto splitMean atTop (𝓝 1) := by
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (q := 4) (a := 1) (by norm_num)
  rw [show Nat.totient 4 = 2 by decide] at h
  have ht := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ)
  have he : splitMean = fun n : ℕ => 2 *
      ((∑ p ∈ (Ioc 0 n).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ)) / n) := by
    funext n
    simp only [splitMean,splitTerm,← mul_div_assoc,sum_filter,mul_sum,
      mul_ite,mul_zero]
  rw [he]
  simpa only [Function.comp_def, Nat.floor_natCast, Nat.ModEq,
    show (1 : ℕ) % 4 = 1 by decide, Nat.cast_ofNat,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using ht

private lemma split_abel {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ i ≥ m, splitMean i ≤ 1 + δ) :
    (∑ p ∈ Ioc m n, splitTerm p / (p : ℝ)) ≤
      (1 + δ) * (1 + Real.log n - Real.log m) := by
  have hs : (∑ p ∈ Ioc m n, splitTerm p / (p : ℝ)) =
      splitMean n - splitMean m +
        ∑ i ∈ Ico m n, splitMean i * (1 / ((i : ℝ) + 1)) := by
    have hh (f : ℕ → ℝ) :
        (∑ i ∈ Ico m n, f (i + 1)) = ∑ p ∈ Ioc m n, f p := by
      rw [sum_Ico_add', Ico_add_one_add_one_eq_Ioc]
    rw [← hh, ← sum_Ico_sub splitMean hmn, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' : (0 : ℝ) < i := by
      exact_mod_cast lt_of_lt_of_le (show 0 < m by omega) (mem_Ico.mp hi).1
    unfold splitMean
    rw [sum_Ioc_succ_top (Nat.zero_le i)]
    push_cast
    field_simp <;> ring
  have hu : (∑ i ∈ Ico m n, splitMean i * (1 / ((i : ℝ) + 1))) ≤
      (1 + δ) * (Real.log n - Real.log m) := by
    rw [← sum_Ico_sub (fun i => Real.log (i : ℝ)) hmn, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have him := (mem_Ico.mp hi).1
    have hi' : (0 : ℝ) < i := by
      exact_mod_cast lt_of_lt_of_le (show 0 < m by omega) him
    refine mul_le_mul (h i him) ?_ (by positivity) (by positivity)
    push_cast
    have hl := Real.one_sub_inv_le_log_of_pos
      (show 0 < ((i : ℝ) + 1) / i by positivity)
    rw [Real.log_div (by positivity) hi'.ne'] at hl
    have heq : 1 - (((i : ℝ) + 1) / i)⁻¹ =
        1 / ((i : ℝ) + 1) := by
      field_simp <;> ring
    rwa [heq] at hl
  have hn : 0 ≤ splitMean m := by
    unfold splitMean
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine sum_nonneg fun p _ => ?_
    unfold splitTerm
    split
    · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
    · exact le_rfl
  rw [hs]
  linarith only [hu, h n hmn, hn]

private lemma weighted_uniform {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ 2 →
      (∑ p ∈ fourthPrimeExponents x a b,
        fourthPrimeExponent x p * fourthPrimeWeight p) ≤ b - a + ε := by
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (split_mean_limit.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hd)))
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ((tendsto_rpow_atTop hu).comp ht).eventually_ge_atTop ((N : ℝ) + 2),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (4 * (1 + δ) / ε)]
      with x hx hxN hxL
  change (1 : ℝ) < x at hx
  change (N : ℝ) + 2 ≤ (x : ℝ) ^ u at hxN
  change 4 * (1 + δ) / ε ≤ Real.log (x : ℝ) at hxL
  intro a b ha hab hb
  let m := ⌊(x : ℝ) ^ a⌋₊
  let n := ⌊(x : ℝ) ^ b⌋₊
  have hxp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have haN := hxN.trans (Real.rpow_le_rpow_of_exponent_le hx.le ha)
  have hmN : N + 2 ≤ m := Nat.le_floor (by push_cast; exact haN)
  have hmn : m ≤ n := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le hab)
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmL : a * Real.log x ≤ Real.log m + 1 := by
    rw [← Real.log_rpow hxp]
    have h1 := (Nat.lt_floor_add_one ((x : ℝ) ^ a)).le
    have h2 : (x : ℝ) ^ a ≤ 2 * m := by
      change _ ≤ (m : ℝ) + 1 at h1
      linarith
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hxp _) h2
    rw [Real.log_mul (by norm_num) hm.ne'] at hh
    linarith [log_two_lt_seven_tenths]
  have hnL : Real.log n ≤ b * Real.log x := by
    rw [← Real.log_rpow hxp]
    exact Real.log_le_log hn (Nat.floor_le (by positivity))
  have hAb := split_abel (m := m) (n := n) (by omega) hmn hd
    (fun i hi => le_of_lt (hN i (by omega)))
  have hsum : (∑ p ∈ fourthPrimeExponents x a b,
      fourthPrimeExponent x p * fourthPrimeWeight p) =
      (∑ p ∈ Ioc m n, splitTerm p / (p : ℝ)) / Real.log x := by
    rw [fourthPrimeExponents, sum_filter, sum_div]
    refine sum_congr rfl fun p hp => ?_
    have h2 : 2 < p := by
      have hpm : m < p := (mem_Ioc.mp hp).1
      omega
    by_cases hp' : p.Prime
    · rw [if_pos hp', fourthPrimeWeight, rho_prime_formula hp', if_neg h2.ne']
      by_cases h4 : p % 4 = 1 <;>
        simp [fourthPrimeExponent, splitTerm, hp', h4] <;> ring
    · simp [splitTerm, hp']
  rw [hsum, div_le_iff₀ hl]
  refine hAb.trans ?_
  have hh := mul_le_mul_of_nonneg_left
    (show 1 + Real.log n - Real.log m ≤ 2 + 2 * Real.log x by
      linarith only [hmL,hnL,mul_nonneg (hu.trans_le ha).le hl.le,
        mul_le_mul_of_nonneg_right hb hl.le]) hd.le
  have hcost := (div_le_iff₀ he).mp hxL
  dsimp only [δ] at hh hcost ⊢
  linarith only [hh, hcost, hmL, hnL]

theorem split_prime_log_weight {a b ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 2) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (∑ p ∈ splitModelPrimes x a b,
      2 / (p : ℝ) * Real.log p) ≤ (b - a + ε) * Real.log x := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [weighted_uniform ha he, ht.eventually (eventually_gt_atTop 1),
    ((tendsto_rpow_atTop ha).comp ht).eventually_ge_atTop 2] with x hw hx hx2
  have hl := Real.log_pos (show (1 : ℝ) < x from hx)
  rw [split_rewrite (X := x) (a := a) (b := b) hx2 (fun p => Real.log (p : ℝ))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (hw a b le_rfl hab.le hb) hl.le)
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  unfold fourthPrimeExponent
  field_simp <;> ring

private abbrev w := fourthPrimeWeight

private abbrev β (x : ℕ) := fourthPrimeExponent (x : ℝ)

private abbrev TSet := Finset ℕ

private abbrev total (b : ℕ → ℝ) (T : TSet) : ℝ := ∑ p ∈ T, b p

private abbrev mass (f : ℕ → ℝ) (T : TSet) : ℝ := ∏ p ∈ T, f p

private lemma w0 (p : ℕ) : 0 ≤ w p := by
  unfold w fourthPrimeWeight
  positivity

private lemma mass0 {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (T : TSet) :
    0 ≤ mass f T :=
  Finset.prod_nonneg fun p _ => hf p

private lemma mark_bound (A B : Finset TSet) (D : TSet → TSet)
    (f g : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hm : ∀ T ∈ A, ∀ p ∈ T, T.erase p ∈ B ∧ p ∈ D (T.erase p)) :
    (∑ T ∈ A, total g T * mass f T) ≤
      ∑ U ∈ B, (∑ p ∈ D U, g p * f p) * mass f U := by
  unfold total
  simp_rw [sum_mul]
  rw [sum_sigma' (σ := fun _ => ℕ) A (fun T => T),
    sum_sigma' (σ := fun _ => ℕ) B D]
  apply Finset.sum_le_sum_of_injOn
    (fun z : Σ _ : TSet, ℕ => ⟨z.1.erase z.2, z.2⟩)
  · rintro ⟨T,p⟩ hT ⟨U,q⟩ hU he
    have he' : (⟨T.erase p, p⟩ : Σ _ : TSet, ℕ) = ⟨U.erase q, q⟩ := he
    have hpq : p = q := congrArg (fun z : Σ _ : TSet, ℕ => z.2) he'
    subst q
    have heq : T.erase p = U.erase p := congrArg Sigma.fst he'
    have ht : p ∈ T := (mem_sigma.mp hT).2
    have hu : p ∈ U := (mem_sigma.mp hU).2
    have : T = U := by
      simpa only [insert_erase ht, insert_erase hu] using congrArg (insert p) heq
    subst U
    rfl
  · intro z hz
    obtain ⟨⟨T,p⟩, ht, rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr (hm T (mem_sigma.mp ht).1 p (mem_sigma.mp ht).2)
  · rintro ⟨T,p⟩ ht
    change g p * mass f T ≤ g p * f p * mass f (T.erase p)
    rw [mul_assoc, show f p * mass f (T.erase p) = mass f T from
      mul_prod_erase T f (mem_sigma.mp ht).2]
  · exact fun z _ _ => mul_nonneg (mul_nonneg (hg z.2) (hf z.2)) (mass0 hf z.1)

private lemma card_mark (A B : Finset TSet) (D : TSet → TSet)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (n : ℕ)
    (hc : ∀ T ∈ A, T.card = n)
    (hm : ∀ T ∈ A, ∀ p ∈ T, T.erase p ∈ B ∧ p ∈ D (T.erase p)) :
    (n : ℝ) * (∑ T ∈ A, mass f T) ≤
      ∑ U ∈ B, (∑ p ∈ D U, f p) * mass f U := by
  have h := mark_bound A B D f (fun _ => 1) hf (by intro; norm_num) hm
  simp only [total, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  rw [mul_sum]
  refine le_trans ?_ h
  exact sum_le_sum fun T ht => le_of_eq (by rw [hc T ht])

theorem unordered_product_bound (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) (n : ℕ) :
    (∑ T ∈ S.powersetCard n, ∏ p ∈ T, f p) ≤
      (∑ p ∈ S, f p) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := card_mark (S.powersetCard (n + 1)) (S.powersetCard n)
      (fun _ => S) f hf (n + 1) (fun _ ht => (mem_powersetCard.mp ht).2)
      (by
        intro T ht p hp
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
        exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
          by rw [card_erase_of_mem hp, hc, Nat.add_sub_cancel]⟩, hs hp⟩)
    rw [← mul_sum] at h
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hfn : (0 : ℝ) < n.factorial := by
      exact_mod_cast Nat.factorial_pos n
    apply (mul_le_mul_iff_right₀ hn).mp
    refine h.trans ((mul_le_mul_of_nonneg_left ih
      (sum_nonneg fun p _ => hf p)).trans ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    exact le_of_eq (by field_simp <;> ring)

private abbrev d : ℝ := 1 / 100000000

private abbrev err : ℝ := 1 / 1000000000000000

private abbrev H : ℝ := d + err

private lemma dpos : 0 < d := by norm_num [d]

private lemma Hpos : 0 < H := by norm_num [H, d, err]

private def pool (x : ℕ) :=
  fourthPrimeExponents x (9 / 100) (13 / 10)

private lemma exp_mem {x : ℕ} (hx : 1 < (x : ℝ)) {p : ℕ} (hpr : p.Prime)
    (a b : ℝ) :
    p ∈ fourthPrimeExponents x a b ↔ a < β x p ∧ β x p ≤ b := by
  simp only [fourthPrimeExponents, mem_filter, mem_Ioc, hpr, and_true, β,
    fourthPrimeExponent, ← not_le, root_exponent_le_iff hx hpr]

private lemma pool_mem {x : ℕ} (hx : 1 < (x : ℝ)) (p : ℕ) (h : p ∈ pool x) :
    9 / 100 < β x p ∧ β x p ≤ 13 / 10 :=
  (exp_mem hx (mem_filter.mp h).2 _ _).mp h

private def LogCap (S : TSet) (b : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ (U : TSet) (l u : ℝ), U ⊆ S → l ≤ u →
    (∀ p ∈ U, l < b p ∧ b p ≤ u) →
    (∑ p ∈ U, b p * w p) ≤ u - l + e

private lemma cap_eventually {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℕ in atTop, LogCap (pool x) (β x) e := by
  filter_upwards [weighted_uniform (show (0 : ℝ) < 9 / 100 by norm_num) he,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop 1)] with x hw hx
  change (1 : ℝ) < x at hx
  have hl := Real.log_pos hx
  have hp (p : ℕ) : 0 ≤ β x p :=
    div_nonneg (Real.log_natCast_nonneg _) hl.le
  intro U l u hs hlu hU
  rcases U.eq_empty_or_nonempty with hU0 | ⟨q,hq⟩
  · rw [hU0, sum_empty]
    linarith
  let a := max l (9 / 100)
  let b := min u (13 / 10)
  have hB (p : ℕ) (hp' : p ∈ U) : a < β x p ∧ β x p ≤ b :=
    ⟨max_lt (hU p hp').1 (pool_mem hx p (hs hp')).1,
      le_min (hU p hp').2 (pool_mem hx p (hs hp')).2⟩
  have hab := (hB q hq).1.le.trans (hB q hq).2
  have hsub : U ⊆ fourthPrimeExponents x a b :=
    fun p h' => (exp_mem hx (mem_filter.mp (hs h')).2 _ _).mpr (hB p h')
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (hp p) (w0 p))).trans ?_
  refine (hw a b (le_max_right _ _) hab
    ((min_le_right _ _).trans (by norm_num))).trans ?_
  exact add_le_add (sub_le_sub (min_le_left _ _) (le_max_left _ _)) le_rfl

private structure PrimeBounds (S : TSet) (b : ℕ → ℝ) : Prop where
  pos : ∀ p, 0 ≤ b p
  range_mem : ∀ p ∈ S, 9 / 100 < b p ∧ b p ≤ 13 / 10
  harmonic : ∀ (U : TSet) (l u : ℝ), U ⊆ S → 9 / 100 ≤ l → l ≤ u →
    (∀ p ∈ U, l < b p ∧ b p ≤ u) →
    (∑ p ∈ U, w p) ≤ Real.log (u / l) + err
  logs : LogCap S b err

private lemma prime_bounds_eventually :
    ∀ᶠ x : ℕ in atTop, PrimeBounds (pool x) (β x) := by
  obtain ⟨C,hC,hM⟩ := fourth_prime_exponent_mertens
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he : 0 < err := by norm_num [err]
  filter_upwards [cap_eventually he,
    ht.eventually (eventually_gt_atTop 1),
    ((tendsto_rpow_atTop
      (show (0 : ℝ) < 9 / 100 by norm_num)).comp ht).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (100 * C / (9 * err))]
      with x hw hx hx2 hxC
  change (1 : ℝ) < x at hx
  change 2 ≤ (x : ℝ) ^ (9 / 100 : ℝ) at hx2
  change 100 * C / (9 * err) ≤ Real.log (x : ℝ) at hxC
  have hl := Real.log_pos hx
  have hp (p : ℕ) : 0 ≤ β x p :=
    div_nonneg (Real.log_natCast_nonneg _) hl.le
  refine ⟨hp, pool_mem hx, ?_, hw⟩
  intro U l u hs hmin hlu hU
  have h0 : 0 < l := by linarith
  have h2 := hx2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hmin)
  have h := (abs_le.mp (hM hx h0 hlu h2)).2
  have hsub : U ⊆ fourthPrimeExponents x l u :=
    fun p h' => (exp_mem hx (mem_filter.mp (hs h')).2 _ _).mpr (hU p h')
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => w0 p)).trans ?_
  have he' : C / (l * Real.log x) ≤ err := by
    rw [div_le_iff₀ (by positivity)]
    have ht' := (div_le_iff₀ (by positivity : 0 < 9 * err)).mp hxC
    calc C = (100 * C) / 100 := by ring
      _ ≤ (Real.log x * (9 * err)) / 100 := div_le_div_of_nonneg_right ht' (by norm_num)
      _ = (9 / 100 : ℝ) * (err * Real.log x) := by ring
      _ ≤ l * (err * Real.log x) := mul_le_mul_of_nonneg_right hmin (mul_nonneg he.le hl.le)
      _ = err * (l * Real.log x) := by ring
  change (∑ p ∈ fourthPrimeExponents x l u, fourthPrimeWeight p) ≤ _
  linarith only [h,he']

private def band (S : TSet) (b : ℕ → ℝ) (v : ℝ) : Finset TSet :=
  S.powerset.filter fun T => v - d < total b T ∧ total b T ≤ v

private lemma in_band {S T : TSet} {b : ℕ → ℝ} {v : ℝ} :
    T ∈ band S b v ↔ T ⊆ S ∧ v - d < total b T ∧ total b T ≤ v := by
  simp only [band,mem_filter,mem_powerset]

private lemma log_mark_general {S : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    {η δ : ℝ} (hd : 0 ≤ δ) (cap : LogCap S b η)
    (A B : Finset TSet) (v : ℝ)
    (ha : ∀ T ∈ A, T ⊆ S ∧ v - δ < total b T ∧ total b T ≤ v)
    (hb : ∀ T ∈ A, ∀ p ∈ T, T.erase p ∈ B) :
    (∑ T ∈ A, total b T * mass w T) ≤
      (δ + η) * ∑ U ∈ B, mass w U := by
  let D (U : TSet) := S.filter (fun p =>
    v - total b U - δ < b p ∧ b p ≤ v - total b U)
  have hm (T : TSet) (ht : T ∈ A) (p : ℕ) (hp : p ∈ T) :
      T.erase p ∈ B ∧ p ∈ D (T.erase p) := by
    obtain ⟨hs,hl,hu⟩ := ha T ht
    have he : b p + total b (T.erase p) = total b T :=
      Finset.add_sum_erase T b hp
    refine ⟨hb T ht p hp, mem_filter.mpr ⟨hs hp, ?_⟩⟩
    constructor <;> linarith only [he,hl,hu]
  refine (mark_bound A B D w b w0 h.pos hm).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_right ?_ (mass0 w0 U)
  have hu := cap (D U) (v - total b U - δ) (v - total b U)
    (filter_subset _ _) (sub_le_self _ hd) (fun _ hp => (mem_filter.mp hp).2)
  exact hu.trans (le_of_eq (by ring))

private lemma log_mark {S : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (A B : Finset TSet) (v : ℝ)
    (ha : ∀ T ∈ A, T ∈ band S b v)
    (hb : ∀ T ∈ A, ∀ p ∈ T, T.erase p ∈ B) :
    (∑ T ∈ A, total b T * mass w T) ≤ H * ∑ U ∈ B, mass w U :=
  log_mark_general h dpos.le h.logs A B v
    (fun T ht => in_band.mp (ha T ht)) hb

private lemma total_lower {S T : TSet} {b : ℕ → ℝ} {c : ℝ}
    (ht : T ⊆ S) (h : ∀ p ∈ S, c ≤ b p) :
    (T.card : ℝ) * c ≤ total b T := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := T) (f := fun _ => c) (g := b)
      fun p hp => h p (ht hp))

private lemma total0 {b : ℕ → ℝ} (h : ∀ p, 0 ≤ b p) (T : TSet) :
    0 ≤ total b T :=
  sum_nonneg fun p _ => h p

private lemma prefix_triangle (Q : TSet) (b f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) (D : ℝ) :
    (∑ p ∈ Q, (D - ∑ q ∈ Q.filter (fun q => b q ≤ b p), f q) * f p) ≤
      D ^ 2 / 2 := by
  let P (p q : ℕ) := (if b q ≤ b p then f q else 0) * f p
  have hp : (∑ p ∈ Q, f p) ^ 2 ≤
      (∑ p ∈ Q, ∑ q ∈ Q, P p q) + ∑ p ∈ Q, ∑ q ∈ Q, P q p := by
    rw [sq,← sum_add_distrib,sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have hn := mul_nonneg (hf p) (hf q)
    unfold P
    split_ifs <;> linarith
  rw [Finset.sum_comm (s := Q) (t := Q) (f := fun p q => P q p)] at hp
  have he : (∑ p ∈ Q, (D - ∑ q ∈ Q.filter (fun q => b q ≤ b p), f q) * f p) =
      D * (∑ p ∈ Q, f p) - ∑ p ∈ Q, ∑ q ∈ Q, P p q := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [sub_mul,sum_filter,sum_mul]
  rw [he]
  nlinarith only [hp,sq_nonneg (D - ∑ p ∈ Q, f p)]

private lemma singleton_sum (Q : TSet) (F : TSet → ℝ) :
    (∑ T ∈ Q.powersetCard 1, F T) = ∑ p ∈ Q, F {p} := by
  rw [powersetCard_one,sum_map] <;> rfl

private lemma pair_triangle {S : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (L : TSet) (hs : L ⊆ S) {c u : ℝ} (hc : ∀ p ∈ L, c < b p)
    (hu : 2 * c ≤ u) :
    (∑ U ∈ (L.powersetCard 2).filter (fun U => total b U ≤ u),
      mass (fun p => b p * w p) U) ≤ (u - 2 * c + 2 * err) ^ 2 / 4 := by
  let f := fun p => b p * w p
  have hf (p : ℕ) : 0 ≤ f p := mul_nonneg (h.pos p) (w0 p)
  let Q := L.filter fun p => b p ≤ u - c
  let A := (L.powersetCard 2).filter (fun U => total b U ≤ u)
  let D (U : TSet) := L.filter fun p => b p ≤ u - total b U
  have hm (T : TSet) (ht : T ∈ A) (p : ℕ) (hp : p ∈ T) :
      T.erase p ∈ Q.powersetCard 1 ∧ p ∈ D (T.erase p) := by
    obtain ⟨he,htot⟩ := mem_filter.mp ht
    obtain ⟨hs',hcard⟩ := mem_powersetCard.mp he
    have he' : b p + total b (T.erase p) = total b T :=
      Finset.add_sum_erase T b hp
    have hsize : (T.erase p).card = 1 := by
      rw [card_erase_of_mem hp,hcard]
    refine ⟨mem_powersetCard.mpr ⟨?_,hsize⟩,
      mem_filter.mpr ⟨hs' hp,by linarith⟩⟩
    intro q hq
    have hq' : b q ≤ total b (T.erase p) :=
      single_le_sum (f := b) (fun i _ => h.pos i) hq
    exact mem_filter.mpr ⟨hs' (mem_of_mem_erase hq),by linarith [hc p (hs' hp)]⟩
  have h₁ := card_mark A (Q.powersetCard 1) D f hf 2
    (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2) hm
  rw [singleton_sum] at h₁
  have h₂ : (∑ p ∈ Q, (∑ q ∈ D {p}, f q) * mass f {p}) ≤
      (u - 2 * c + 2 * err) ^ 2 / 2 := by
    refine le_trans ?_ (prefix_triangle Q b f hf (u - 2 * c + 2 * err))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpL,hpu⟩ := mem_filter.mp hp
    have hpc := hc p hpL
    have he : total b {p} = b p := sum_singleton _ _
    have hD := h.logs (D {p}) c (u - total b {p})
      ((filter_subset _ _).trans hs) (by linarith)
      (fun q hq => ⟨hc q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩)
    have hQ := h.logs (Q.filter (fun q => b q ≤ b p)) c (b p)
      ((filter_subset _ _).trans ((filter_subset _ _).trans hs)) hpc.le
      (fun q hq =>
        ⟨hc q (mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
    rw [show mass f {p} = f p from prod_singleton _ _]
    apply mul_le_mul_of_nonneg_right _ (hf p)
    dsimp only [f]
    linarith only [hD,hQ,he]
  norm_num only [Nat.cast_ofNat] at h₁
  change (∑ U ∈ A, mass f U) ≤ _
  linarith only [h₁,h₂]

private lemma product_three {T : TSet} {b : ℕ → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ p ∈ T, c ≤ b p) (ht : T.card = 3) :
    c ^ 2 * (total b T - 2 * c) ≤ mass b T := by
  have aux (U : TSet) (hU : U ⊆ T) :
      c ^ U.card * (total b U + c - U.card * c) ≤ c * mass b U := by
    induction U using Finset.induction_on with
    | empty => simp [total,mass]
    | @insert p U hp ih =>
      have hU' := (insert_subset_iff.mp hU).2
      have hp' := h p (insert_subset_iff.mp hU).1
      have htot := total_lower hU' h
      have hmul := mul_le_mul_of_nonneg_left (ih hU') (h0.trans hp')
      have hex := mul_nonneg (pow_nonneg h0 U.card)
        (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr htot))
      simp only [total,mass,sum_insert hp,prod_insert hp,card_insert_of_notMem hp,
        Nat.cast_add,Nat.cast_one,pow_succ] at hmul hex ⊢
      linarith only [hmul,hex]
  rcases h0.eq_or_lt with hzero | hc
  · subst c
    simpa using (prod_nonneg h : 0 ≤ ∏ p ∈ T, b p)
  have ht' := aux T (Subset.refl _)
  rw [ht] at ht'
  norm_num only [Nat.cast_ofNat] at ht'
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [ht']

private def excl (a : ℝ) := max (4 * a - 1 / 2) 0

def pairCost (a : ℝ) :=
  Real.log ((1 / 2 + 2 * a) / (1 / 2 - a))

private def plainCost (a : ℝ) :=
  1 + pairCost a + (23 / 12 : ℝ) * excl a ^ 2 + 1 / 10000

private lemma third_point {a t : ℝ} (ha : 1 / 8 ≤ a) (hu : a ≤ 1 / 5)
    (ht : 1 + a - 2 * d < t) (ht' : t ≤ 1 + a) :
    t ≤ (23001 / 1000 : ℝ) *
      ((1 / 2 - a) ^ 2 * (t - 2 * (1 / 2 - a))) := by
  have hden : 0 < 3 * a * (1 / 2 - a) ^ 2 := by
    have ha0 : 0 < a := by linarith
    have hc0 : 0 < 1 / 2 - a := by linarith
    positivity
  have hh := (div_le_iff₀ hden).mp (E3_integrand_le_23 ha hu)
  have he : 23 * (3 * a) ≤
      (23001 / 1000 : ℝ) * (t - 2 * (1 / 2 - a)) := by
    unfold d at ht
    linarith
  linarith only [ht',hh,mul_le_mul_of_nonneg_right he (sq_nonneg (1 / 2 - a))]

private lemma third_cost {S L : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hs : L ⊆ S) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 1 / 5)
    (hc : ∀ p ∈ L, 1 / 2 - a < b p) :
    (∑ T ∈ (band L b (1 + a - d)).filter (fun T => T.card = 3),
      total b T * mass w T) ≤ H * (23 / 12 * excl a ^ 2 + 1 / 20000) := by
  let c := 1 / 2 - a
  let v := 1 + a - d
  let A := (band L b v).filter fun T => T.card = 3
  let f := fun p => b p * w p
  have hf (p : ℕ) : 0 ≤ f p := mul_nonneg (h.pos p) (w0 p)
  have c0 : 0 < c := by dsimp [c]; linarith
  change (∑ T ∈ A, total b T * mass w T) ≤ _
  rcases A.eq_empty_or_nonempty with he | ⟨T₀,hT₀⟩
  · rw [he,sum_empty]
    have := Hpos
    positivity
  have ha' : 1 / 8 ≤ a := by
    obtain ⟨ht,htc⟩ := mem_filter.mp hT₀
    obtain ⟨hts,_,htu⟩ := in_band.mp ht
    have hh := total_lower hts (fun p hp => (hc p hp).le)
    rw [htc] at hh
    norm_num only [Nat.cast_ofNat] at hh
    dsimp only [v] at htu
    linarith [dpos]
  let B := (L.powersetCard 2).filter fun U => total b U ≤ 1 + a - c
  let D (U : TSet) := S.filter fun p =>
    v - total b U - d < b p ∧ b p ≤ v - total b U
  have hm (T : TSet) (ht : T ∈ A) (p : ℕ) (hp : p ∈ T) :
      T.erase p ∈ B ∧ p ∈ D (T.erase p) := by
    obtain ⟨ht',htc⟩ := mem_filter.mp ht
    obtain ⟨hL,hl,hu⟩ := in_band.mp ht'
    have he : b p + total b (T.erase p) = total b T :=
      Finset.add_sum_erase T b hp
    have hr : c < b p := hc p (hL hp)
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hL,
      by rw [card_erase_of_mem hp,htc]⟩,?_⟩,
      mem_filter.mpr ⟨hs (hL hp),?_⟩⟩
    · dsimp only [v] at hu
      linarith only [dpos,hr,hu,he]
    · constructor <;> linarith only [he,hl,hu]
  have h₁ := card_mark A B D f hf 3 (fun _ ht => (mem_filter.mp ht).2) hm
  norm_num only [Nat.cast_ofNat] at h₁
  have h₂ : 3 * (∑ T ∈ A, mass f T) ≤ H * (∑ U ∈ B, mass f U) := by
    refine h₁.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_right ?_ (mass0 hf U)
    refine (h.logs (D U) (v - total b U - d) (v - total b U)
      (filter_subset _ _) (sub_le_self _ dpos.le)
      (fun _ hp => (mem_filter.mp hp).2)).trans ?_
    exact le_of_eq (by unfold H; ring)
  have h₃ : (∑ U ∈ B, mass f U) ≤ (excl a + 2 * err) ^ 2 / 4 := by
    have he : 1 + a - c - 2 * c = excl a := by
      rw [excl,max_eq_left (by linarith)]
      dsimp only [c]
      ring
    have hh := pair_triangle h L hs (c := c) (u := 1 + a - c) hc
      (by dsimp only [c]; linarith)
    rw [he] at hh
    exact hh
  have h₄ : (∑ T ∈ A, total b T * mass w T) ≤
      (23001 / 1000 : ℝ) * ∑ T ∈ A, mass f T := by
    rw [mul_sum]
    refine sum_le_sum fun T ht => ?_
    obtain ⟨ht',htc⟩ := mem_filter.mp ht
    obtain ⟨hL,hl,hu⟩ := in_band.mp ht'
    dsimp only [v] at hl hu
    have hpt := third_point (t := total b T) ha' ha
      (by linarith) (by linarith [dpos])
    have hprod := product_three c0.le (fun p hp => (hc p (hL hp)).le) htc
    have ht'' : total b T ≤ (23001 / 1000 : ℝ) * mass b T :=
      hpt.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))
    rw [show mass f T = mass b T * mass w T from prod_mul_distrib,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht'' (mass0 w0 T)
  have hex : 0 ≤ excl a := le_max_right _ _
  have hex' : excl a ≤ 3 / 10 := max_le (by linarith) (by norm_num)
  have h₅ : (23001 / 1000 : ℝ) * ((excl a + 2 * err) ^ 2 / 4) ≤
      3 * (23 / 12 * excl a ^ 2 + 1 / 20000) := by
    unfold err
    nlinarith only [hex',mul_self_le_mul_self hex hex']
  have h23 : 3 * (∑ T ∈ A, total b T * mass w T) ≤
      3 * (H * (23 / 12 * excl a ^ 2 + 1 / 20000)) := by
    calc 3 * (∑ T ∈ A, total b T * mass w T)
        ≤ (23001 / 1000 : ℝ) * (3 * ∑ T ∈ A, mass f T) := by linarith only [h₄]
      _ ≤ (23001 / 1000 : ℝ) * (H * ∑ U ∈ B, mass f U) :=
          mul_le_mul_of_nonneg_left h₂ (by norm_num)
      _ ≤ (23001 / 1000 : ℝ) * (H * ((excl a + 2 * err) ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ Hpos.le) (by norm_num)
      _ = H * ((23001 / 1000 : ℝ) * ((excl a + 2 * err) ^ 2 / 4)) := by ring
      _ ≤ H * (3 * (23 / 12 * excl a ^ 2 + 1 / 20000)) :=
          mul_le_mul_of_nonneg_left h₅ Hpos.le
      _ = 3 * (H * (23 / 12 * excl a ^ 2 + 1 / 20000)) := by ring
  linarith only [h23]

private lemma mom_one (Q : TSet) :
    (∑ T ∈ Q.powersetCard 1, mass w T) = ∑ p ∈ Q, w p := by
  rw [singleton_sum]
  simp only [mass,prod_singleton]

private lemma plain_cost {S L : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hs : L ⊆ S) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 1 / 5)
    (hc : ∀ p ∈ L, 1 / 2 - a < b p) :
    (∑ T ∈ band L b (1 + a - d), total b T * mass w T) ≤
      H * plainCost a := by
  let v := 1 + a - d
  let F := band L b v
  let A (n : ℕ) := F.filter fun T => T.card = n
  have hband (n : ℕ) (T : TSet) (ht : T ∈ A n) : T ∈ band S b v := by
    obtain ⟨hs',h'⟩ := in_band.mp (mem_filter.mp ht).1
    exact in_band.mpr ⟨hs'.trans hs,h'⟩
  have hm : ∀ T ∈ F, T.card ∈ ({1,2,3} : Finset ℕ) := by
    intro T ht
    obtain ⟨hst,hl,hu⟩ := in_band.mp ht
    dsimp only [v] at hl hu
    have hne : T.card ≠ 0 := by
      intro hz
      rw [card_eq_zero.mp hz] at hl
      norm_num [total,d] at hl
      linarith
    have ht4 : T.card < 4 := by
      by_contra! h4
      have h4' : (4 : ℝ) ≤ T.card := by exact_mod_cast h4
      have hh := (mul_le_mul_of_nonneg_right h4'
        (show 0 ≤ 1 / 2 - a by linarith)).trans
          (total_lower hst (fun p hp => (hc p hp).le))
      linarith [dpos]
    simp only [mem_insert,mem_singleton]
    omega
  have h₁ : (∑ T ∈ A 1, total b T * mass w T) ≤ H := by
    have hh := log_mark h (A 1) {∅} v (hband 1) (by
      intro T ht p hp
      rw [mem_singleton,← card_eq_zero,card_erase_of_mem hp,(mem_filter.mp ht).2])
    simpa [mass] using hh
  let Q := L.filter fun p => b p ≤ 1 / 2 + 2 * a
  have h₂ : (∑ T ∈ A 2, total b T * mass w T) ≤ H * (pairCost a + err) := by
    refine (log_mark h (A 2) (Q.powersetCard 1) v (hband 2) ?_).trans ?_
    · intro T ht p hp
      obtain ⟨hft,htc⟩ := mem_filter.mp ht
      obtain ⟨hts,_,hu⟩ := in_band.mp hft
      have he : b p + total b (T.erase p) = total b T :=
        Finset.add_sum_erase T b hp
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hp,htc]⟩
      intro q hq
      have hq' : b q ≤ total b (T.erase p) :=
        single_le_sum (fun i _ => h.pos i) hq
      dsimp only [v] at hu
      exact mem_filter.mpr ⟨hts (mem_of_mem_erase hq),by
        linarith only [dpos,hu,he,hq',hc p (hts hp)]⟩
    · rw [mom_one]
      exact mul_le_mul_of_nonneg_left
        (h.harmonic Q (1 / 2 - a) (1 / 2 + 2 * a)
          ((filter_subset _ _).trans hs) (by linarith) (by linarith)
          (fun p hp => ⟨hc p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩))
        Hpos.le
  have h₃ : (∑ T ∈ A 3, total b T * mass w T) ≤
      H * (23 / 12 * excl a ^ 2 + 1 / 20000) :=
    third_cost h hs h0 ha hc
  change (∑ T ∈ F, total b T * mass w T) ≤ _
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  simp only [sum_insert (by decide : 1 ∉ ({2,3} : Finset ℕ)),
    sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)),sum_singleton]
  dsimp only [A] at h₁ h₂ h₃
  unfold plainCost
  have he := mul_le_mul_of_nonneg_left
    (show err + 1 / 20000 ≤ (1 / 10000 : ℝ) by norm_num [err]) Hpos.le
  calc (∑ i ∈ F with i.card = 1, total b i * mass w i) +
        ((∑ i ∈ F with i.card = 2, total b i * mass w i) +
         (∑ i ∈ F with i.card = 3, total b i * mass w i))
      ≤ H + (H * (pairCost a + err) + H * (23 / 12 * excl a ^ 2 + 1 / 20000)) :=
        by exact add_le_add h₁ (add_le_add h₂ h₃)
    _ = H * (1 + pairCost a + 23 / 12 * excl a ^ 2) + H * (err + 1 / 20000) := by ring
    _ ≤ H * (1 + pairCost a + 23 / 12 * excl a ^ 2) + H * (1 / 10000) :=
        by exact add_le_add le_rfl he
    _ = H * (1 + pairCost a + 23 / 12 * excl a ^ 2 + 1 / 10000) := by ring

private def largeBand (L : TSet) (b : ℕ → ℝ) (v : ℝ) :=
  (band L b v).filter Finset.Nonempty

private lemma large_density {S L : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hs : L ⊆ S) {c v : ℝ} (hc : 3 / 10 ≤ c)
    (hL : ∀ p ∈ L, c < b p) (hv : v ≤ 3 * c) :
    (∑ T ∈ largeBand L b v, mass w T) ≤ H / c := by
  let A := largeBand L b v
  let Q := L.filter (fun p => b p ≤ v - c)
  have h0 : 0 < c := by linarith
  have hT (T : TSet) (ht : T ∈ A) :
      T ⊆ L ∧ v - d < total b T ∧ total b T ≤ v :=
    in_band.mp (mem_filter.mp ht).1
  have hmark : (∑ T ∈ A, total b T * mass w T) ≤
      H * (1 + ∑ p ∈ Q, w p) := by
    have hm (T : TSet) (ht : T ∈ A) (p : ℕ) (hp : p ∈ T) :
        T.erase p ∈ insert ∅ (Q.powersetCard 1) := by
      obtain ⟨hts,_,htu⟩ := hT T ht
      have he : b p + total b (T.erase p) = total b T :=
        Finset.add_sum_erase T b hp
      have hpc := hL p (hts hp)
      have hs' := (erase_subset p T).trans hts
      have hsize : (T.erase p).card < 2 := by
        by_contra! hn
        have hn' : (2 : ℝ) ≤ (T.erase p).card := by exact_mod_cast hn
        have hh := (mul_le_mul_of_nonneg_right hn' h0.le).trans
          (total_lower hs' (fun q hq => (hL q hq).le))
        linarith only [hh,he,hpc,htu,hv]
      rw [mem_insert,mem_powersetCard]
      by_cases hne : T.erase p = ∅
      · exact Or.inl hne
      · have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
        refine Or.inr ⟨?_,by omega⟩
        intro q hq
        have hq' : b q ≤ total b (T.erase p) :=
          single_le_sum (fun i _ => h.pos i) hq
        exact mem_filter.mpr ⟨hs' hq,by linarith only [he,hpc,htu,hq']⟩
    have hu := log_mark h A (insert ∅ (Q.powersetCard 1)) v
      (fun T ht => in_band.mpr ⟨(hT T ht).1.trans hs,(hT T ht).2⟩) hm
    rw [sum_insert (by simp [mem_powersetCard]),mom_one] at hu
    simpa only [mass,prod_empty] using hu
  change (∑ T ∈ A, mass w T) ≤ _
  rw [le_div_iff₀ h0,mul_comm]
  by_cases hv' : v ≤ 2 * c
  · have he : Q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp',hu⟩ := mem_filter.mp hp
      linarith [hL p hp']
    rw [he,sum_empty,add_zero,mul_one] at hmark
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) hmark
    intro T ht
    obtain ⟨p,hp⟩ := (mem_filter.mp ht).2
    exact mul_le_mul_of_nonneg_right
      ((hL p ((hT T ht).1 hp)).le.trans (single_le_sum (fun i _ => h.pos i) hp))
      (mass0 w0 T)
  · have hq := h.harmonic Q c (2 * c) ((filter_subset _ _).trans hs)
      (by linarith) (by linarith) (fun p hp =>
        ⟨hL p (mem_filter.mp hp).1,by linarith only [hv,(mem_filter.mp hp).2]⟩)
    rw [mul_div_cancel_right₀ _ h0.ne'] at hq
    have hh : 1 + ∑ p ∈ Q, w p ≤ (9 / 5 : ℝ) := by
      unfold err at hq
      linarith [log_two_lt_seven_tenths]
    have hlow : (9 / 5 : ℝ) * c * (∑ T ∈ A, mass w T) ≤
        ∑ T ∈ A, total b T * mass w T := by
      rw [mul_sum]
      refine sum_le_sum fun T ht => mul_le_mul_of_nonneg_right ?_ (mass0 w0 T)
      have hh' := (hT T ht).2.1
      unfold d at hh'
      linarith
    have h95 : (9 / 5 : ℝ) * (c * ∑ T ∈ A, mass w T) ≤ (9 / 5 : ℝ) * H := by
      rw [← mul_assoc]
      exact hlow.trans (hmark.trans (mul_le_mul_of_nonneg_left hh Hpos.le) |>.trans_eq (mul_comm H _))
    exact le_of_mul_le_mul_left h95 (by norm_num)

theorem large_factor_density :
    ∀ᶠ x : ℕ in atTop, ∀ (L : Finset ℕ) (c v : ℝ),
      L ⊆ fourthPrimeExponents x (9 / 100) (13 / 10) → 3 / 10 ≤ c →
      (∀ p ∈ L, c < fourthPrimeExponent x p) → v ≤ 3 * c →
      (∑ T ∈ L.powerset.filter (fun T => T.Nonempty ∧
        v - 1 / 100000000 < (∑ p ∈ T, fourthPrimeExponent x p) ∧
        (∑ p ∈ T, fourthPrimeExponent x p) ≤ v),
        ∏ p ∈ T, fourthPrimeWeight p) ≤
          (1 / 100000000 + 1 / 1000000000000000) / c := by
  filter_upwards [prime_bounds_eventually] with x hx
  intro L c v hs hc hL hv
  have he : L.powerset.filter (fun T => T.Nonempty ∧
      v - d < total (β x) T ∧ total (β x) T ≤ v) = largeBand L (β x) v := by
    ext T
    simp only [largeBand,band,mem_filter]
    tauto
  change (∑ T ∈ L.powerset.filter (fun T => T.Nonempty ∧
    v - d < total (β x) T ∧ total (β x) T ≤ v), mass w T) ≤ H / c
  rw [he]
  exact large_density hx hs hc hL hv

def modelPolynomial (n : ℕ) : ℝ :=
  if n = 0 then 1 else ((n - 1).choose 2 : ℝ)

private lemma poly_nn (n : ℕ) : 0 ≤ modelPolynomial n := by
  unfold modelPolynomial
  split <;> positivity

private lemma poly_le {n : ℕ} (hn : n ≤ 13) : modelPolynomial n ≤ 66 := by
  unfold modelPolynomial
  split
  · norm_num
  · exact_mod_cast (Nat.choose_le_choose 2 (show n - 1 ≤ 12 by omega)).trans
      (by decide : Nat.choose 12 2 ≤ 66)

private def zetaM (a : ℝ) := max (30 * (a - 1 / 6)) 0

private def medCost (z : ℝ) :=
  4 * ((7 / 10 : ℝ) ^ 3 / 6 * z ^ 3 +
    (7 / 10 : ℝ) ^ 4 / (8 * (1 - 7 / 25)) * z ^ 4) +
    15 * (7 / 10 : ℝ) ^ 6 / (720 * (1 - 7 / 50)) * z ^ 6

private def moment (r : ℕ) := (7 / 10 : ℝ) ^ r / r.factorial

private def A3 (r : ℕ) : ℝ :=
  if r = 3 then modelPolynomial r * moment r else 0

private def A4 (r : ℕ) : ℝ :=
  if 4 ≤ r then modelPolynomial r * moment r else 0

private def A6 (r : ℕ) : ℝ :=
  if 7 ≤ r then modelPolynomial r * moment (r - 1) else 0

private def fee (r : ℕ) (z : ℝ) :=
  4 * (A3 r * z ^ 3 + A4 r * z ^ 4) + A6 r * z ^ 6

private lemma fee_h3 : (∑ r ∈ range 14, A3 r) ≤ (7 / 10 : ℝ) ^ 3 / 6 := by
  have h1 : (∑ r ∈ range 14, A3 r) = A3 3 := by
    rw [Finset.sum_eq_single 3]
    · intro b _ hb
      simp [A3, hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (by norm_num)) h
  rw [h1]
  norm_num [A3, modelPolynomial, moment, Nat.choose_two_right, Nat.factorial]

private lemma fee_h4_lo : (∑ r ∈ Ico 4 9, A4 r) ≤ 41 / 1000 := by
  have hset : Ico 4 9 = {4, 5, 6, 7, 8} := by decide
  rw [hset]
  norm_num [A4, modelPolynomial, moment, Nat.choose_two_right, Nat.factorial]

private lemma fee_h4_hi : (∑ r ∈ Ico 9 14, A4 r) ≤ 1 / 10000 := by
  have hset : Ico 9 14 = {9, 10, 11, 12, 13} := by decide
  rw [hset]
  norm_num [A4, modelPolynomial, moment, Nat.choose_two_right, Nat.factorial]

private lemma fee_h4 : (∑ r ∈ range 14, A4 r) ≤ (7 / 10 : ℝ) ^ 4 / (8 * (1 - 7 / 25)) := by
  have hzero : (∑ r ∈ range 4, A4 r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hlt : r < 4 := Finset.mem_range.mp hr
    simp [A4, show ¬ (4 ≤ r) by omega]
  have hsplit : range 14 = range 4 ∪ (Ico 4 9 ∪ Ico 9 14) := by decide
  rw [hsplit, Finset.sum_union (by decide), Finset.sum_union (by decide), hzero, zero_add]
  have h1 := fee_h4_lo
  have h2 := fee_h4_hi
  linarith

private lemma fee_h6 : (∑ r ∈ range 14, A6 r) ≤ 15 * (7 / 10 : ℝ) ^ 6 / (720 * (1 - 7 / 50)) := by
  have hzero : (∑ r ∈ range 7, A6 r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hlt : r < 7 := Finset.mem_range.mp hr
    simp [A6, show ¬ (7 ≤ r) by omega]
  have hsplit : range 14 = range 7 ∪ {7, 8, 9, 10, 11, 12, 13} := by decide
  rw [hsplit, Finset.sum_union (by decide), hzero, zero_add]
  norm_num [A6, modelPolynomial, moment, Nat.choose_two_right, Nat.factorial]

private lemma fee_total {z : ℝ} (hz : 0 ≤ z) :
    (∑ r ∈ range 14, fee r z) ≤ medCost z := by
  have h3 := fee_h3
  have h4 := fee_h4
  have h6 := fee_h6
  unfold fee medCost
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h3 (by positivity))
    (mul_le_mul_of_nonneg_right h4 (by positivity))) (by norm_num))
    (mul_le_mul_of_nonneg_right h6 (by positivity))

private lemma medium_sum {S M : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hs : M ⊆ S) {a : ℝ} (ha : a ≤ 1 / 5)
    (hm : ∀ p ∈ M, 1 / 2 - 2 * a < b p ∧ b p ≤ a - d / 2) :
    (∑ p ∈ M, w p) ≤ (7 / 10 : ℝ) * zetaM a := by
  rcases M.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,sum_empty]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  have hg := (hm p hp).1.trans_le (hm p hp).2
  have ha' : 1 / 6 ≤ a := by linarith [dpos]
  have ha0 : 0 < a := by linarith
  have hc : 0 < 1 / 2 - 2 * a := by linarith
  have ht := hc.trans hg
  have hsum := h.harmonic M (1 / 2 - 2 * a) (a - d / 2) hs
    (by linarith) hg.le hm
  have hsmall := Real.log_le_sub_one_of_pos (div_pos ht ha0)
  have he : (a - d / 2) / a ≤ 1 - err := by
    rw [div_le_iff₀ ha0]
    unfold d err
    linarith
  have hb := medium_log_ratio_le_linear ha' ha
  rw [Real.log_div ht.ne' hc.ne'] at hsum
  rw [Real.log_div ht.ne' ha0.ne'] at hsmall
  rw [Real.log_div ha0.ne' hc.ne'] at hb
  rw [zetaM,max_eq_left (by linarith)]
  linarith only [hsum,hsmall,he,hb]

private lemma medium_moment {M : TSet} {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hm : (∑ p ∈ M, w p) ≤ 7 / 10 * z) {k r : ℕ} (hk : k ≤ r) :
    (∑ U ∈ M.powersetCard r, mass w U) ≤ moment r * z ^ k := by
  have hwM := sum_nonneg (s := M) (fun p _ => w0 p)
  have hc := pow_le_pow_left₀ hwM hm r
  have ht := pow_le_pow_of_le_one hz hz' hk
  refine (unordered_product_bound M w w0 r).trans ?_
  refine (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow,moment,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

private def largeSum (b : ℕ → ℝ) (L : TSet) (v : ℝ) (U : TSet) :=
  ∑ V ∈ band L b (v - total b U), (total b U + total b V) * mass w V

private def rowCost (b : ℕ → ℝ) (M L : TSet) (v : ℝ) (r : ℕ) :=
  modelPolynomial r * ∑ U ∈ M.powersetCard r, mass w U * largeSum b L v U

private lemma largeSum_split (b : ℕ → ℝ) (L : TSet) (v : ℝ) (U : TSet) :
    largeSum b L v U =
      (∑ V ∈ largeBand L b (v - total b U),
        (total b U + total b V) * mass w V) +
      if v - d < total b U ∧ total b U ≤ v then total b U else 0 := by
  unfold largeSum largeBand
  rw [← sum_filter_add_sum_filter_not _ Finset.Nonempty]
  congr 1
  have hem : ∅ ∈ band L b (v - total b U) ↔
      v - d < total b U ∧ total b U ≤ v := by
    rw [in_band,and_iff_right (empty_subset _),
      show total b ∅ = 0 from sum_empty]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simp only [Finset.not_nonempty_iff_eq_empty,sum_filter,sum_ite_eq',hem,
    show total b ∅ = 0 from sum_empty,show mass w ∅ = 1 from prod_empty, add_zero,mul_one]

private lemma mixed_large {S M L : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hs : L ⊆ S) {a : ℝ} (ha : a ≤ 1 / 5)
    (hc : ∀ p ∈ L, 1 / 2 - a < b p)
    (hm : ∀ p ∈ M, 1 / 2 - 2 * a < b p ∧ b p ≤ a - d / 2)
    {r : ℕ} (hr : 3 ≤ r) {U : TSet} (hu : U ∈ M.powersetCard r) :
    (∑ V ∈ largeBand L b (1 + a - d - total b U),
      (total b U + total b V) * mass w V) ≤ 4 * H := by
  obtain ⟨hs',he⟩ := mem_powersetCard.mp hu
  have hr' : (3 : ℝ) ≤ U.card := by
    exact_mod_cast (show 3 ≤ U.card by omega)
  have hlow := (mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ 1 / 2 - 2 * a by linarith)).trans
      (total_lower hs' (fun p hp => (hm p hp).1.le))
  let c := 1 / 2 - a
  have hc' : 3 / 10 ≤ c := by dsimp only [c]; linarith
  have c0 : 0 < c := by linarith
  have hv : 1 + a - d - total b U ≤ 3 * c := by
    dsimp only [c]
    linarith [dpos]
  have hu' := large_density h hs hc' hc hv
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu'
    (show 0 ≤ 4 * c by positivity)).trans
    (le_of_eq (show 4 * c * (H / c) = 4 * H by field_simp)))
  rw [mul_sum]
  refine sum_le_sum fun V hV' => mul_le_mul_of_nonneg_right ?_ (mass0 w0 V)
  have hV := (in_band.mp (mem_filter.mp hV').1).2.2
  dsimp only [c]
  linarith only [hV,ha,dpos]

private lemma medium_only {S M : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hs : M ⊆ S) {a : ℝ} (ha : a ≤ 1 / 5)
    (hm : ∀ p ∈ M, 1 / 2 - 2 * a < b p ∧ b p ≤ a - d / 2)
    {r : ℕ} (hr : 3 ≤ r) :
    (∑ U ∈ (M.powersetCard r).filter (fun U =>
      1 + a - d - d < total b U ∧ total b U ≤ 1 + a - d),
      total b U * mass w U) ≤
      if 7 ≤ r then H * ∑ U ∈ M.powersetCard (r - 1), mass w U else 0 := by
  split
  · apply log_mark h _ _ (1 + a - d)
    · intro U hu
      obtain ⟨hi,hb⟩ := mem_filter.mp hu
      exact in_band.mpr ⟨(mem_powersetCard.mp hi).1.trans hs,hb⟩
    · intro U hu p hp
      obtain ⟨hs',he⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
      exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs',
        by rw [card_erase_of_mem hp,he]⟩
  · rename_i hr7
    apply le_of_eq
    apply sum_eq_zero
    intro U hu
    obtain ⟨hi,hl,_⟩ := mem_filter.mp hu
    obtain ⟨hs',he⟩ := mem_powersetCard.mp hi
    have hu3 : 3 ≤ U.card := by omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
    have hap := (h.pos p).trans (hm p (hs' hp)).2
    have hle : total b U ≤ (U.card : ℝ) * (a - d / 2) := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := U) (f := b) (g := fun _ => a - d / 2)
          fun q hq => (hm q (hs' hq)).2)
    have h6 : (U.card : ℝ) ≤ 6 := by
      exact_mod_cast (show U.card ≤ 6 by omega)
    exfalso
    have h6a : (U.card : ℝ) * (a - d / 2) ≤ 6 * a - 3 * d := by
      calc (U.card : ℝ) * (a - d / 2) ≤ 6 * (a - d / 2) := mul_le_mul_of_nonneg_right h6 hap
        _ = 6 * a - 3 * d := by ring
    unfold d at hl h6a hle
    linarith only [hl, hle, h6a, ha]

private lemma row_bound {S M L : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hM : M ⊆ S) (hL : L ⊆ S) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 1 / 5)
    (hc : ∀ p ∈ L, 1 / 2 - a < b p)
    (hm : ∀ p ∈ M, 1 / 2 - 2 * a < b p ∧ b p ≤ a - d / 2) (r : ℕ) :
    rowCost b M L (1 + a - d) r ≤
      H * ((if r = 0 then plainCost a else 0) + fee r (zetaM a)) := by
  by_cases hr0 : r = 0
  · subst r
    simpa [rowCost,modelPolynomial,largeSum,total,mass,fee,A3,A4,A6]
      using plain_cost h hL h0 ha hc
  by_cases hr : 3 ≤ r
  case neg =>
    have : r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl <;>
      norm_num [rowCost,modelPolynomial,fee,A3,A4,A6,Nat.choose_two_right]
  let v := 1 + a - d
  let z := zetaM a
  let Y (k : ℕ) := ∑ U ∈ M.powersetCard k, mass w U
  have hz : 0 ≤ z := le_max_right _ _
  have hz' : z ≤ 1 := max_le (by linarith) (by norm_num)
  have hmom := medium_sum h hM ha hm
  have hsum : (∑ U ∈ M.powersetCard r, mass w U * largeSum b L v U) ≤
      4 * H * Y r + (if 7 ≤ r then H * Y (r - 1) else 0) := by
    refine le_trans ?_ (add_le_add (le_refl (4 * H * Y r))
      (medium_only h hM ha hm hr))
    unfold Y
    rw [mul_sum,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun U hu => ?_
    rw [largeSum_split,mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm (mass w U)]
      exact mul_le_mul_of_nonneg_right (mixed_large h hL ha hc hm hr hu) (mass0 w0 U)
    · split <;> simp [mul_comm]
  have h34 : modelPolynomial r * Y r ≤ A3 r * z ^ 3 + A4 r * z ^ 4 := by
    by_cases h3 : r = 3
    · have hu : Y r ≤ moment r * z ^ 3 := medium_moment hz hz' hmom hr
      rw [A3,A4,if_pos h3,if_neg (show ¬4 ≤ r by omega),
        zero_mul,add_zero,mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (poly_nn r)
    · have h4 : 4 ≤ r := by omega
      have hu : Y r ≤ moment r * z ^ 4 := medium_moment hz hz' hmom h4
      rw [A3,A4,if_neg h3,if_pos h4,zero_mul,zero_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (poly_nn r)
  have h6 : modelPolynomial r * (if 7 ≤ r then H * Y (r - 1) else 0) ≤
      H * (A6 r * z ^ 6) := by
    by_cases h7 : 7 ≤ r
    · have hu : Y (r - 1) ≤ moment (r - 1) * z ^ 6 :=
        medium_moment hz hz' hmom (by omega)
      rw [if_pos h7,A6,if_pos h7]
      linarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu (poly_nn r)) Hpos.le]
    · simp [h7,A6]
  rw [if_neg hr0,zero_add]
  change modelPolynomial r *
    (∑ U ∈ M.powersetCard r, mass w U * largeSum b L v U) ≤ H * fee r z
  refine (mul_le_mul_of_nonneg_left hsum (poly_nn r)).trans ?_
  unfold fee
  linarith only [h6,mul_le_mul_of_nonneg_left h34 Hpos.le]

private def density (a : ℝ) := plainCost a + medCost (zetaM a)

private abbrev Package := (Σ _ : ℕ, Σ _ : TSet, TSet)

private def cube (M L : TSet) (b : ℕ → ℝ) (v : ℝ) : Finset Package :=
  (range 14).sigma (fun r =>
    (M.powersetCard r).sigma (fun U => band L b (v - total b U)))

private def packageCost (b : ℕ → ℝ) (z : Package) :=
  modelPolynomial z.1 * (mass w z.2.1 *
    ((total b z.2.1 + total b z.2.2) * mass w z.2.2))

private lemma cube_bound {S M L : TSet} {b : ℕ → ℝ} (h : PrimeBounds S b)
    (hM : M ⊆ S) (hL : L ⊆ S) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 1 / 5)
    (hc : ∀ p ∈ L, 1 / 2 - a < b p)
    (hm : ∀ p ∈ M, 1 / 2 - 2 * a < b p ∧ b p ≤ a - d / 2) :
    (∑ z ∈ cube M L b (1 + a - d), packageCost b z) ≤ H * density a := by
  have he : (∑ z ∈ cube M L b (1 + a - d), packageCost b z) =
      ∑ r ∈ range 14, rowCost b M L (1 + a - d) r := by
    unfold cube rowCost largeSum packageCost
    rw [sum_sigma]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_sigma,mul_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum,mul_sum]
  rw [he]
  refine (sum_le_sum (fun r _ => row_bound h hM hL h0 ha hc hm r)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_ite_eq',if_pos (by simp : 0 ∈ range 14)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (fee_total (z := zetaM a) (le_max_right _ _))) Hpos.le

private lemma pair_integrable :
    IntervalIntegrable pairCost volume 0 (1 / 5) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  intro a ha
  have h1 : 0 < 1 / 2 + 2 * a := by linarith [ha.1]
  have h2 : 0 < 1 / 2 - a := by linarith [ha.2]
  exact (((by fun_prop : ContinuousAt (fun t : ℝ => 1 / 2 + 2 * t) a).div
    (by fun_prop : ContinuousAt (fun t : ℝ => 1 / 2 - t) a) h2.ne').log
      (div_pos h1 h2).ne').continuousWithinAt

theorem model_pair_integral :
    (∫ a in (0 : ℝ)..(1 / 5 : ℝ), pairCost a) < 11126 / 100000 := by
  let F (t : ℝ) := (1 / 2 + 2 * t) / 2 * Real.log (1 / 2 + 2 * t) +
    (1 / 2 - t) * Real.log (1 / 2 - t)
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) (1 / 5)) :
      HasDerivAt F (pairCost t) t := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 5)] at ht
    have h1 : 0 < 1 / 2 + 2 * t := by linarith [ht.1]
    have h2 : 0 < 1 / 2 - t := by linarith [ht.2]
    have hA : HasDerivAt (fun u : ℝ => 1 / 2 + 2 * u) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 / 2 : ℝ)
    have hB : HasDerivAt (fun u : ℝ => 1 / 2 - u) (-1) t :=
      (hasDerivAt_id' t).const_sub _
    have hF := ((hA.div_const 2).mul (hA.log h1.ne')).add
      (hB.mul (hB.log h2.ne'))
    refine hF.congr_deriv ?_
    rw [pairCost,Real.log_div h1.ne' h2.ne']
    have h1' : (1 / 2 + 2 * t) / 2 * (2 / (1 / 2 + 2 * t)) = 1 := by
      rw [div_mul_div_comm, mul_comm (1 / 2 + 2 * t) 2, div_self (by positivity)]
    have h2' : (1 / 2 - t) * (-1 / (1 / 2 - t)) = -1 := by
      rw [mul_div_assoc', mul_neg_one, neg_div, div_self h2.ne']
    rw [h1', h2']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd pair_integrable]
  have he : F (1 / 5) - F 0 =
      (9 / 20 : ℝ) * Real.log (9 / 5) + (3 / 10 : ℝ) * Real.log (3 / 5) := by
    have he₁ : Real.log (9 / 5 : ℝ) =
        Real.log (9 / 10 : ℝ) - Real.log (1 / 2 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have he₂ : Real.log (3 / 5 : ℝ) =
        Real.log (3 / 10 : ℝ) - Real.log (1 / 2 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [he₁,he₂]
    unfold F
    norm_num <;> ring
  rw [he]
  exact E2_exact_lt_rational

private lemma excl_integral :
    (23 / 12 : ℝ) * (∫ a in (0 : ℝ)..(1 / 5 : ℝ), excl a ^ 2) = 69 / 16000 := by
  have hi : Continuous (fun a => excl a ^ 2) := by
    unfold excl
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 (1 / 8)) (hi.intervalIntegrable _ (1 / 5))]
  have hz : (∫ a in (0 : ℝ)..(1 / 8 : ℝ), excl a ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      intro a ha
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ha
      dsimp only [excl]
      rw [max_eq_right (show 4 * a - 1 / 2 ≤ 0 by linarith [ha.2]), zero_pow (by norm_num : 2 ≠ 0)]),
      intervalIntegral.integral_zero]
  rw [hz,zero_add,intervalIntegral.integral_congr
    (g := fun a => (4 * a - 1 / 2) ^ 2) (by
      intro a ha
      rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 1 / 5)] at ha
      dsimp only [excl]
      rw [max_eq_left (by linarith [ha.1])])]
  exact E3_integral_bound_value

private lemma zeta_integral (n : ℕ) (hn : 0 < n) :
    (∫ a in (0 : ℝ)..(1 / 5 : ℝ), zetaM a ^ n) =
      1 / (30 * ((n : ℝ) + 1)) := by
  have hi : Continuous (fun a => zetaM a ^ n) := by
    unfold zetaM
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 (1 / 6)) (hi.intervalIntegrable _ (1 / 5))]
  have hz : (∫ a in (0 : ℝ)..(1 / 6 : ℝ), zetaM a ^ n) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      intro a ha
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 6)] at ha
      dsimp only [zetaM]
      rw [max_eq_right (by linarith [ha.2]),zero_pow hn.ne']),
      intervalIntegral.integral_zero]
  let F := fun t : ℝ =>
    (30 * (t - 1 / 6)) ^ (n + 1) / (30 * ((n : ℝ) + 1))
  have hd (a : ℝ) (ha : a ∈ Set.uIcc (1 / 6 : ℝ) (1 / 5)) :
      HasDerivAt F (zetaM a ^ n) a := by
    rw [Set.uIcc_of_le (by norm_num : (1 / 6 : ℝ) ≤ 1 / 5)] at ha
    have hg : HasDerivAt (fun t : ℝ => 30 * (t - 1 / 6)) 30 a := by
      simpa using ((hasDerivAt_id' a).sub_const (1 / 6 : ℝ)).const_mul (30 : ℝ)
    refine ((hg.pow (n + 1)).div_const (30 * ((n : ℝ) + 1))).congr_deriv ?_
    dsimp only [zetaM]
    rw [max_eq_left (by linarith [ha.1]),Nat.add_sub_cancel]
    push_cast
    field_simp <;> ring
  rw [hz,zero_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  norm_num [F]

private lemma med_integral :
    (∫ a in (0 : ℝ)..(1 / 5 : ℝ), medCost (zetaM a)) = EmRational := by
  have ic (c : ℝ) (n : ℕ) :
      IntervalIntegrable (fun a => c * zetaM a ^ n) volume 0 (1 / 5) :=
    (show Continuous (fun a => c * zetaM a ^ n) by
      unfold zetaM
      fun_prop).intervalIntegrable _ _
  unfold medCost
  rw [intervalIntegral.integral_add (((ic _ 3).add (ic _ 4)).const_mul _) (ic _ 6),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ic _ 3) (ic _ 4),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,zeta_integral 3 (by decide),
    zeta_integral 4 (by decide),zeta_integral 6 (by decide),← EmRational_eq]
  norm_num

private lemma extra_integrable :
    IntervalIntegrable (fun a => (23 / 12 : ℝ) * excl a ^ 2) volume 0 (1 / 5) ∧
    IntervalIntegrable (fun a => medCost (zetaM a)) volume 0 (1 / 5) := by
  constructor
  · exact (show Continuous (fun a => (23 / 12 : ℝ) * excl a ^ 2)
      by unfold excl; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun a => medCost (zetaM a))
      by unfold medCost zetaM; fun_prop).intervalIntegrable _ _

private lemma density_int :
    IntervalIntegrable density volume 0 (1 / 5) :=
  ((((intervalIntegrable_const (c := (1 : ℝ))).add pair_integrable).add
    extra_integrable.1).add (intervalIntegrable_const (c := (1 / 10000 : ℝ)))).add
      extra_integrable.2

private lemma density_bound :
    (∫ a in (0 : ℝ)..(1 / 5 : ℝ), density a) ≤
      1 / 5 + 11126 / 100000 + 69 / 16000 + EmRational + 1 / 10000 := by
  have h₁ : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 (1 / 5) :=
    intervalIntegrable_const
  have h₂ : IntervalIntegrable (fun _ => (1 / 10000 : ℝ)) volume 0 (1 / 5) :=
    intervalIntegrable_const
  have h₃ := h₁.add pair_integrable
  have h₄ := h₃.add extra_integrable.1
  unfold density plainCost
  rw [intervalIntegral.integral_add (h₄.add h₂) extra_integrable.2,
    intervalIntegral.integral_add h₄ h₂,
    intervalIntegral.integral_add h₃ extra_integrable.1,
    intervalIntegral.integral_add h₁ pair_integrable,
    intervalIntegral.integral_const_mul,excl_integral,med_integral,
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  linarith only [model_pair_integral]

def modelA (x j : ℕ) : ℝ :=
  Real.log (modelBlockScale x j) / Real.log x - 1 + fixedEtaValue

def modelPass (x j k : ℕ) : Prop :=
  ∀ p ∈ k.primeFactors,
    1 / 2 - 2 * modelA x j < β x p ∧
      (β x p < modelA x j ∨ 1 / 2 - modelA x j < β x p)

def modelMarks (x j k : ℕ) :=
  k.primeFactors.filter fun p => β x p < modelA x j

def postWeight (x k : ℕ) : ℝ :=
  ∑ j ∈ range (modelBlockCount x),
    if modelPass x j k then
      modelWindow x j k * modelPolynomial (modelMarks x j k).card
    else 0

def modelModuli (x : ℕ) :=
  (Ioc x (x ^ 2)).filter fun k => postWeight x k ≠ 0

def sievedRawMass (x : ℕ) : ℝ :=
  ∑ k ∈ modelModuli x,
    (quadHitCount x k : ℝ) * Real.log k * postWeight x k

def M_model (x : ℕ) : ℝ :=
  ∑ k ∈ modelModuli x,
    ((x : ℝ) * (rho k : ℝ) / k) * Real.log k * postWeight x k

def charge (x k : ℕ) := β x k * w k * postWeight x k

private lemma post_nn (x k : ℕ) : 0 ≤ postWeight x k := by
  unfold postWeight
  refine sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (window_nn _ _ _) (poly_nn _)
  · exact le_rfl

private lemma post_bound {x k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ j < modelBlockCount x, modelWindow x j k ≠ 0 → modelPass x j k →
      modelPolynomial (modelMarks x j k).card ≤ C) :
    postWeight x k ≤ C := by
  refine le_trans ?_ (show
      (∑ j ∈ range (modelBlockCount x), modelWindow x j k) * C ≤ C by
    simpa using mul_le_mul_of_nonneg_right (window_total x k) hC)
  rw [sum_mul]
  unfold postWeight
  refine sum_le_sum fun j hj => ?_
  split
  · rename_i hp
    by_cases hz : modelWindow x j k = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left
        (hc j (mem_range.mp hj) hz hp) (window_nn _ _ _)
  · exact mul_nonneg (window_nn _ _ _) hC

private lemma active_block {x k : ℕ} (hk : k ∈ modelModuli x) :
    ∃ j < modelBlockCount x, modelWindow x j k ≠ 0 ∧ modelPass x j k := by
  have hne := (mem_filter.mp hk).2
  unfold postWeight at hne
  obtain ⟨j,hj,h⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine ⟨j,mem_range.mp hj,?_⟩
  split at h
  · rename_i hp
    exact ⟨left_ne_zero_of_mul h,hp⟩
  · exact (h rfl).elim

private structure ModelSize (x : ℕ) : Prop where
  gt : 1 < (x : ℝ)
  pow : 2 ≤ (x : ℝ) ^ (9 / 100 : ℝ)
  thin : 2 * Real.log modelRatio ≤ d * Real.log x
  primes : PrimeBounds (pool x) (β x)

private lemma size_eventually : ∀ᶠ x : ℕ in atTop, ModelSize x := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ((tendsto_rpow_atTop
      (show (0 : ℝ) < 9 / 100 by norm_num)).comp ht).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop
      (2 * Real.log modelRatio / d),
    prime_bounds_eventually] with x hx hp hl hb
  refine ⟨hx,hp,?_,hb⟩
  change 2 * Real.log modelRatio / d ≤ Real.log (x : ℝ) at hl
  simpa [mul_comm] using (div_le_iff₀ dpos).mp hl

private lemma scale_bounds {x j : ℕ} (hx : 1 < (x : ℝ))
    (hj : j < modelBlockCount x) :
    (x : ℝ) ≤ modelBlockScale x j ∧
    modelA x j < 1 / 5 + fixedEtaValue ∧ fixedEtaValue ≤ modelA x j := by
  have hxp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hlow : (x : ℝ) ≤ modelBlockScale x j :=
    le_mul_of_one_le_right hxp.le (one_le_pow₀ ratio_gt.le)
  have hu : modelBlockScale x j < (x : ℝ) ^ (6 / 5 : ℝ) := by
    rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num,
      Real.rpow_add hxp,Real.rpow_one]
    exact mul_lt_mul_of_pos_left ((modelBlockCount_spec x).2 j hj) hxp
  have hr := Real.log_lt_log (hxp.trans_le hlow) hu
  rw [Real.log_rpow hxp] at hr
  have hu' := (div_lt_iff₀ hl).mpr hr
  have hl' := (one_le_div hl).mpr (Real.log_le_log hxp hlow)
  unfold modelA
  exact ⟨hlow,by linarith,by linarith⟩

private lemma active_size {x k : ℕ} (h : ModelSize x)
    (hk : k ∈ modelModuli x) :
    1 < β x k ∧ β x k < 6 / 5 + d := by
  obtain ⟨j,hj,hw,_⟩ := active_block hk
  have hx := h.gt
  have hxp := zero_lt_one.trans hx
  have hxn : 0 < x := by exact_mod_cast hxp
  have hkp : (x : ℝ) < k := by
    exact_mod_cast (mem_Ioc.mp (mem_filter.mp hk).1).1
  have hl := Real.log_pos hx
  obtain ⟨_,hu,ht⟩ := modelWindow_support hxn hj hw
  have hs := hu.trans (mul_lt_mul_of_pos_left ht (pow_pos ratio_pos 2))
  have hh := Real.log_lt_log (hxp.trans hkp) hs
  rw [Real.log_mul (pow_pos ratio_pos 2).ne' (Real.rpow_pos_of_pos hxp _).ne',
    Real.log_pow,Real.log_rpow hxp] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨(one_lt_div hl).mpr (Real.log_lt_log hxp hkp),
    (div_lt_iff₀ hl).mpr (calc
      Real.log (k : ℝ) < 2 * Real.log modelRatio + 6 / 5 * Real.log (x : ℝ) := hh
      _ ≤ d * Real.log (x : ℝ) + 6 / 5 * Real.log (x : ℝ) := add_le_add h.thin le_rfl
      _ = (6 / 5 + d) * Real.log (x : ℝ) := by ring)⟩

private lemma active_pool {x k : ℕ} (h : ModelSize x)
    (hk : k ∈ modelModuli x) :
    k.primeFactors ⊆ pool x := by
  obtain ⟨j,hj,_,hp⟩ := active_block hk
  have ha := (scale_bounds h.gt hj).2.1
  have hu := (active_size h hk).2
  intro p hpf
  have hpr := Nat.prime_of_mem_primeFactors hpf
  have hlow : 9 / 100 < β x p := by
    have ht := (hp p hpf).1
    unfold fixedEtaValue at ha
    linarith
  have hu' : β x p ≤ β x k := by
    apply div_le_div_of_nonneg_right _ (Real.log_pos h.gt).le
    exact Real.log_le_log (by exact_mod_cast hpr.pos)
      (by exact_mod_cast Nat.le_of_mem_primeFactors hpf)
  have hu'' : β x p ≤ 13 / 10 := by
    unfold d at hu
    linarith
  exact (exp_mem h.gt hpr _ _).mpr ⟨hlow,hu''⟩

private lemma radical_total (x k : ℕ) :
    total (β x) k.primeFactors =
      β x (∏ p ∈ k.primeFactors, p) := by
  unfold total β fourthPrimeExponent
  rw [← sum_div,Nat.cast_prod,
    Real.log_prod (s := k.primeFactors) (f := fun p : ℕ => (p : ℝ))
      (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]

private lemma active_card {x k : ℕ} (h : ModelSize x)
    (hk : k ∈ modelModuli x) :
    k.primeFactors.card ≤ 13 := by
  have hk0 : 0 < k :=
    (Nat.zero_le x).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1
  have hpos : 0 < ∏ p ∈ k.primeFactors, p :=
    prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hh := total_lower (active_pool h hk)
    (fun p hp => (h.primes.range_mem p hp).1.le)
  rw [radical_total] at hh
  have he : β x (∏ p ∈ k.primeFactors, p) ≤ β x k :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hpos)
        (by exact_mod_cast Nat.le_of_dvd hk0 (Nat.prod_primeFactors_dvd k)))
      (Real.log_pos h.gt).le
  have hu := (active_size h hk).2
  unfold d at hu
  by_contra! hlt
  have h14 : (14 : ℝ) ≤ k.primeFactors.card := by
    exact_mod_cast (show 14 ≤ k.primeFactors.card by omega)
  linarith only [h14,hh,he,hu]

private lemma active_weight {x k : ℕ} (h : ModelSize x)
    (hk : k ∈ modelModuli x) :
    postWeight x k ≤ 66 := by
  apply post_bound (by norm_num)
  intro j _ _ _
  exact poly_le ((card_filter_le _ _).trans (active_card h hk))

private lemma squarefree_data {k : ℕ} (hs : Squarefree k) (x : ℕ) :
    total (β x) k.primeFactors = β x k ∧
    mass w k.primeFactors = w k := by
  constructor
  · rw [radical_total,Nat.prod_primeFactors_of_squarefree hs]
  · unfold mass w fourthPrimeWeight
    rw [prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,
      ← rho_prime_product k.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp),
      Nat.prod_primeFactors_of_squarefree hs]

private lemma charge0 {x : ℕ} (h : ModelSize x) (k : ℕ) : 0 ≤ charge x k :=
  mul_nonneg (mul_nonneg (h.primes.pos k) (w0 k)) (post_nn x k)

private lemma charge_eq {x : ℕ} (h : ModelSize x) (k : ℕ) :
    ((x : ℝ) * (rho k : ℝ) / k) * Real.log k * postWeight x k =
      innerBudget x * charge x k := by
  have hl := Real.log_pos h.gt
  unfold innerBudget charge β fourthPrimeExponent w fourthPrimeWeight
  field_simp <;> ring

private lemma model_normalized {x : ℕ} (h : ModelSize x) :
    M_model x = innerBudget x * ∑ k ∈ modelModuli x, charge x k := by
  rw [M_model,mul_sum]
  exact sum_congr rfl fun k _ => charge_eq h k

def repeated (x : ℕ) :=
  (modelModuli x).filter (fun k => ¬ Squarefree k)

private def simple (x : ℕ) :=
  (modelModuli x).filter Squarefree

private lemma rho_active {x k : ℕ} (h : ModelSize x)
    (hk : k ∈ modelModuli x) :
    rho k ≤ 8192 := by
  have hk0 : 0 < k :=
    (Nat.zero_le x).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1
  rw [rho_factorization_on_superset hk0.ne' k.primeFactors (Subset.refl _)]
  refine (prod_le_pow_card _ _ 2 ?_).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (active_card h hk)).trans
      (by decide))
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp' := (mem_Ioc.mp (mem_filter.mp (active_pool h hk hp)).1).1
  have h2 : 2 < p :=
    lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast h.pow)) hp'
  have hf : k.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff,Nat.support_factorization]
    exact hp
  rw [rho_prime_power_const hpr h2.ne' (Nat.pos_of_ne_zero hf)]
  exact rho_prime_le_two hpr

private lemma repeated_sum {x : ℕ} (h : ModelSize x) :
    (∑ k ∈ repeated x, charge x k) ≤
      1100000 * (2 / ((x : ℝ) ^ (9 / 100 : ℝ))) *
        (1 + 2 * Real.log x) := by
  have hex : ∀ k ∈ repeated x, ∃ p ∈ pool x, p ^ 2 ∣ k := by
    intro k hk
    obtain ⟨hm,hn⟩ := mem_filter.mp hk
    have hk0 : 0 < k :=
      (Nat.zero_le x).trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p,hp,hd⟩ := hn
    exact ⟨p,active_pool h hm (Nat.mem_primeFactors.mpr
      ⟨hp,dvd_trans (dvd_mul_right p p) hd,hk0.ne'⟩),by rwa [sq]⟩
  choose! P hP hd using hex
  let e := fun k => (P k, k / P k ^ 2)
  have he (k : ℕ) (hk : k ∈ repeated x) : (e k).1 ^ 2 * (e k).2 = k :=
    Nat.mul_div_cancel' (hd k hk)
  have hsub : (repeated x).image e ⊆ pool x ×ˢ Icc 1 (x ^ 2) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have ht := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hk).1).1
    refine mem_product.mpr ⟨hP k hk,
      mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans ht.2⟩⟩
    have hk0 : 0 < k := (Nat.zero_le x).trans_lt ht.1
    exact Nat.div_pos (Nat.le_of_dvd hk0 (hd k hk))
      (pow_pos (mem_filter.mp (hP k hk)).2.pos _)
  have hi : Set.InjOn e ↑(repeated x) := by
    intro i hi j hj hij
    exact (he i hi).symm.trans
      ((congrArg (fun z : ℕ × ℕ => z.1 ^ 2 * z.2) hij).trans (he j hj))
  have hx := zero_lt_one.trans h.gt
  have hpow := Real.rpow_pos_of_pos hx (9 / 100 : ℝ)
  have hp := finite_inverse_square_tail hpow (pool x)
    (fun p hp => (Nat.floor_lt hpow.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1)
  have hm : (∑ m ∈ Icc 1 (x ^ 2), (m : ℝ)⁻¹) ≤ 1 + 2 * Real.log x := by
    have hh := harmonic_le_one_add_log (x ^ 2)
    rw [Nat.cast_pow,Real.log_pow] at hh
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_ofNat] using hh
  calc
    _ ≤ ∑ z ∈ pool x ×ˢ Icc 1 (x ^ 2),
        1100000 * (1 / (z.1 : ℝ) ^ 2) * (z.2 : ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn e hi hsub
      · intro k hk
        have hk' := (mem_filter.mp hk).1
        have ht : β x k ≤ 2 := by
          have := (active_size h hk').2
          unfold d at this
          linarith
        have hr : (rho k : ℝ) ≤ 8192 := by exact_mod_cast rho_active h hk'
        have hw : β x k * (rho k : ℝ) * postWeight x k ≤ 1100000 := by
          refine (mul_le_mul (mul_le_mul ht hr (Nat.cast_nonneg _) (by norm_num))
            (active_weight h hk') (post_nn _ _) (by norm_num)).trans (by norm_num)
        have he' : ((e k).1 : ℝ) ^ 2 * ((e k).2 : ℝ) = (k : ℝ) := by
          exact_mod_cast he k hk
        change charge x k ≤
          1100000 * (1 / ((e k).1 : ℝ) ^ 2) * ((e k).2 : ℝ)⁻¹
        unfold charge w fourthPrimeWeight
        calc
          _ = β x k * (rho k : ℝ) * postWeight x k / k := by ring
          _ ≤ 1100000 / (k : ℝ) :=
            div_le_div_of_nonneg_right hw (Nat.cast_nonneg _)
          _ = _ := by
            rw [← he',div_mul_eq_div_div]
            ring
      · intro z _ _
        positivity
    _ = 1100000 * (∑ p ∈ pool x, 1 / (p : ℝ) ^ 2) *
          ∑ m ∈ Icc 1 (x ^ 2), (m : ℝ)⁻¹ := by
      rw [sum_product]
      simp_rw [← mul_sum, ← sum_mul]
      rw [← mul_sum]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hm
      (sum_nonneg (fun _ _ => by positivity)) (by positivity)

theorem repeated_model_negligible {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (∑ k ∈ repeated x, charge x k) ≤ ε := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim := isLittleO_log_rpow_atTop (show (0 : ℝ) < 9 / 100 by norm_num)
  filter_upwards [size_eventually,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually (hlim.def (show 0 < ε / 6600000 by positivity))] with x h hl hs
  change 1 ≤ Real.log (x : ℝ) at hl
  change ‖Real.log (x : ℝ)‖ ≤ ε / 6600000 * ‖(x : ℝ) ^ (9 / 100 : ℝ)‖ at hs
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans h.gt) (9 / 100 : ℝ)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.log_pos h.gt),
    abs_of_pos hp] at hs
  refine (repeated_sum h).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [hs,hl]

private def sliceSet (x : ℕ) (a : ℝ) :=
  (simple x).filter fun k =>
    a ∈ Set.Ico (β x k - 1 + d) (β x k - 1 + 2 * d)

private def slice (x : ℕ) (a : ℝ) :=
  ∑ k ∈ sliceSet x a, charge x k

private lemma slice_data {x k : ℕ} {a : ℝ} (hk : k ∈ sliceSet x a) :
    k ∈ modelModuli x ∧ Squarefree k ∧
      1 + a - d - d < β x k ∧ β x k ≤ 1 + a - d := by
  obtain ⟨hs,hl,hu⟩ := mem_filter.mp hk
  obtain ⟨hm,hq⟩ := mem_filter.mp hs
  exact ⟨hm,hq,by linarith only [hu],by linarith only [hl]⟩

private def medSet (x : ℕ) (a : ℝ) :=
  (pool x).filter fun p => 1 / 2 - 2 * a < β x p ∧ β x p ≤ a - d / 2

private def bigSet (x : ℕ) (a : ℝ) :=
  (pool x).filter fun p => 1 / 2 - a < β x p

private def lowPart (x : ℕ) (a : ℝ) (k : ℕ) :=
  k.primeFactors.filter fun p => β x p ≤ a

private def highPart (x : ℕ) (a : ℝ) (k : ℕ) :=
  k.primeFactors.filter fun p => ¬ β x p ≤ a

private def encodeFactors (x : ℕ) (a : ℝ) (k : ℕ) : Package :=
  ⟨(lowPart x a k).card,lowPart x a k,highPart x a k⟩

private lemma factor_split {k : ℕ} (hs : Squarefree k) (x : ℕ) (a : ℝ) :
    total (β x) (lowPart x a k) + total (β x) (highPart x a k) = β x k ∧
    mass w (lowPart x a k) * mass w (highPart x a k) = w k := by
  obtain ⟨he,hm⟩ := squarefree_data hs x
  unfold lowPart highPart total mass
  rw [sum_filter_add_sum_filter_not,prod_filter_mul_prod_filter_not]
  exact ⟨he,hm⟩

private lemma factors_inj {x : ℕ} {a : ℝ} :
    Set.InjOn (encodeFactors x a) ↑(sliceSet x a) := by
  intro k hk l hl he
  have hf (m : ℕ) (hm : m ∈ sliceSet x a) :
      (∏ p ∈ (encodeFactors x a m).2.1, p) *
        (∏ p ∈ (encodeFactors x a m).2.2, p) = m := by
    unfold encodeFactors lowPart highPart
    rw [prod_filter_mul_prod_filter_not,
      Nat.prod_primeFactors_of_squarefree (slice_data hm).2.1]
  exact (hf k hk).symm.trans (by rw [he,hf l hl])

private lemma slice_pass {x k j : ℕ} {a : ℝ} (h : ModelSize x)
    (ha : a ≤ 1 / 5) (hk : k ∈ sliceSet x a)
    (hj : j < modelBlockCount x) (hw : modelWindow x j k ≠ 0)
    (hp : modelPass x j k) :
    modelMarks x j k = lowPart x a k ∧
      lowPart x a k ⊆ medSet x a ∧ highPart x a k ⊆ bigSet x a := by
  obtain ⟨hkm,_,_,hu⟩ := slice_data hk
  have hx := zero_lt_one.trans h.gt
  have ht := (modelWindow_support (by exact_mod_cast hx) hj hw).1
  have hl := Real.log_lt_log (hx.trans_le (scale_bounds h.gt hj).1) ht
  have hA : modelA x j ≤ a - d / 2 := by
    have hh : Real.log (modelBlockScale x j) / Real.log x < β x k :=
      div_lt_div_of_pos_right hl (Real.log_pos h.gt)
    unfold modelA fixedEtaValue
    unfold d at hu ⊢
    linarith only [hu,hh]
  have he (p : ℕ) (hpf : p ∈ k.primeFactors) :
      β x p < modelA x j ↔ β x p ≤ a := by
    constructor
    · intro h'
      linarith only [h',hA,dpos]
    · intro h'
      exact (hp p hpf).2.resolve_right (by linarith only [hA,ha,h',dpos])
  refine ⟨?_,?_,?_⟩
  · apply filter_congr
    exact he
  · intro p hpf
    obtain ⟨ht',hpa⟩ := mem_filter.mp hpf
    refine mem_filter.mpr ⟨active_pool h hkm ht',?_,?_⟩
    · linarith only [(hp p ht').1,hA,dpos]
    · exact ((he p ht').mpr hpa).le.trans hA
  · intro p hpf
    obtain ⟨ht',hpa⟩ := mem_filter.mp hpf
    have hbig := (hp p ht').2.resolve_left (mt (he p ht').mp hpa)
    exact mem_filter.mpr ⟨active_pool h hkm ht',by linarith only [hbig,hA,dpos]⟩

private lemma slice_main {x : ℕ} (h : ModelSize x) {a : ℝ}
    (h0 : 0 ≤ a) (ha : a ≤ 1 / 5) :
    slice x a ≤ H * density a := by
  refine le_trans ?_ (cube_bound (M := medSet x a) (L := bigSet x a) h.primes
    (filter_subset _ _) (filter_subset _ _) h0 ha
    (fun _ hp => (mem_filter.mp hp).2) (fun _ hp => (mem_filter.mp hp).2))
  unfold slice
  apply sum_le_sum_of_injOn (encodeFactors x a) factors_inj
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hkm,hs,hl,hu⟩ := slice_data hk
    obtain ⟨j,hj,hw,hp⟩ := active_block hkm
    obtain ⟨_,hM,hL⟩ := slice_pass h ha hk hj hw hp
    have hcard : (lowPart x a k).card ≤ 13 :=
      (card_filter_le _ _).trans (active_card h hkm)
    have hh := (factor_split hs x a).1
    unfold encodeFactors cube
    refine mem_sigma.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hcard),
      mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hM,rfl⟩,
        in_band.mpr ⟨hL,?_,?_⟩⟩⟩ <;> linarith only [hh,hl,hu]
  · intro k hk
    have hs := (slice_data hk).2.1
    have hw : postWeight x k ≤ modelPolynomial (lowPart x a k).card := by
      apply post_bound (poly_nn _)
      intro j hj hw hp
      rw [(slice_pass h ha hk hj hw hp).1]
    refine (mul_le_mul_of_nonneg_left hw
      (mul_nonneg (h.primes.pos k) (w0 k))).trans ?_
    obtain ⟨hb,hf⟩ := factor_split hs x a
    dsimp only [packageCost,encodeFactors]
    rw [hb,← hf]
    exact le_of_eq (by ring)
  · intro z _ _
    exact mul_nonneg (poly_nn _) (mul_nonneg (mass0 w0 _)
      (mul_nonneg (add_nonneg (total0 h.primes.pos _) (total0 h.primes.pos _))
        (mass0 w0 _)))

private lemma pool_mass {x : ℕ} (h : ModelSize x) :
    (∑ T ∈ (pool x).powerset, mass w T) ≤ 27 := by
  have hb := h.primes.harmonic (pool x) (9 / 100) (13 / 10) (Subset.refl _)
    le_rfl (by norm_num) h.primes.range_mem
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < (13 / 10) / (9 / 100))
    (show (13 / 10 : ℝ) / (9 / 100) ≤ 2 ^ 4 by norm_num)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hu : (∑ p ∈ pool x, w p) ≤ 3 := by
    unfold err at hb
    linarith [log_two_lt_seven_tenths]
  unfold mass
  rw [← prod_one_add]
  refine (Real.prod_one_add_le_exp_sum _ w0).trans
    ((Real.exp_le_exp.mpr hu).trans ?_)
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  exact hh

private lemma short_band {x : ℕ} (h : ModelSize x) {δ η : ℝ}
    (hd : 0 ≤ δ) (he : 0 ≤ η) (cap : LogCap (pool x) (β x) η)
    (A : TSet) (v : ℝ)
    (ha : ∀ k ∈ A, k ∈ modelModuli x ∧ Squarefree k ∧
      v - δ < β x k ∧ β x k ≤ v) :
    (∑ k ∈ A, charge x k) ≤ 66 * ((δ + η) * 27) := by
  have hs (T : TSet) (ht : T ∈ A.image Nat.primeFactors) :
      T ⊆ pool x ∧ v - δ < total (β x) T ∧ total (β x) T ≤ v := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,hq,hl⟩ := ha k hk
    rw [(squarefree_data hq x).1]
    exact ⟨active_pool h hm,hl⟩
  have hm := log_mark_general h.primes hd cap (A.image Nat.primeFactors)
    (pool x).powerset v hs
    (fun T ht p _ => mem_powerset.mpr ((erase_subset p T).trans (hs T ht).1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left (pool_mass h) (add_nonneg hd he)))
    (by norm_num : (0 : ℝ) ≤ 66))
  rw [mul_sum]
  refine sum_le_sum_of_injOn Nat.primeFactors ?_ (Subset.refl _) ?_ ?_
  · intro k hk l hl heq
    rw [← Nat.prod_primeFactors_of_squarefree (ha k hk).2.1,heq,
      Nat.prod_primeFactors_of_squarefree (ha l hl).2.1]
  · intro k hk
    obtain ⟨hm',hq,_⟩ := ha k hk
    obtain ⟨ht,hf⟩ := squarefree_data hq x
    rw [ht,hf,mul_comm (66 : ℝ)]
    exact mul_le_mul_of_nonneg_left (active_weight h hm')
      (mul_nonneg (h.primes.pos _) (w0 _))
  · intro T _ _
    exact mul_nonneg (by norm_num)
      (mul_nonneg (total0 h.primes.pos _) (mass0 w0 _))

private lemma slice_edge {x : ℕ} (h : ModelSize x) (a : ℝ) :
    slice x a ≤ 66 * (H * 27) :=
  short_band h dpos.le (by norm_num [err] : 0 ≤ err) h.primes.logs
    (sliceSet x a) (1 + a - d) (fun _ hk => slice_data hk)

theorem model_last_edge {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (∑ k ∈ (modelModuli x).filter (fun (k : ℕ) => (x : ℝ) ^ (6 / 5 : ℝ) < (k : ℝ)),
        ((x : ℝ) * (rho k : ℝ) / k) * Real.log k * postWeight x k) ≤
          ε * innerBudget x := by
  let δ := ε / 8000
  have hd : 0 < δ := by unfold δ; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [size_eventually,cap_eventually hd,
    ht.eventually_ge_atTop (2 * Real.log modelRatio / δ),
    repeated_model_negligible (show 0 < ε / 2 by positivity)] with x h cap hl hr
  let K : Finset ℕ := (modelModuli x).filter (fun (k : ℕ) => (x : ℝ) ^ (6 / 5 : ℝ) < (k : ℝ))
  have hu (k : ℕ) (hk : k ∈ K.filter Squarefree) :
      k ∈ modelModuli x ∧ Squarefree k ∧
      6 / 5 + δ - δ < β x k ∧ β x k ≤ 6 / 5 + δ := by
    obtain ⟨hk',hq⟩ := mem_filter.mp hk
    obtain ⟨hm,hlo⟩ := mem_filter.mp hk'
    obtain ⟨j,hj,hw,_⟩ := active_block hm
    have xp := zero_lt_one.trans h.gt
    have xl := Real.log_pos h.gt
    obtain ⟨_,hb,hs⟩ := modelWindow_support (by exact_mod_cast xp) hj hw
    have xpos := Real.rpow_pos_of_pos xp (6 / 5 : ℝ)
    have h₁ := Real.log_lt_log xpos hlo
    have h₂ := Real.log_lt_log (xpos.trans hlo)
      (hb.trans (mul_lt_mul_of_pos_left hs (pow_pos ratio_pos 2)))
    rw [Real.log_rpow xp] at h₁
    rw [Real.log_mul (pow_pos ratio_pos 2).ne' xpos.ne',
      Real.log_pow,Real.log_rpow xp] at h₂
    norm_num only [Nat.cast_ofNat] at h₂
    change 2 * Real.log modelRatio / δ ≤ Real.log (x : ℝ) at hl
    exact ⟨hm,hq,(lt_div_iff₀ xl).mpr (by linarith only [h₁]),
      (div_le_iff₀ xl).mpr (by linarith only [h₂,(div_le_iff₀ hd).mp hl])⟩
  have h₁ := short_band h hd.le hd.le cap (K.filter Squarefree) (6 / 5 + δ) hu
  have h₂ : (∑ k ∈ K.filter (fun k => ¬ Squarefree k), charge x k) ≤
      ε / 2 := by
    refine le_trans ?_ hr
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => charge0 h k)
    intro k hk
    exact mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩
  have hh : (∑ k ∈ K, charge x k) ≤ ε := by
    rw [← sum_filter_add_sum_filter_not K Squarefree]
    dsimp only [δ] at h₁
    linarith only [h₁,h₂,he]
  have hB : 0 ≤ innerBudget x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_pos h.gt).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh hB)
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [charge_eq h k,mul_comm]

private def slab (x k : ℕ) :=
  (Set.Ico (β x k - 1 + d) (β x k - 1 + 2 * d)).indicator
    (fun _ => charge x k)

private lemma slab_integrable (x k : ℕ) :
    Integrable (slab x k) volume := by
  unfold slab
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := measure_Ico_lt_top.ne)

private lemma slice_eq (x : ℕ) :
    slice x = fun a => ∑ k ∈ simple x, slab x k a := by
  funext a
  simp only [slice,sliceSet,sum_filter,slab,Set.indicator]

private lemma slice_integrable (x : ℕ) (a b : ℝ) :
    IntervalIntegrable (slice x) volume a b := by
  rw [slice_eq]
  exact (integrable_finsetSum (simple x)
    (fun k _ => slab_integrable x k)).intervalIntegrable

private lemma slice_integral {x : ℕ} (h : ModelSize x) :
    (∫ a in (0 : ℝ)..(1 / 5 + 3 * d), slice x a) =
      d * ∑ k ∈ simple x, charge x k := by
  rw [slice_eq,intervalIntegral.integral_finsetSum
    (f := slab x) (fun k _ => (slab_integrable x k).intervalIntegrable),mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hl,hu⟩ := active_size h (mem_filter.mp hk).1
  have hsub : Set.Ico (β x k - 1 + d) (β x k - 1 + 2 * d) ⊆
      Set.Ioc 0 (1 / 5 + 3 * d) := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · unfold d at ha1; linarith
    · unfold d at ha2 hu ⊢; linarith
  unfold slab
  rw [intervalIntegral.integral_of_le (by linarith [dpos]),
    setIntegral_indicator measurableSet_Ico,Set.inter_eq_right.mpr hsub,
    setIntegral_const,Real.volume_real_Ico_of_le (by linarith [dpos]),
    smul_eq_mul]
  ring

private lemma simple_bound {x : ℕ} (h : ModelSize x) :
    (∑ k ∈ simple x, charge x k) ≤
      1 / 5 + 11126 / 100000 + 69 / 16000 + EmRational +
        1 / 10000 + 1 / 16000 := by
  have hm := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (slice_integrable x _ _) (density_int.const_mul H)
    (fun a ha => slice_main h ha.1 ha.2)
  rw [intervalIntegral.integral_const_mul] at hm
  have hb := hm.trans (mul_le_mul_of_nonneg_left density_bound Hpos.le)
  have he := intervalIntegral.integral_mono_on
    (show (1 / 5 : ℝ) ≤ 1 / 5 + 3 * d by linarith [dpos])
    (slice_integrable x _ _) (intervalIntegrable_const (c := 66 * (H * 27)))
    (fun a _ => slice_edge h a)
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  have hi := slice_integral h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (slice_integrable x 0 (1 / 5)) (slice_integrable x _ (1 / 5 + 3 * d))] at hi
  apply (mul_le_mul_iff_right₀ dpos).mp
  rw [← hi]
  refine (add_le_add hb he).trans ?_
  norm_num [EmRational,H,d,err]

private lemma budget_nn {x : ℕ} (hx : 1 < (x : ℝ)) :
    0 ≤ innerBudget x :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hx).le

private lemma model_tight :
    ∀ᶠ x : ℕ in atTop, M_model x ≤
      ((1 / 5 : ℝ) + 11126 / 100000 + 69 / 16000 + EmRational +
        1 / 10000 + 1 / 8000) * innerBudget x := by
  filter_upwards [size_eventually,
    repeated_model_negligible
      (show (0 : ℝ) < 1 / 16000 by norm_num)] with x h hr
  rw [model_normalized h,mul_comm (innerBudget x)]
  apply mul_le_mul_of_nonneg_right _ (budget_nn h.gt)
  have hs : (∑ k ∈ simple x, charge x k) +
      (∑ k ∈ repeated x, charge x k) =
      ∑ k ∈ modelModuli x, charge x k :=
    sum_filter_add_sum_filter_not _ Squarefree _
  linarith only [hs,simple_bound h,hr]

theorem model_mass_bound :
    ∀ᶠ x : ℕ in atTop, M_model x ≤
      ((1 / 5 : ℝ) + 11126 / 100000 + 69 / 16000 + EmRational +
        1 / 10000 + 1 / 2000) * innerBudget x := by
  filter_upwards [size_eventually,model_tight] with x h hm
  exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) (budget_nn h.gt))

private lemma inner_window_one {x p : ℕ} (h : ModelSize x)
    (hp : p ∈ innerPrimes x) (he : p ∉ firstModelPrimes x) :
    p ∈ modelModuli x ∧ postWeight x p = 1 := by
  obtain ⟨ho,h5⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp ho
  have hxp := (mem_Ioc.mp hi).1
  have hx := h.gt
  have hx0 := zero_lt_one.trans hx
  have hxp' : (x : ℝ) < p := by exact_mod_cast hxp
  have hβ : 1 < β x p :=
    (one_lt_div (Real.log_pos hx)).mpr (Real.log_lt_log hx0 hxp')
  have hl : modelRatio * x ≤ (p : ℝ) := by
    by_contra! hn
    exact he (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hxp,Nat.le_floor hn.le⟩,hpr⟩)
  have hu : (p : ℝ) ≤ (x : ℝ) ^ (6 / 5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hx0.le,
      show (6 / 5 : ℝ) * (↑(5 : ℕ) : ℝ) = ↑(6 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact_mod_cast h5
  have hut : p ≤ x ^ 2 := by
    have hh := hu.trans (Real.rpow_le_rpow_of_exponent_le hx.le
      (show (6 / 5 : ℝ) ≤ (↑(2 : ℕ) : ℝ) by norm_num))
    rw [Real.rpow_natCast] at hh
    exact_mod_cast hh
  have hw : postWeight x p = 1 := by
    refine Eq.trans ?_ (modelWindow_cover (by exact_mod_cast hx0) hl hu)
    unfold postWeight
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨_,ha,hb⟩ := scale_bounds hx (mem_range.mp hj)
    unfold fixedEtaValue at ha hb
    have hpass : modelPass x j p := by
      intro q hq
      rw [hpr.primeFactors,mem_singleton] at hq
      subst q
      exact ⟨by linarith,Or.inr (by linarith)⟩
    have hmarks : modelMarks x j p = ∅ := by
      simp [modelMarks,hpr.primeFactors]
      linarith [ha, hβ]
    rw [if_pos hpass,hmarks,card_empty]
    simp [modelPolynomial]
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hxp,hut⟩,by rw [hw]; norm_num⟩,hw⟩

private lemma raw_cover {x : ℕ} (h : ModelSize x) :
    innerRawMass x ≤
      (2 * Real.log 4 * modelRatio) * x + sievedRawMass x := by
  unfold innerRawMass
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ∈ firstModelPrimes x)]
  refine add_le_add (le_trans ?_ (model_first_edge x)) ?_
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
  · unfold sievedRawMass
    apply sum_le_sum_of_injOn id
    · exact Set.injOn_id _
    · rw [image_id]
      exact fun _ hp =>
        (inner_window_one h (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
    · intro p hp
      simp only [id_eq,
        (inner_window_one h (mem_filter.mp hp).1 (mem_filter.mp hp).2).2,
        mul_one,le_refl]
    · exact fun p _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_natCast_nonneg p)) (post_nn _ _)

theorem innerRawMass_of_sieve_transfer :
    ∀ᶠ x : ℕ in atTop,
      sievedRawMass x ≤ M_model x + (1 / 2000 : ℝ) * innerBudget x →
      innerRawMass x ≤
        ((1 / 5 : ℝ) + 3 / 25 - 1 / 4000) * innerBudget x := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [size_eventually,model_tight,
    ht.eventually_ge_atTop (10000 * (2 * Real.log 4 * modelRatio))]
      with x h hm hl
  intro hs
  change 10000 * (2 * Real.log 4 * modelRatio) ≤ Real.log (x : ℝ) at hl
  have he : (2 * Real.log 4 * modelRatio) * x ≤
      (1 / 10000 : ℝ) * innerBudget x := by
    unfold innerBudget
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) x)]
  have hgap : (1 / 5 : ℝ) + 11126 / 100000 + 69 / 16000 + EmRational +
      1 / 10000 + 1 / 8000 + 1 / 2000 + 1 / 10000 ≤
        1 / 5 + 3 / 25 - 1 / 4000 := by
    linarith only [pathB_total_with_margin_gap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hgap (budget_nn h.gt))
  linarith only [raw_cover h,he,hm,hs]

theorem innerLowSum_of_sieve_transfer
    (ht : ∀ᶠ x : ℕ in atTop,
      sievedRawMass x ≤ M_model x + (1 / 2000 : ℝ) * innerBudget x) :
    ∃ X : ℕ, ∀ x ≥ X, innerLowSum x ≤ (3 / 25 : ℝ) * innerBudget x := by
  obtain ⟨N,hN⟩ := innerLowSum_le_rawMass_sub_fifth (1 / 4000) (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [ht,innerRawMass_of_sieve_transfer,eventually_ge_atTop N]
    with x h hr hx
  linarith only [hN x hx,hr h]

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end

import Mathlib
import Conjectures.Collatz.InverseUniformGrowth.CPrimeCore

open scoped Classical
open Finset

namespace InverseUniformBridge
open Ternary.Shortcut

lemma shortcut_pruned_card_eq_countStar (k z : ℕ) :
    (Ternary.Shortcut.pruned k z).card = ApplegateLagarias.countStar k (z : ℤ) := by
  rw [ApplegateLagarias.countStar, ApplegateLagarias.step_eq,
      Ternary.IntegerTree.pruned_set, Set.ncard_coe_finset]
  exact (Ternary.IntegerTree.cast_count k z).2


lemma T_eq_iff (y z : ℕ) :
    T y = z ↔ y = 2 * z ∨ (z % 3 = 2 ∧ y = (2 * z - 1) / 3) := by
  unfold T
  by_cases hy : y % 2 = 0
  · rw [if_pos hy]
    constructor
    · intro h
      left
      omega
    · rintro (rfl | ⟨hz, rfl⟩)
      · omega
      · omega
  · rw [if_neg hy]
    constructor
    · intro h
      right
      constructor <;> omega
    · rintro (rfl | ⟨hz, rfl⟩)
      · omega
      · omega

lemma mem_pruned_shortcut {k t x : ℕ} :
    x ∈ pruned k t ↔ T^[k] x = t ∧ ¬ 3 ∣ x := by
  simp [pruned, mem_pre]

lemma pre_succ (k z : ℕ) :
    pre (k + 1) z = pre k (2 * z) ∪
      (if z % 3 = 2 then pre k ((2 * z - 1) / 3) else ∅) := by
  ext x
  rw [Finset.mem_union]
  have h : x ∈ pre (k + 1) z ↔
      x ∈ pre k (2 * z) ∨ (z % 3 = 2 ∧ x ∈ pre k ((2 * z - 1) / 3)) := by
    simp only [mem_pre, Function.iterate_succ_apply']
    exact T_eq_iff (T^[k] x) z
  rw [h]
  by_cases hz : z % 3 = 2
  · simp [hz]
  · simp [hz]

lemma pruned_succ (k z : ℕ) :
    pruned (k + 1) z = pruned k (2 * z) ∪
      (if z % 3 = 2 then pruned k ((2 * z - 1) / 3) else ∅) := by
  ext x
  rw [Finset.mem_union]
  have h : x ∈ pruned (k + 1) z ↔
      x ∈ pruned k (2 * z) ∨ (z % 3 = 2 ∧ x ∈ pruned k ((2 * z - 1) / 3)) := by
    simp only [mem_pruned_shortcut]
    rw [Function.iterate_succ_apply', T_eq_iff]
    constructor
    · rintro ⟨hT, hx⟩
      rcases hT with h | ⟨hz, h⟩
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨hz, h, hx⟩
    · rintro (⟨h, hx⟩ | ⟨hz, h, hx⟩)
      · exact ⟨Or.inl h, hx⟩
      · exact ⟨Or.inr ⟨hz, h⟩, hx⟩
  rw [h]
  by_cases hz : z % 3 = 2
  · simp [hz]
  · simp [hz]

lemma disjoint_pre {k a b : ℕ} (h : a ≠ b) : Disjoint (pre k a) (pre k b) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_pre] at hx hy
  exact h (hx.symm.trans hy)

lemma disjoint_pruned {k a b : ℕ} (h : a ≠ b) : Disjoint (pruned k a) (pruned k b) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_pruned_shortcut] at hx hy
  exact h (hx.1.symm.trans hy.1)

lemma card_pre_succ (k z : ℕ) :
    (pre (k + 1) z).card =
      (pre k (2 * z)).card +
        (if z % 3 = 2 then (pre k ((2 * z - 1) / 3)).card else 0) := by
  rw [pre_succ]
  by_cases hz : z % 3 = 2
  · rw [if_pos hz, if_pos hz]
    have hne : 2 * z ≠ (2 * z - 1) / 3 := by omega
    rw [Finset.card_union_of_disjoint (disjoint_pre hne)]
  · rw [if_neg hz, if_neg hz, Finset.union_empty]
    simp

lemma card_pruned_succ (k z : ℕ) :
    (pruned (k + 1) z).card =
      (pruned k (2 * z)).card +
        (if z % 3 = 2 then (pruned k ((2 * z - 1) / 3)).card else 0) := by
  rw [pruned_succ]
  by_cases hz : z % 3 = 2
  · rw [if_pos hz, if_pos hz]
    have hne : 2 * z ≠ (2 * z - 1) / 3 := by omega
    rw [Finset.card_union_of_disjoint (disjoint_pruned hne)]
  · rw [if_neg hz, if_neg hz, Finset.union_empty]
    simp

lemma pre_zero (z : ℕ) : pre 0 z = {z} := by
  ext x
  rw [mem_pre, Finset.mem_singleton]
  simp

lemma pruned_zero (z : ℕ) (hz : z % 3 ≠ 0) : pruned 0 z = {z} := by
  ext x
  rw [mem_pruned_shortcut, Finset.mem_singleton]
  simp only [Function.iterate_zero_apply]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    subst h
    refine ⟨rfl, ?_⟩
    intro h3
    exact hz (Nat.mod_eq_zero_of_dvd h3)

lemma pre_card_le (k : ℕ) :
    ∀ z : ℕ, 0 < z → z % 3 ≠ 0 →
      (pre k z).card ≤ (pruned k z).card + ∑ j ∈ Finset.range k, (pruned j z).card := by
  induction k with
  | zero =>
    intro z hzpos hz3
    simp [pre_zero, pruned_zero z hz3]
  | succ k ih =>
    intro z hzpos hz3
    have hzmod : z % 3 = 1 ∨ z % 3 = 2 := by omega
    have h2zpos : 0 < 2 * z := by omega
    have h2z3 : (2 * z) % 3 ≠ 0 := by omega
    have h0 : (pruned 0 z).card = 1 := by
      rw [pruned_zero z hz3]
      simp
    have hsum_range :
        (∑ j ∈ Finset.range (k + 1), (pruned j z).card) =
          (pruned 0 z).card + ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by
      rw [Finset.sum_range_succ']
      omega
    rcases hzmod with h1 | h2
    · have hpre : (pre (k + 1) z).card = (pre k (2 * z)).card := by
        rw [card_pre_succ, if_neg (by omega : ¬ z % 3 = 2)]
        simp
      have hpr : (pruned (k + 1) z).card = (pruned k (2 * z)).card := by
        rw [card_pruned_succ, if_neg (by omega : ¬ z % 3 = 2)]
        simp
      have hsum :
          (∑ j ∈ Finset.range k, (pruned j (2 * z)).card) =
            ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by
        apply Finset.sum_congr rfl
        intro j hj
        have hstep := card_pruned_succ j z
        rw [if_neg (by omega : ¬ z % 3 = 2), add_zero] at hstep
        exact hstep.symm
      have hih := ih (2 * z) h2zpos h2z3
      calc
        (pre (k + 1) z).card = (pre k (2 * z)).card := hpre
        _ ≤ (pruned k (2 * z)).card +
              ∑ j ∈ Finset.range k, (pruned j (2 * z)).card := hih
        _ = (pruned k (2 * z)).card +
              ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by rw [hsum]
        _ = (pruned (k + 1) z).card +
              ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by rw [← hpr]
        _ ≤ (pruned (k + 1) z).card +
              ∑ j ∈ Finset.range (k + 1), (pruned j z).card := by
            rw [hsum_range, h0]
            omega
    · by_cases hdead : ((2 * z - 1) / 3) % 3 = 0
      · have hwdiv : 3 ∣ (2 * z - 1) / 3 := Nat.dvd_of_mod_eq_zero hdead
        have hprew : (pre k ((2 * z - 1) / 3)).card = 1 := by
          rw [pre_of_three_dvd k hwdiv]
          simp
        have hprw : (pruned k ((2 * z - 1) / 3)).card = 0 := by
          rw [pruned_of_three_dvd k hwdiv]
          simp
        have hpre : (pre (k + 1) z).card =
            (pre k (2 * z)).card + (pre k ((2 * z - 1) / 3)).card := by
          rw [card_pre_succ, if_pos h2]
        have hpr : (pruned (k + 1) z).card = (pruned k (2 * z)).card := by
          rw [card_pruned_succ, if_pos h2, hprw, add_zero]
        have hsum :
            (∑ j ∈ Finset.range k, (pruned j (2 * z)).card) =
              ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by
          apply Finset.sum_congr rfl
          intro j hj
          have hstep := card_pruned_succ j z
          rw [if_pos h2] at hstep
          have hwj : (pruned j ((2 * z - 1) / 3)).card = 0 := by
            rw [pruned_of_three_dvd j hwdiv]
            simp
          rw [hwj, add_zero] at hstep
          exact hstep.symm
        have hih := ih (2 * z) h2zpos h2z3
        calc
          (pre (k + 1) z).card =
              (pre k (2 * z)).card + (pre k ((2 * z - 1) / 3)).card := hpre
          _ = (pre k (2 * z)).card + 1 := by rw [hprew]
          _ ≤ ((pruned k (2 * z)).card +
                ∑ j ∈ Finset.range k, (pruned j (2 * z)).card) + 1 := by
              omega
          _ = ((pruned k (2 * z)).card +
                ∑ j ∈ Finset.range k, (pruned (j + 1) z).card) + 1 := by rw [hsum]
          _ = ((pruned (k + 1) z).card +
                ∑ j ∈ Finset.range k, (pruned (j + 1) z).card) + 1 := by rw [← hpr]
          _ ≤ (pruned (k + 1) z).card +
                ∑ j ∈ Finset.range (k + 1), (pruned j z).card := by
              rw [hsum_range, h0]
              omega
      · have hwpos : 0 < (2 * z - 1) / 3 := by omega
        have hw3 : ((2 * z - 1) / 3) % 3 ≠ 0 := hdead
        have hpre : (pre (k + 1) z).card =
            (pre k (2 * z)).card + (pre k ((2 * z - 1) / 3)).card := by
          rw [card_pre_succ, if_pos h2]
        have hpr : (pruned (k + 1) z).card =
            (pruned k (2 * z)).card + (pruned k ((2 * z - 1) / 3)).card := by
          rw [card_pruned_succ, if_pos h2]
        have hsum :
            (∑ j ∈ Finset.range k, (pruned j (2 * z)).card) +
              (∑ j ∈ Finset.range k, (pruned j ((2 * z - 1) / 3)).card) =
              ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hstep := card_pruned_succ j z
          rw [if_pos h2] at hstep
          exact hstep.symm
        have hih2 := ih (2 * z) h2zpos h2z3
        have hihw := ih ((2 * z - 1) / 3) hwpos hw3
        calc
          (pre (k + 1) z).card =
              (pre k (2 * z)).card + (pre k ((2 * z - 1) / 3)).card := hpre
          _ ≤ ((pruned k (2 * z)).card +
                ∑ j ∈ Finset.range k, (pruned j (2 * z)).card) +
              ((pruned k ((2 * z - 1) / 3)).card +
                ∑ j ∈ Finset.range k, (pruned j ((2 * z - 1) / 3)).card) :=
              Nat.add_le_add hih2 hihw
          _ = ((pruned k (2 * z)).card +
                (pruned k ((2 * z - 1) / 3)).card) +
              ((∑ j ∈ Finset.range k, (pruned j (2 * z)).card) +
                ∑ j ∈ Finset.range k, (pruned j ((2 * z - 1) / 3)).card) := by
              omega
          _ = (pruned (k + 1) z).card +
                ∑ j ∈ Finset.range k, (pruned (j + 1) z).card := by
              rw [← hpr, hsum]
          _ ≤ (pruned (k + 1) z).card +
                ∑ j ∈ Finset.range (k + 1), (pruned j z).card := by
              rw [hsum_range, h0]
              omega



lemma geom_sum_four_thirds (k : ℕ) :
    (∑ j ∈ Finset.range k, (4 / 3 : ℝ) ^ j) =
      3 * ((4 / 3 : ℝ) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma sum_pruned_le (c0 C0 : ℝ) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hbound : ∀ k z : ℕ, z % 3 ≠ 0 →
      c0 * (4 / 3 : ℝ) ^ k ≤ ((pruned k z).card : ℝ) ∧
      ((pruned k z).card : ℝ) ≤ C0 * (4 / 3 : ℝ) ^ k)
    (k z : ℕ) (hz : z % 3 ≠ 0) :
    (∑ j ∈ Finset.range k, ((pruned j z).card : ℝ)) ≤
      3 * C0 * (4 / 3 : ℝ) ^ k := by
  calc
    (∑ j ∈ Finset.range k, ((pruned j z).card : ℝ)) ≤
        ∑ j ∈ Finset.range k, C0 * (4 / 3 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hbound j z hz).2
    _ = C0 * (∑ j ∈ Finset.range k, (4 / 3 : ℝ) ^ j) := by
      rw [← Finset.mul_sum]
    _ = C0 * (3 * ((4 / 3 : ℝ) ^ k - 1)) := by
      rw [geom_sum_four_thirds]
    _ ≤ 3 * C0 * (4 / 3 : ℝ) ^ k := by
      have hpow : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)
      have hC : 0 ≤ C0 := hC0.le
      nlinarith

lemma pre_bounds (c0 C0 : ℝ) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hbound : ∀ k z : ℕ, z % 3 ≠ 0 →
      c0 * (4 / 3 : ℝ) ^ k ≤ ((pruned k z).card : ℝ) ∧
      ((pruned k z).card : ℝ) ≤ C0 * (4 / 3 : ℝ) ^ k)
    (k z : ℕ) (hz : z % 3 ≠ 0) :
    c0 * (4 / 3 : ℝ) ^ k ≤ ((pre k z).card : ℝ) ∧
      ((pre k z).card : ℝ) ≤ 4 * C0 * (4 / 3 : ℝ) ^ k := by
  have hzpos : 0 < z := by omega
  have hle := pre_card_le k z hzpos hz
  have hpr := hbound k z hz
  have hsum_le := sum_pruned_le c0 C0 hc0 hC0 hbound k z hz
  constructor
  · have hsub : (pruned k z).card ≤ (pre k z).card := pruned_le_full k z
    calc
      c0 * (4 / 3 : ℝ) ^ k ≤ ((pruned k z).card : ℝ) := hpr.1
      _ ≤ ((pre k z).card : ℝ) := by exact_mod_cast hsub
  · calc
      ((pre k z).card : ℝ) ≤
          ((pruned k z).card : ℝ) +
            (∑ j ∈ Finset.range k, ((pruned j z).card : ℝ)) := by
        exact_mod_cast hle
      _ ≤ C0 * (4 / 3 : ℝ) ^ k + 3 * C0 * (4 / 3 : ℝ) ^ k := by
        exact add_le_add hpr.2 hsum_le
      _ = 4 * C0 * (4 / 3 : ℝ) ^ k := by ring

def targetN (n z : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => T^[n] x = z)).card

lemma targetN_eq_pre (n z : ℕ) (hz : 0 < z) :
    targetN n z = (pre n z).card := by
  unfold targetN
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_Icc, mem_pre]
  constructor
  · rintro ⟨_, hT⟩
    exact hT
  · intro hT
    have hxpre : x ∈ pre n z := mem_pre.mpr hT
    have hxpos : 0 < x := pre_pos hz hxpre
    have hxle : x ≤ 2 ^ n * z := by
      have hxmem := (Finset.mem_filter.mp hxpre).1
      simp only [Finset.mem_range] at hxmem
      omega
    exact ⟨⟨hxpos, hxle⟩, hT⟩

theorem bridge_main (c0 C0 : ℝ) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hbound : ∀ k z : ℕ, z % 3 ≠ 0 →
      c0 * (4 / 3 : ℝ) ^ k ≤ ((pruned k z).card : ℝ) ∧
      ((pruned k z).card : ℝ) ≤ C0 * (4 / 3 : ℝ) ^ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n z : ℕ, z % 3 ≠ 0 →
      4 ^ n ≤ C * 3 ^ n * targetN n z ∧
      3 ^ n * targetN n z ≤ C * 4 ^ n := by
  have hc0inv : 0 < 1 / c0 := by positivity
  have h4C0 : 0 < 4 * C0 := by positivity
  obtain ⟨Cnat, hCnat⟩ := exists_nat_gt (max (1 / c0) (4 * C0))
  have hmax : 0 < max (1 / c0) (4 * C0) := lt_of_lt_of_le hc0inv (le_max_left _ _)
  have hCnat0 : (0 : ℝ) < (Cnat : ℝ) := lt_trans hmax hCnat
  have hCnat_pos : 0 < Cnat := by exact_mod_cast hCnat0
  refine ⟨Cnat, hCnat_pos, ?_⟩
  intro n z hz
  have hzpos : 0 < z := by omega
  have hb := pre_bounds c0 C0 hc0 hC0 hbound n z hz
  have hN : targetN n z = (pre n z).card := targetN_eq_pre n z hzpos
  have hnlo : c0 * (4 / 3 : ℝ) ^ n ≤ (targetN n z : ℝ) := by
    rw [hN]
    exact hb.1
  have hnup : (targetN n z : ℝ) ≤ 4 * C0 * (4 / 3 : ℝ) ^ n := by
    rw [hN]
    exact hb.2
  have hCinf : 1 / c0 ≤ (Cnat : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hCnat)
  have hC4 : 4 * C0 ≤ (Cnat : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_right _ _) hCnat)
  have hpow3_nonneg : 0 ≤ (3 : ℝ) ^ n := by positivity
  have hNnonneg : 0 ≤ (targetN n z : ℝ) := by positivity
  have hlower_real :
      (4 : ℝ) ^ n ≤ (Cnat : ℝ) * (3 : ℝ) ^ n * (targetN n z : ℝ) := by
    have h1 : (4 / 3 : ℝ) ^ n ≤ (targetN n z : ℝ) / c0 := by
      rw [le_div_iff₀ hc0]
      nlinarith [hnlo]
    have h2 : (targetN n z : ℝ) / c0 = (1 / c0) * (targetN n z : ℝ) := by ring
    have h3 : (1 / c0) * (targetN n z : ℝ) ≤ (Cnat : ℝ) * (targetN n z : ℝ) :=
      mul_le_mul_of_nonneg_right hCinf hNnonneg
    have h4 : (4 / 3 : ℝ) ^ n ≤ (Cnat : ℝ) * (targetN n z : ℝ) := by
      linarith
    calc
      (4 : ℝ) ^ n = (4 / 3 : ℝ) ^ n * (3 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      _ ≤ ((Cnat : ℝ) * (targetN n z : ℝ)) * (3 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right h4 hpow3_nonneg
      _ = (Cnat : ℝ) * (3 : ℝ) ^ n * (targetN n z : ℝ) := by ring
  have hupper_real :
      (3 : ℝ) ^ n * (targetN n z : ℝ) ≤ (Cnat : ℝ) * (4 : ℝ) ^ n := by
    have h34 : (3 : ℝ) ^ n * (4 / 3 : ℝ) ^ n = (4 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    calc
      (3 : ℝ) ^ n * (targetN n z : ℝ) ≤
          (3 : ℝ) ^ n * (4 * C0 * (4 / 3 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hnup hpow3_nonneg
      _ = (4 * C0) * ((3 : ℝ) ^ n * (4 / 3 : ℝ) ^ n) := by ring
      _ = (4 * C0) * (4 : ℝ) ^ n := by rw [h34]
      _ ≤ (Cnat : ℝ) * (4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hC4 (by positivity)
  constructor
  · exact_mod_cast hlower_real
  · exact_mod_cast hupper_real



end InverseUniformBridge

theorem Conjectures.Collatz.InverseUniformGrowth : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let N : ℕ → ℕ → ℕ := fun n z =>
      ((Finset.Icc 1 (2^n * z)).filter (fun x => T^[n] x = z)).card;
    ∃ C : ℕ, 0 < C ∧ ∀ n z : ℕ, z % 3 ≠ 0 →
      4^n ≤ C * 3^n * N n z ∧ 3^n * N n z ≤ C * 4^n)) := by
  classical
  obtain ⟨c0, C0, hc0, hC0, hcountStar⟩ := ApplegateLagarias.countStar_bounds
  have hbound : ∀ k z : ℕ, z % 3 ≠ 0 →
      c0 * (4 / 3 : ℝ) ^ k ≤ ((Ternary.Shortcut.pruned k z).card : ℝ) ∧
      ((Ternary.Shortcut.pruned k z).card : ℝ) ≤ C0 * (4 / 3 : ℝ) ^ k := by
    intro k z hz
    have hzI : ¬ (3 : ℤ) ∣ (z : ℤ) := by
      intro h
      exact hz (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h))
    have hk := hcountStar k (z : ℤ) hzI
    have heq := InverseUniformBridge.shortcut_pruned_card_eq_countStar k z
    rw [← heq] at hk
    exact hk
  exact InverseUniformBridge.bridge_main c0 C0 hc0 hC0 hbound

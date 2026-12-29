import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.TraceLimit
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PrimitiveMat
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.MissingGap
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PathCounts
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreCount

noncomputable section
open scoped Classical
open Filter
namespace ACG

private theorem tiny_cast_limit {R : ℝ} {f : ℕ → ℕ} (hf : Tiny R f) :
    Tendsto (fun n : ℕ => (f n : ℝ) / R ^ n) atTop (nhds 0) := by
  obtain ⟨t, ht, htR, C, _, hc⟩ := hf
  have hR := ht.trans htR
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht.le hR.le)
    ((div_lt_one hR).mpr htR)
  have hlim := hp.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (pow_pos hR n).le) ?_ hlim
  intro n
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc n) (pow_pos hR n).le

private theorem periodic_ratio_bound {a n : ℕ} {R x y : ℝ} (hR : 0 < R) (ha : a ≤ 248)
    (h : |x - y| ≤ (n : ℝ) * n * (a : ℝ) ^ (n / 2)) :
    |x / R ^ n - y / R ^ n| ≤ (n : ℝ) ^ 2 * (16 / R) ^ n := by
  have ha' : (a : ℝ) ≤ 16 ^ 2 := by
    have : (a : ℝ) ≤ 248 := by exact_mod_cast ha
    linarith
  have hp : (a : ℝ) ^ (n / 2) ≤ 16 ^ n := by
    calc
      _ ≤ ((16 : ℝ) ^ 2) ^ (n / 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) ha' _
      _ = 16 ^ (2 * (n / 2)) := (pow_mul _ _ _).symm
      _ ≤ 16 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hR _), div_pow, ← mul_div_assoc, pow_two]
  exact div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left hp (by positivity))) (pow_pos hR _).le

theorem core_trace_limit (K : Type) [Field K] [CharZero K]
    {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop} {S : Finset A}
    (hg : GrowthData N S) {R : ℝ} (hR : 40 ≤ R) {u : ↥S → ℝ}
    (hu : ∀ i, 0 < u i) (he : (matN N S).mulVec u = R • u) (hme : Tiny R (missN N S)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Module.finrank K (CoreTrace K N S n) : ℝ) / R ^ n)
      atTop (nhds 1) := by
  have hR0 : 0 < R := by linarith
  have : Nonempty ↥S :=
    (Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hg.2.2.2.1)).to_subtype
  have hnum : Tendsto (fun n : ℕ => (numC N S n : ℝ) / R ^ n) atTop (nhds 1) := by
    refine (trace_limit _ (mat_nonneg N S) (mat_primitive hg) hR0 hu he).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [numC_eq N S hn]
  have hcore : Tendsto (fun n : ℕ => (coreC N S n : ℝ) / R ^ n) atTop (nhds 1) := by
    have hlo := hnum.sub (tiny_cast_limit hme)
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hnum ?_ ?_
    · intro n
      have hgap : (numC N S n : ℝ) ≤ (coreC N S n : ℝ) + missN N S n := by
        exact_mod_cast (closed_gap N S n).2
      simp only [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hgap) (pow_pos hR0 _).le
    · intro n
      apply div_le_div_of_nonneg_right _ (pow_pos hR0 n).le
      exact_mod_cast (closed_gap N S n).1
  have hper := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hR0.le) ((div_lt_one hR0).mpr (by linarith))
  have hlo := hcore.sub hper
  have hhi := hcore.add hper
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hevt : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) * (Module.finrank K (CoreTrace K N S n) : ℝ) / R ^ n -
        (coreC N S n : ℝ) / R ^ n| ≤ (n : ℝ) ^ 2 * (16 / R) ^ n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact periodic_ratio_bound hR0 hg.2.2.2.2.2.1 (core_count K hg.1 hg.2.1 hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hevt] with n hn
    exact sub_le_comm.mp (abs_sub_le_iff.mp hn).2
  · filter_upwards [hevt] with n hn
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hn).1

end ACG

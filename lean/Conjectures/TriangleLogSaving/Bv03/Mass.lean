import Conjectures.TriangleLogSaving.Bv03.Base

open Finset
noncomputable section
namespace BG3

private theorem mass_log {v y : ℝ} {n : ℕ} (hy : |y| ≤ |v| + n) :
    Real.log (2 + |y|) ≤ ((n : ℝ) + 1) * Real.log (T v) := by
  have ht : 2 ≤ T v := le_add_of_nonneg_right (abs_nonneg v)
  have hp : ∀ k : ℕ, T v + k ≤ T v ^ (k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      push_cast
      nlinarith [show 0 ≤ (k : ℝ) by positivity]
  have h := Real.log_le_log (show 0 < 2 + |y| by positivity)
    (show 2 + |y| ≤ T v ^ (n+1) from le_trans (by unfold T; linarith) (hp n))
  simpa [Real.log_pow] using h

private theorem mass_shell {r : ℕ} {l : Fin r → ℕ} {m : Fin r → ℝ → ℕ} {A : ℝ}
    (hl : ∀ i, 0 < l i) (ha : 1 ≤ A) (hm : mass l m A) {v x : ℝ} (hx : |x| ≤ |v|)
    (n : ℕ) (U : Finset ℝ) (hu : ∀ u ∈ U, ⌊|u - x|⌋₊ = n) :
    (∑ i, ∑ u ∈ U, (m i u : ℝ)) ≤ 2 * (A * (((n : ℝ) + 1) * Real.log (T v))) := by
  have side (y : ℝ) (hy : |y| ≤ |v| + n) (V : Finset ℝ)
      (hv : ∀ u ∈ V, |u-y| ≤ 1) :
      (∑ i, ∑ u ∈ V, (m i u : ℝ)) ≤ A * (((n : ℝ) + 1) * Real.log (T v)) := by
    refine le_trans ?_ ((hm y V hv).trans (mul_le_mul_of_nonneg_left (mass_log hy) (by linarith)))
    refine sum_le_sum fun i _ => sum_le_sum fun u _ => le_mul_of_one_le_left
      (by positivity) ?_
    exact_mod_cast (show 1 ≤ l i from hl i)
  have band (u : ℝ) (h : u ∈ U) : (n : ℝ) ≤ |u-x| ∧ |u-x| < (n : ℝ) + 1 := by
    rw [← hu u h]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  rw [two_mul]
  have split : (∑ i, ∑ u ∈ U, (m i u : ℝ)) =
      (∑ i, ∑ u ∈ U with x ≤ u, (m i u : ℝ)) +
      (∑ i, ∑ u ∈ U with ¬ x ≤ u, (m i u : ℝ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_filter_add_sum_filter_not U (fun u => x ≤ u)
      (fun u => (m i u : ℝ))).symm
  rw [split]
  refine add_le_add (side (x+n) ?_ _ ?_) (side (x-n) ?_ _ ?_)
  · exact (abs_add_le _ _).trans (add_le_add hx (by simp))
  · intro u h
    obtain ⟨hu', hs⟩ := mem_filter.mp h
    have hb := band u hu'
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hb
    rw [abs_le]
    constructor <;> linarith
  · exact (abs_sub _ _).trans (add_le_add hx (by simp))
  · intro u h
    obtain ⟨hu', hs⟩ := mem_filter.mp h
    have hb := band u hu'
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hs))] at hb
    rw [abs_le]
    constructor <;> linarith

private def massWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^2

private theorem massWeight_sum : Summable massWeight := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  unfold massWeight
  simpa using (summable_nat_add_iff 1).mpr h

private theorem mass_tail {r : ℕ} {l : Fin r → ℕ} {m : Fin r → ℝ → ℕ} {A : ℝ}
    (hl : ∀ i, 0 < l i) (ha : 1 ≤ A) (hm : mass l m A) {v x : ℝ} (hx : |x| ≤ |v|)
    (U : Finset ℝ) :
    (∑ i, ∑ u ∈ U, (m i u : ℝ) * tail (u-x)) ≤
      (∑' n, massWeight n) * (2 * (A * Real.log (T v))) := by
  let f (u : ℝ) := ⌊|u-x|⌋₊
  let V (n : ℕ) := U.filter (fun u => f u = n)
  have part (i : Fin r) :
      (∑ u ∈ U, (m i u : ℝ) * tail (u-x)) =
      ∑ n ∈ U.image f, ∑ u ∈ V n, (m i u : ℝ) * tail (u-x) :=
    (sum_fiberwise_of_maps_to (g := f) (t := U.image f)
      (fun u h => mem_image_of_mem f h) (fun u => (m i u : ℝ) * tail (u-x))).symm
  simp_rw [part]
  rw [sum_comm]
  have hlog : 0 ≤ Real.log (T v) :=
    Real.log_nonneg (by unfold T; linarith [abs_nonneg v])
  have ha' : 0 < A := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (massWeight_sum.sum_le_tsum (U.image f) (fun n _ => by unfold massWeight; positivity))
    (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n _ => ?_
  have hn (u : ℝ) (hu : u ∈ V n) : ⌊|u-x|⌋₊ = n := (mem_filter.mp hu).2
  calc
    _ ≤ (∑ i, ∑ u ∈ V n, (m i u : ℝ)) * (1 / ((n : ℝ) + 1)^3) := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have he := Nat.floor_le (abs_nonneg (u-x))
      rw [hn u hu] at he
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    _ ≤ 2 * (A * (((n : ℝ) + 1) * Real.log (T v))) * (1 / ((n : ℝ) + 1)^3) :=
      mul_le_mul_of_nonneg_right (mass_shell hl ha hm hx n (V n) hn) (by positivity)
    _ = massWeight n * (2 * (A * Real.log (T v))) := by
      unfold massWeight
      field_simp

theorem shape_sum :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℕ} (l : Fin r → ℕ) (m : Fin r → ℝ → ℕ) (A : ℝ),
      (∀ i, 0 < l i) → 1 ≤ A → mass l m A → ∀ (v : ℝ) (U : Finset ℝ),
      (∑ i, ∑ u ∈ U, (m i u:ℝ) * shape v u) ≤ K * (A * Real.log (T v)) := by
  have hp : 0 < ∑' n, massWeight n :=
    massWeight_sum.tsum_pos (fun n => by unfold massWeight; positivity) 0
      (by unfold massWeight; positivity)
  refine ⟨6 * (∑' n, massWeight n), by positivity, ?_⟩
  intro r l m A hl ha hm v U
  have hz := mass_tail hl ha hm (x := 0) (v := v) (by simp) U
  have hv := mass_tail hl ha hm (x := v) (v := v) le_rfl U
  have hw := mass_tail hl ha hm (x := -v) (v := v) (by simp) U
  simp only [sub_zero] at hz
  simp only [sub_neg_eq_add] at hw
  simp only [shape, mul_add, sum_add_distrib]
  exact (add_le_add (add_le_add hz hv) hw).trans_eq (by ring)

end BG3

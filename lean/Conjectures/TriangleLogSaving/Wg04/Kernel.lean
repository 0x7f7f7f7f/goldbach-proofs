import Mathlib

namespace Wg04Proof

open scoped Classical Topology
open Finset MeasureTheory Set Filter

noncomputable section

/-! ### Section 1: Elementary bounds, Lorentz kernel W, and positive-definite integral -/

lemma pow_five_le_two_pow (n : ℕ) (hn : 30 ≤ n) : (n : ℝ) ^ 5 ≤ (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k : ℝ) + 1) ^ 5 ≤ 2 * (k : ℝ) ^ 5 := by
      have h1 : (k : ℝ) + 1 ≤ (31 / 30 : ℝ) * (k : ℝ) := by linarith
      have h2 : ((k : ℝ) + 1) ^ 5 ≤ ((31 / 30 : ℝ) * (k : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1 5
      rw [mul_pow] at h2
      have h3 : (31 / 30 : ℝ) ^ 5 ≤ 2 := by norm_num
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)) 5]
    rw [Nat.cast_succ, pow_succ' (2 : ℝ) k]
    linarith

lemma harmonic_two_pow (n : ℕ) :
    ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ n), (1 : ℝ) / (d : ℝ) ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc 1 (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) ≤ 1 := by
      calc ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ)
          ≤ ∑ _d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro d hd
            simp only [Finset.mem_Icc] at hd
            have hle : ((2 ^ k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ^ k ≤ d)
            exact one_div_le_one_div_of_le (by positivity) hle
        _ = ((Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
              rw [Nat.card_Icc]
              have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
              omega
            rw [hcard]
            have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
            field_simp [hpos.ne']
    rw [Nat.cast_succ]
    linarith

lemma inv_one_add_sq_sum (N : ℕ) :
    ∑ d ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (1 + (d : ℝ) ^ 2) ≤ 3 / 2 := by
  cases N with
  | zero => norm_num
  | succ M =>
    have hsplit : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (M + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have htail : ∑ d ∈ Finset.Icc 2 (M + 1), (1 : ℝ) / (1 + (d : ℝ) ^ 2) ≤ 1 := by
      have hterm : ∀ d ∈ Finset.Icc 2 (M + 1),
          (1 : ℝ) / (1 + (d : ℝ) ^ 2) ≤ (1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ) := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd2 : 2 ≤ d := hd.1
        have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [hdm1]
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          linarith
        have hdiff : (1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
          field_simp [hdm1_pos.ne', hd_pos.ne']
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
      calc ∑ d ∈ Finset.Icc 2 (M + 1), (1 : ℝ) / (1 + (d : ℝ) ^ 2)
          ≤ ∑ d ∈ Finset.Icc 2 (M + 1), ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum hterm
        _ ≤ 1 := by
            clear hterm
            induction M with
            | zero => simp
            | succ K ihK =>
              have hs : Finset.Icc 2 (K + 1 + 1) = insert (K + 2) (Finset.Icc 2 (K + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hn : K + 2 ∉ Finset.Icc 2 (K + 1) := by simp
              have htelesc : ∀ m : ℕ,
                  ∑ d ∈ Finset.Icc 2 (m + 1), ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) =
                    1 - 1 / ((m + 1 : ℕ) : ℝ) := by
                intro m
                induction m with
                | zero => simp
                | succ r ihr =>
                  have hs' : Finset.Icc 2 (r + 1 + 1) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  have hn' : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp
                  rw [hs', Finset.sum_insert hn', ihr]
                  have : r + 2 - 1 = r + 1 := by omega
                  rw [this]
                  ring
              rw [htelesc (K + 1)]
              have : (0 : ℝ) ≤ 1 / ((K + 1 + 1 : ℕ) : ℝ) := by positivity
              linarith
    have h1 : (1 : ℝ) / (1 + ((1 : ℕ) : ℝ) ^ 2) = 1 / 2 := by norm_num
    linarith

def W (u : ℝ) : ℝ := 4 / (4 + u ^ 2)

lemma W_pos (u : ℝ) : 0 < W u := by
  unfold W; positivity

lemma W_nonneg (u : ℝ) : 0 ≤ W u := (W_pos u).le

lemma W_le_one (u : ℝ) : W u ≤ 1 := by
  unfold W
  rw [div_le_one (by positivity : 0 < 4 + u ^ 2)]
  nlinarith

lemma W_even (u : ℝ) : W (-u) = W u := by
  unfold W; ring

lemma W_sub_le {u v : ℝ} (h : |v - u| ≤ 1) : |W v - W u| ≤ |v - u| * W u := by
  have hu : 0 < 4 + u ^ 2 := by positivity
  have hv : 0 < 4 + v ^ 2 := by positivity
  have hdiff : W v - W u = W u * ((u - v) * (u + v) / (4 + v ^ 2)) := by
    unfold W
    field_simp [hu.ne', hv.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (W_pos u), abs_div, abs_mul, abs_of_pos hv, abs_sub_comm u v]
  have huv : |u + v| ≤ 4 + v ^ 2 := by
    have h1 : |u + v| = |2 * v - (v - u)| := by ring_nf
    rw [h1]
    have h2 : |2 * v - (v - u)| ≤ |2 * v| + |v - u| := abs_sub _ _
    have h3 : |2 * v| = 2 * |v| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : (|v| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have h5 : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith
  have hfrac : |u + v| / (4 + v ^ 2) ≤ 1 := (div_le_one hv).mpr huv
  calc W u * (|v - u| * |u + v| / (4 + v ^ 2))
      = |v - u| * W u * (|u + v| / (4 + v ^ 2)) := by ring
    _ ≤ |v - u| * W u * 1 := by
        apply mul_le_mul_of_nonneg_left hfrac
        exact mul_nonneg (abs_nonneg _) (W_nonneg u)
    _ = |v - u| * W u := mul_one _

lemma W_le_two_mul {u v : ℝ} (h : |v - u| ≤ 1) : W v ≤ 2 * W u := by
  have h1 := (abs_le.mp (W_sub_le h)).2
  have h2 : |v - u| * W u ≤ 1 * W u := mul_le_mul_of_nonneg_right h (W_nonneg u)
  linarith

lemma W_le_eight_div_sq {d u : ℝ} (hd : 1 ≤ d) (hu : d - 1 ≤ |u|) : W u ≤ 8 / d ^ 2 := by
  unfold W
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (d - 1) ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (by linarith) hu 2
  nlinarith

lemma W_le_eight_div_one_add_sq {d : ℕ} {u : ℝ} (hu : (d : ℝ) - 1 ≤ |u|) :
    W u ≤ 8 / (1 + (d : ℝ) ^ 2) := by
  by_cases hd : d ≤ 1
  · have hle : 1 + (d : ℝ) ^ 2 ≤ 8 := by
      have : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      nlinarith
    calc W u ≤ 1 := W_le_one u
      _ ≤ 8 / (1 + (d : ℝ) ^ 2) := (one_le_div (by positivity)).mpr hle
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    unfold W
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((d : ℝ) - 1) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (by linarith) hu 2
    nlinarith

lemma integrable_exp_neg_two_abs : Integrable (fun t : ℝ => Real.exp (-2 * |t|)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Ioi (0 : ℝ)) := by
    refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Iic (0 : ℝ)) := by
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (2 * t)) (Iic (0 : ℝ)) :=
      integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0
    refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
    ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

lemma integrable_exp_neg_two_abs_mul_cos (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-2 * |t|) * Real.cos (a * t)) := by
  refine integrable_exp_neg_two_abs.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-2 * |t|) * |Real.cos (a * t)|
      ≤ Real.exp (-2 * |t|) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-2 * |t|) := mul_one _

lemma integrable_exp_neg_two_abs_mul_sin (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-2 * |t|) * Real.sin (a * t)) := by
  refine integrable_exp_neg_two_abs.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-2 * |t|) * |Real.sin (a * t)|
      ≤ Real.exp (-2 * |t|) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-2 * |t|) := mul_one _

lemma integral_exp_neg_two_abs_cos (a : ℝ) :
    (∫ t : ℝ, Real.exp (-2 * |t|) * Real.cos (a * t)) = W a := by
  have hden : (0 : ℝ) < 4 + a ^ 2 := by positivity
  let F : ℝ → ℝ := fun t =>
    Real.exp (-2 * t) * (-2 * Real.cos (a * t) + a * Real.sin (a * t)) / (4 + a ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (Real.exp (-2 * t) * Real.cos (a * t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * t) * (-2)) t := by
      simpa using (hasDerivAt_id t |>.const_mul (-2 : ℝ)).exp
    have h2 : HasDerivAt (fun x : ℝ => -2 * Real.cos (a * x) + a * Real.sin (a * x))
        (-2 * (-Real.sin (a * t) * a) + a * (Real.cos (a * t) * a)) t := by
      have hc : HasDerivAt (fun x : ℝ => Real.cos (a * x)) (-Real.sin (a * t) * a) t := by
        simpa using (hasDerivAt_id t |>.const_mul a).cos
      have hs : HasDerivAt (fun x : ℝ => Real.sin (a * x)) (Real.cos (a * t) * a) t := by
        simpa using (hasDerivAt_id t |>.const_mul a).sin
      exact (hc.const_mul (-2 : ℝ)).add (hs.const_mul a)
    have hmul := (h1.mul h2).div_const (4 + a ^ 2)
    convert hmul using 1
    field_simp [hden.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbound : ∀ t : ℝ, ‖F t‖ ≤ ((2 + |a|) / (4 + a ^ 2)) * Real.exp (-2 * t) := by
      intro t
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [abs_div, abs_of_pos hden, abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri : |-2 * Real.cos (a * t) + a * Real.sin (a * t)| ≤ 2 + |a| := by
        calc |-2 * Real.cos (a * t) + a * Real.sin (a * t)|
            ≤ |-2 * Real.cos (a * t)| + |a * Real.sin (a * t)| := abs_add_le _ _
          _ = 2 * |Real.cos (a * t)| + |a| * |Real.sin (a * t)| := by
              rw [abs_mul, abs_mul]; norm_num
          _ ≤ 2 * 1 + |a| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
          _ = 2 + |a| := by ring
      have hmul : Real.exp (-2 * t) * |-2 * Real.cos (a * t) + a * Real.sin (a * t)| ≤
          Real.exp (-2 * t) * (2 + |a|) :=
        mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      calc Real.exp (-2 * t) * |-2 * Real.cos (a * t) + a * Real.sin (a * t)| / (4 + a ^ 2)
          ≤ Real.exp (-2 * t) * (2 + |a|) / (4 + a ^ 2) :=
            div_le_div_of_nonneg_right hmul hden.le
        _ = ((2 + |a|) / (4 + a ^ 2)) * Real.exp (-2 * t) := by ring
    have hexp : Tendsto (fun t : ℝ => ((2 + |a|) / (4 + a ^ 2)) * Real.exp (-2 * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul ((2 + |a|) / (4 + a ^ 2))
    exact squeeze_zero_norm hbound hexp
  have hi := integrable_exp_neg_two_abs_mul_cos a
  have hIoi : (∫ t in Ioi (0 : ℝ), Real.exp (-2 * |t|) * Real.cos (a * t)) = 2 / (4 + a ^ 2) := by
    have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-2 * |t|) * Real.cos (a * t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos (a * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    rw [hcongr]
    have hi_pos : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) * Real.cos (a * t)) (Ioi (0 : ℝ)) := by
      refine hi.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hi_pos htend
    rw [hftc]
    dsimp only [F]
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
    ring
  have hEven : ∀ t : ℝ, Real.exp (-2 * |-t|) * Real.cos (a * -t) =
      Real.exp (-2 * |t|) * Real.cos (a * t) := fun t => by
    rw [abs_neg, mul_neg, Real.cos_neg]
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Real.exp (-2 * |t|) * Real.cos (a * t))
  simp_rw [hEven, neg_zero] at hneg
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn (b := (0 : ℝ))
  rw [← hneg, hIoi] at hsplit
  rw [← hsplit]
  unfold W
  ring

lemma integral_exp_neg_two_abs_sin (a : ℝ) :
    (∫ t : ℝ, Real.exp (-2 * |t|) * Real.sin (a * t)) = 0 := by
  have hi := integrable_exp_neg_two_abs_mul_sin a
  have hOdd : ∀ t : ℝ, Real.exp (-2 * |-t|) * Real.sin (a * -t) =
      -(Real.exp (-2 * |t|) * Real.sin (a * t)) := fun t => by
    rw [abs_neg, mul_neg, Real.sin_neg, mul_neg]
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Real.exp (-2 * |t|) * Real.sin (a * t))
  simp_rw [hOdd, neg_zero] at hneg
  rw [integral_neg] at hneg
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn (b := (0 : ℝ))
  rw [← hneg] at hsplit
  linarith

lemma my_integrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma my_integral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (my_integrable_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

def P_on (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S, w y * w z * W (b y - b z) * Real.cos (L * (b y - b z))

def expSum (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑ y ∈ S, (w y : ℂ) * Complex.exp (Complex.I * (((t + L) * b y : ℝ) : ℂ))

lemma norm_sq_expSum (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (t : ℝ) :
    ‖expSum w L S b t‖ ^ 2 =
      ∑ y ∈ S, ∑ z ∈ S, w y * w z * Real.cos ((t + L) * (b y - b z)) := by
  have hre : (expSum w L S b t * starRingEnd ℂ (expSum w L S b t)).re =
      ‖expSum w L S b t‖ ^ 2 := by
    rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← hre, expSum, map_sum, Finset.sum_mul]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  have hmul :
      (w y : ℂ) * Complex.exp (Complex.I * (((t + L) * b y : ℝ) : ℂ)) *
        ((w z : ℂ) * Complex.exp (-Complex.I * (((t + L) * b z : ℝ) : ℂ))) =
      ((w y * w z : ℝ) : ℂ) * Complex.exp ((((t + L) * (b y - b z) : ℝ) : ℂ) * Complex.I) := by
    rw [show (w y : ℂ) * Complex.exp (Complex.I * (((t + L) * b y : ℝ) : ℂ)) *
        ((w z : ℂ) * Complex.exp (-Complex.I * (((t + L) * b z : ℝ) : ℂ))) =
        ((w y : ℂ) * (w z : ℂ)) *
          (Complex.exp (Complex.I * (((t + L) * b y : ℝ) : ℂ)) *
           Complex.exp (-Complex.I * (((t + L) * b z : ℝ) : ℂ))) by ring]
    rw [← Complex.exp_add]
    congr 1
    · rw [Complex.ofReal_mul]
    · congr 1
      push_cast
      ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma P_on_eq_integral (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) :
    P_on w L S b = ∫ t : ℝ, Real.exp (-2 * |t|) * ‖expSum w L S b t‖ ^ 2 := by
  simp_rw [norm_sq_expSum, Finset.mul_sum]
  have hint_inner : ∀ y ∈ S, ∀ z ∈ S,
      Integrable (fun t : ℝ => Real.exp (-2 * |t|) * (w y * w z * Real.cos ((t + L) * (b y - b z)))) := by
    intro y _ z _
    have hsplit : (fun t : ℝ => Real.exp (-2 * |t|) * (w y * w z * Real.cos ((t + L) * (b y - b z)))) =
        fun t : ℝ =>
          (w y * w z * Real.cos (L * (b y - b z))) * (Real.exp (-2 * |t|) * Real.cos ((b y - b z) * t)) -
          (w y * w z * Real.sin (L * (b y - b z))) * (Real.exp (-2 * |t|) * Real.sin ((b y - b z) * t)) := by
      funext t
      have harg : (t + L) * (b y - b z) = (b y - b z) * t + L * (b y - b z) := by ring
      rw [harg, Real.cos_add]
      ring
    rw [hsplit]
    exact ((integrable_exp_neg_two_abs_mul_cos _).const_mul _).sub
      ((integrable_exp_neg_two_abs_mul_sin _).const_mul _)
  rw [my_integral_finset_sum S (fun y hy => my_integrable_finset_sum S (fun z hz => hint_inner y hy z hz))]
  unfold P_on
  apply Finset.sum_congr rfl
  intro y hy
  rw [my_integral_finset_sum S (fun z hz => hint_inner y hy z hz)]
  apply Finset.sum_congr rfl
  intro z _
  have hsplit : (fun t : ℝ => Real.exp (-2 * |t|) * (w y * w z * Real.cos ((t + L) * (b y - b z)))) =
      fun t : ℝ =>
        (w y * w z * Real.cos (L * (b y - b z))) * (Real.exp (-2 * |t|) * Real.cos ((b y - b z) * t)) -
        (w y * w z * Real.sin (L * (b y - b z))) * (Real.exp (-2 * |t|) * Real.sin ((b y - b z) * t)) := by
    funext t
    have harg : (t + L) * (b y - b z) = (b y - b z) * t + L * (b y - b z) := by ring
    rw [harg, Real.cos_add]
    ring
  rw [hsplit, integral_sub ((integrable_exp_neg_two_abs_mul_cos _).const_mul _)
    ((integrable_exp_neg_two_abs_mul_sin _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_exp_neg_two_abs_cos, integral_exp_neg_two_abs_sin]
  ring

lemma integrable_exp_neg_two_abs_mul_norm_sq (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) :
    Integrable (fun t : ℝ => Real.exp (-2 * |t|) * ‖expSum w L S b t‖ ^ 2) := by
  simp_rw [norm_sq_expSum, Finset.mul_sum]
  refine my_integrable_finset_sum S (fun y _ => my_integrable_finset_sum S (fun z _ => ?_))
  have hsplit : (fun t : ℝ => Real.exp (-2 * |t|) * (w y * w z * Real.cos ((t + L) * (b y - b z)))) =
      fun t : ℝ =>
        (w y * w z * Real.cos (L * (b y - b z))) * (Real.exp (-2 * |t|) * Real.cos ((b y - b z) * t)) -
        (w y * w z * Real.sin (L * (b y - b z))) * (Real.exp (-2 * |t|) * Real.sin ((b y - b z) * t)) := by
    funext t
    have harg : (t + L) * (b y - b z) = (b y - b z) * t + L * (b y - b z) := by ring
    rw [harg, Real.cos_add]
    ring
  rw [hsplit]
  exact ((integrable_exp_neg_two_abs_mul_cos _).const_mul _).sub
    ((integrable_exp_neg_two_abs_mul_sin _).const_mul _)

lemma P_on_nonneg (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) : 0 ≤ P_on w L S b := by
  rw [P_on_eq_integral]
  exact integral_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

lemma norm_add_sq_le_two (z₁ z₂ : ℂ) : ‖z₁ + z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
  have h1 : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
  have h2 : ‖z₁ + z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]

lemma P_on_union_le (w : ℝ → ℝ) (L : ℝ) {A B : Finset ℝ} (hAB : Disjoint A B) (b : ℝ → ℝ) :
    P_on w L (A ∪ B) b ≤ 2 * P_on w L A b + 2 * P_on w L B b := by
  rw [P_on_eq_integral, P_on_eq_integral, P_on_eq_integral,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_exp_neg_two_abs_mul_norm_sq w L A b).const_mul 2)
      ((integrable_exp_neg_two_abs_mul_norm_sq w L B b).const_mul 2)]
  refine integral_mono (integrable_exp_neg_two_abs_mul_norm_sq w L (A ∪ B) b)
    (((integrable_exp_neg_two_abs_mul_norm_sq w L A b).const_mul 2).add
      ((integrable_exp_neg_two_abs_mul_norm_sq w L B b).const_mul 2)) (fun t => ?_)
  have hsum : expSum w L (A ∪ B) b t = expSum w L A b t + expSum w L B b t := by
    unfold expSum
    exact Finset.sum_union hAB
  rw [hsum]
  have hle := norm_add_sq_le_two (expSum w L A b t) (expSum w L B b t)
  have hexp : 0 ≤ Real.exp (-2 * |t|) := (Real.exp_pos _).le
  nlinarith

lemma P_on_subset_le (w : ℝ → ℝ) (L : ℝ) {A B : Finset ℝ} (hAB : Disjoint A B) (b : ℝ → ℝ) :
    P_on w L A b ≤ 2 * P_on w L (A ∪ B) b + 2 * P_on w L B b := by
  rw [P_on_eq_integral, P_on_eq_integral, P_on_eq_integral,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_exp_neg_two_abs_mul_norm_sq w L (A ∪ B) b).const_mul 2)
      ((integrable_exp_neg_two_abs_mul_norm_sq w L B b).const_mul 2)]
  refine integral_mono (integrable_exp_neg_two_abs_mul_norm_sq w L A b)
    (((integrable_exp_neg_two_abs_mul_norm_sq w L (A ∪ B) b).const_mul 2).add
      ((integrable_exp_neg_two_abs_mul_norm_sq w L B b).const_mul 2)) (fun t => ?_)
  have hsum : expSum w L A b t = expSum w L (A ∪ B) b t + (-expSum w L B b t) := by
    unfold expSum
    rw [Finset.sum_union hAB]
    ring
  rw [hsum]
  have hle := norm_add_sq_le_two (expSum w L (A ∪ B) b t) (-expSum w L B b t)
  rw [norm_neg] at hle
  have hexp : 0 ≤ Real.exp (-2 * |t|) := (Real.exp_pos _).le
  nlinarith

lemma P_on_shift (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (s : ℝ) :
    P_on w L S (fun y => b y + s) = P_on w L S b := by
  unfold P_on
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  have : b y + s - (b z + s) = b y - b z := by ring
  rw [this]

lemma P_on_congr (w : ℝ → ℝ) (L : ℝ) (S : Finset ℝ) {b₁ b₂ : ℝ → ℝ}
    (h : ∀ y ∈ S, b₁ y = b₂ y) : P_on w L S b₁ = P_on w L S b₂ := by
  unfold P_on
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  rw [h y hy, h z hz]

lemma P_on_union_eq (w : ℝ → ℝ) (L : ℝ) {A B : Finset ℝ} (hAB : Disjoint A B) (b : ℝ → ℝ) :
    P_on w L (A ∪ B) b = P_on w L A b + P_on w L B b +
      2 * ∑ y ∈ A, ∑ z ∈ B, w y * w z * W (b y - b z) * Real.cos (L * (b y - b z)) := by
  unfold P_on
  rw [Finset.sum_union hAB]
  have h1 : ∀ x ∈ A ∪ B,
      ∑ z ∈ A ∪ B, w x * w z * W (b x - b z) * Real.cos (L * (b x - b z)) =
        (∑ z ∈ A, w x * w z * W (b x - b z) * Real.cos (L * (b x - b z))) +
        (∑ z ∈ B, w x * w z * W (b x - b z) * Real.cos (L * (b x - b z))) :=
    fun _ _ => Finset.sum_union hAB
  rw [Finset.sum_congr rfl (fun y hy => h1 y (Finset.mem_union_left B hy)),
    Finset.sum_congr rfl (fun y hy => h1 y (Finset.mem_union_right A hy)),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsym : (∑ y ∈ B, ∑ z ∈ A, w y * w z * W (b y - b z) * Real.cos (L * (b y - b z))) =
      ∑ y ∈ A, ∑ z ∈ B, w y * w z * W (b y - b z) * Real.cos (L * (b y - b z)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    have hW : W (b z - b y) = W (b y - b z) := by rw [← W_even, neg_sub]
    have hC : Real.cos (L * (b z - b y)) = Real.cos (L * (b y - b z)) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hW, hC]
    ring
  linarith

end
end Wg04Proof

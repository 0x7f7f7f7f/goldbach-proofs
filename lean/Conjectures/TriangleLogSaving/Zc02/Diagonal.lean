import Conjectures.TriangleLogSaving.Zc02.Base

/- The coefficient norm calculation uses Pc04.MontgomeryUpper (CGandGameEngineLearner).
   We estimate the main kernel by discrete summation by parts with two-sided PNT bounds. -/

open Filter Finset
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace ZDen

private def mass (n : ℕ) : ℝ := ∑ i ∈ Icc 0 n, Λ i

private lemma mass_succ (n : ℕ) : mass (n+1) = mass n + Λ (n+1) :=
  sum_Icc_succ_top (Nat.zero_le _) _

private lemma pnt :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
    0.995 * n - D ≤ mass n ∧ mass n ≤ 1.005 * n + D := by
  have h := (Chebyshev.isEquivalent_psi_id.isLittleO.bound
    (show (0 : ℝ) < 0.005 by norm_num)).filter_mono
    (show map (Nat.cast : ℕ → ℝ) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (show ∀ᶠ n : ℕ in atTop,
      ‖Chebyshev.psi n - (n : ℝ)‖ ≤ 0.005 * ‖(n : ℝ)‖ from h)
  let D := ∑ i ∈ range N, |mass i - i|
  refine ⟨D, by unfold D; positivity, fun n => ?_⟩
  have hDn : 0 ≤ D := by unfold D; positivity
  have hn := Nat.cast_nonneg (α := ℝ) n
  by_cases hle : N ≤ n
  · have hb := hN n hle
    simp only [Real.norm_eq_abs, abs_of_nonneg hn,
      Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hb
    change |mass n - n| ≤ _ at hb
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    constructor <;> linarith
  · have hb : |mass n - n| ≤ D :=
      single_le_sum (f := fun i : ℕ => |mass i - i|) (fun i _ => abs_nonneg _)
        (mem_range.mpr (lt_of_not_ge hle))
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    constructor <;> linarith

private lemma below {D : ℝ} (lo : ∀ n : ℕ, 0.995 * n - D ≤ mass n) (m : ℕ) :
    ∑ n ∈ Icc 1 m, Λ n * (n : ℝ)^3 ≤
      (mass m + D + 1 - 0.74 * m) * (m : ℝ)^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), mass_succ, Nat.cast_succ]
    have hm := Nat.cast_nonneg (α := ℝ) m
    have a := mul_le_mul_of_nonneg_right (lo m)
      (show 0 ≤ ((m : ℝ)+1)^3 - (m : ℝ)^3 by apply sub_nonneg.mpr; gcongr; linarith)
    linarith only [a, ih, hm, sq_nonneg (m : ℝ), pow_nonneg hm 3]


private lemma upper {D : ℝ} (hi : ∀ n : ℕ, mass n ≤ 1.005 * n + D)
    (m N p : ℕ) (K : ℝ) (hk : 1.005 ≤ K)
    (hs : ∀ t : ℝ, 0 < t →
      ((K-1.005)*t) * (t+1)^p ≥ (K*(t+1)-1.005*t) * t^p) :
    ∑ n ∈ Icc (m+1) N, Λ n / (n : ℝ)^p ≤
      (K*(m+1) + D - mass m) / ((m : ℝ)+1)^p := by
  let B (n : ℕ) := (K*(n+1) + D - mass n) / ((n : ℝ)+1)^p
  have bn (n : ℕ) : 0 ≤ B n := by
    apply div_nonneg _ (by positivity)
    nlinarith [hi n, Nat.cast_nonneg (α := ℝ) n]
  by_cases he : m ≤ N
  · suffices ∑ n ∈ Icc (m+1) N, Λ n / (n : ℝ)^p + B N ≤ B m from
      le_trans (le_add_of_nonneg_right (bn N)) this
    induction N, he using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [sum_Icc_succ_top (by omega), add_assoc]
      refine le_trans (add_le_add_right ?_ _) ih
      dsimp only [B]
      rw [Nat.cast_succ, add_comm, ← le_sub_iff_add_le, ← sub_div, sub_sub, ← mass_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := hi (n+1)
      rw [Nat.cast_succ] at h
      have ht : 0 < (n : ℝ)+1 := by positivity
      have a := mul_le_mul_of_nonneg_right h
        (show 0 ≤ ((n : ℝ)+1+1)^p - ((n : ℝ)+1)^p by
          apply sub_nonneg.mpr; gcongr; linarith)
      linarith only [a, hs _ ht]
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    exact bn m

private lemma upper5 (t : ℝ) (ht : 0 < t) :
    ((1.26-1.005)*t) * (t+1)^5 ≥ (1.26*(t+1)-1.005*t) * t^5 := by
  apply sub_nonneg.mp
  ring_nf
  positivity

private lemma upper4 (t : ℝ) (ht : 0 < t) :
    ((1.5-1.005)*t) * (t+1)^4 ≥ (1.5*(t+1)-1.005*t) * t^4 := by
  apply sub_nonneg.mp
  ring_nf
  positivity


private lemma kern_bound {L u : ℝ} (hL : 0 ≤ L) :
    (hKern L u)^2 ≤ (Real.exp (-2*|u-L|))^2 + (5 / (Real.exp u)^2)^2 := by
  by_cases h : 0 < u
  · rw [hKern, ite_eq_left h]
    have a := Real.exp_le_exp.mpr (show -3*u ≤ -2*u by linarith)
    have b := Real.exp_pos (-2*u)
    have c := Real.exp_le_one_iff.mpr (show -2*L ≤ 0 by linarith)
    have d : 0 ≤ 5 * Real.exp (-2*u) - 4 * Real.exp (-3*u) := by linarith
    have e := mul_nonneg (Real.exp_pos (-2*L)).le d
    have f : Real.exp (-2*L) * (5 * Real.exp (-2*u) - 4 * Real.exp (-3*u)) ≤
        5 / (Real.exp u)^2 := by
      have g : Real.exp (-2*u) = 1 / (Real.exp u)^2 := by
        rw [neg_mul, Real.exp_neg, one_div, ← Real.exp_nat_mul]; norm_num
      have j := mul_le_mul_of_nonneg_right c d
      refine j.trans ?_
      rw [one_mul, g, mul_one_div]
      exact sub_le_self _ (by positivity)
    nlinarith only [pow_le_pow_left₀ e f 2,
      mul_nonneg (Real.exp_pos (-2*|u-L|)).le e]
  · rw [hKern_of_nonpos (not_lt.mp h), zero_pow (by norm_num : 2 ≠ 0)]
    positivity

private lemma raw {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    ‖coeff L n‖ ^ 2 ≤
    Λ n * Real.log n * (Real.exp (-2*|Real.log n-L|))^2 / n + 25 * (1 / (n : ℝ)^3) := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (0 : ℝ) < n := by positivity
  have ka := kern_bound (u := Real.log n) hL
  rw [Real.exp_log hn'] at ka
  have hlam : (Λ n)^2 ≤ Λ n * Real.log n := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log
      ArithmeticFunction.vonMangoldt_nonneg
  have hl : Λ n ≤ (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans
    ((Real.log_le_sub_one_of_pos hn').trans (by linarith))
  have he : ‖coeff L n‖^2 = (Λ n)^2 * (hKern L (Real.log n))^2 / n := by
    simp only [coeff, ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, mul_pow, Real.sq_sqrt hn'.le]
  rw [he]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ka
    (sq_nonneg (Λ n))) hn'.le) ?_
  rw [mul_add, add_div]
  refine add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlam (sq_nonneg _)) hn'.le) ?_
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hl 2) (sq_nonneg _)) hn'.le) ?_
  exact le_of_eq (by field_simp; ring)


private def wt (L : ℝ) (n : ℕ) :=
  Λ n * Real.log n * (Real.exp (-2*|Real.log n-L|))^2 / n

private lemma low_wt (L : ℝ) {n : ℕ} (hn : 1 ≤ n) (hs : (n : ℝ) ≤ Real.exp L) :
    wt L n ≤ L / (Real.exp L)^4 * (Λ n * (n : ℝ)^3) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hl := (Real.log_le_iff_le_exp hn').mpr hs
  unfold wt
  rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_mul_neg,
    show 2 * (Real.log n-L) = (↑(2 : ℕ) : ℝ) * (Real.log n-L) by norm_num,
    Real.exp_nat_mul, Real.exp_sub, Real.exp_log hn']
  have hh := mul_le_mul_of_nonneg_left hl
    (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) hn'.le) ?_
  exact le_of_eq (by field_simp)

private lemma high_wt (L : ℝ) {n : ℕ} (hs : Real.exp L ≤ n) :
    wt L n ≤ L * (Real.exp L)^4 * (Λ n / (n : ℝ)^5)
      + (Real.exp L)^3 * (Λ n / (n : ℝ)^4) := by
  have hn' : (0 : ℝ) < n := (Real.exp_pos L).trans_le hs
  have hl := (Real.le_log_iff_exp_le hn').mpr hs
  have hb : Real.log n ≤ L + n / Real.exp L := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < n / Real.exp L by positivity)
    rw [Real.log_div hn'.ne' (Real.exp_pos L).ne', Real.log_exp] at hh
    linarith
  unfold wt
  rw [abs_of_nonneg (sub_nonneg.mpr hl),
    show -2 * (Real.log n-L) = (↑(2 : ℕ) : ℝ) * (L-Real.log n) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_sub, Real.exp_log hn']
  have hh := mul_le_mul_of_nonneg_left hb
    (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) hn'.le) ?_
  exact le_of_eq (by field_simp)


private lemma low_sum {D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (lo : ∀ n : ℕ, 0.995 * n - D ≤ mass n)
    (hi : ∀ n : ℕ, mass n ≤ 1.005 * n + D)
    {m : ℕ} (hm : (m : ℝ) ≤ Real.exp L) :
    ∑ n ∈ Icc 1 m, wt L n ≤ 0.265 * L + (2 * D + 1) := by
  let X := Real.exp L
  have hx : 0 < X := Real.exp_pos L
  have hlx : L ≤ X := by unfold X; linarith [Real.add_one_le_exp L]
  have hsum : ∑ n ∈ Icc 1 m, Λ n * (n : ℝ)^3 ≤
      (0.265 * X + (2 * D + 1)) * X^3 := by
    refine (below lo m).trans ?_
    have he : mass m + D + 1 - 0.74 * m ≤ 0.265 * X + (2 * D + 1) := by
      change (m : ℝ) ≤ X at hm
      linarith [hi m]
    exact mul_le_mul he (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 3)
      (by positivity) (by positivity)
  calc
    ∑ n ∈ Icc 1 m, wt L n
        ≤ ∑ n ∈ Icc 1 m, L / X^4 * (Λ n * (n : ℝ)^3) := by
          refine sum_le_sum fun n hn => low_wt L (mem_Icc.mp hn).1 ?_
          exact le_trans (Nat.cast_le.mpr (mem_Icc.mp hn).2) hm
    _ ≤ L / X^4 * ((0.265 * X + (2 * D + 1)) * X^3) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 0.265 * L + (2 * D + 1) * (L / X) := by field_simp
    _ ≤ _ := add_le_add_right
      (mul_le_of_le_one_right (by positivity) ((div_le_one hx).mpr hlx)) _

private lemma high_sum {D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (lo : ∀ n : ℕ, 0.995 * n - D ≤ mass n)
    (hi : ∀ n : ℕ, mass n ≤ 1.005 * n + D)
    {m : ℕ} (hm : Real.exp L ≤ (m : ℝ)+1) (N : ℕ) :
    ∑ n ∈ Icc (m+1) N, wt L n ≤ 0.265 * L + (2 * D + 1) + (2 * D + 2) := by
  let X := Real.exp L
  let t := (m : ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  have hx : 0 < X := Real.exp_pos L
  have hxt : X ≤ t := hm
  have hlt : L ≤ t := by unfold X at hxt; linarith [Real.add_one_le_exp L]
  have b5 : ∑ n ∈ Icc (m+1) N, Λ n / (n : ℝ)^5 ≤
      (0.265*t + (2*D+1))/t^5 := by
    refine (upper hi m N 5 1.26 (by norm_num) upper5).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold t
    linarith [lo m]
  have b4 : ∑ n ∈ Icc (m+1) N, Λ n / (n : ℝ)^4 ≤
      ((2*D+2)*t)/t^4 := by
    refine (upper hi m N 4 1.5 (by norm_num) upper4).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold t
    nlinarith [lo m, Nat.cast_nonneg (α := ℝ) m]
  calc
    ∑ n ∈ Icc (m+1) N, wt L n
        ≤ ∑ n ∈ Icc (m+1) N, (L * X^4 * (Λ n / (n : ℝ)^5)
            + X^3 * (Λ n / (n : ℝ)^4)) := by
          refine sum_le_sum fun n hn => high_wt L (hm.trans ?_)
          exact_mod_cast (mem_Icc.mp hn).1
    _ ≤ L * t^4 * ((0.265*t + (2*D+1))/t^5) + t^3 * (((2*D+2)*t)/t^4) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hn (p : ℕ) : 0 ≤ ∑ n ∈ Icc (m+1) N, Λ n / (n : ℝ)^p :=
        sum_nonneg fun n _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxt 4) hl)
          b5 (hn 5) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ hx.le hxt 3) b4 (hn 4) (by positivity))
    _ = 0.265 * L + (2 * D + 1) * (L / t) + (2 * D + 2) := by field_simp
    _ ≤ _ := add_le_add_left (add_le_add_right
      (mul_le_of_le_one_right (by positivity) ((div_le_one ht).mpr hlt)) _) _


theorem diagonal : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 ≤ L → ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, ‖coeff L n‖ ^ 2) ≤ (54/100)*L + C := by
  obtain ⟨D,hd,h⟩ := pnt
  have lo := fun n => (h n).1
  have hi := fun n => (h n).2
  let R := ∑' n : ℕ, 1 / (n : ℝ)^3
  have hr : 0 ≤ R := tsum_nonneg fun n => by positivity
  refine ⟨6 * D + 4 + 25 * R, by positivity, fun L hl N _ => ?_⟩
  let m := ⌊Real.exp L⌋₊
  have b := low_sum hd hl lo hi (Nat.floor_le (Real.exp_pos L).le)
  have c := high_sum hd hl lo hi (Nat.lt_floor_add_one (Real.exp L)).le N
  have split : ∑ n ∈ Icc 1 N, wt L n ≤
      (∑ n ∈ Icc 1 m, wt L n) + ∑ n ∈ Icc (m+1) N, wt L n := by
    rw [← sum_union (show Disjoint (Icc 1 m) (Icc (m+1) N) by
      simp only [disjoint_left, mem_Icc]; omega)]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      simp only [mem_Icc, mem_union] at hn ⊢
      omega
    · intro n hn _
      have hn1 : 1 ≤ n := by simp only [mem_Icc, mem_union] at hn; omega
      have hp := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      have hv : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      unfold wt
      positivity
  have rs : ∑ n ∈ Icc 1 N, 1 / (n : ℝ)^3 ≤ R :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).sum_le_tsum _
      (fun n _ => by positivity)
  calc
    ∑ n ∈ Icc 1 N, ‖coeff L n‖ ^ 2
        ≤ ∑ n ∈ Icc 1 N, (wt L n + 25 * (1 / (n : ℝ)^3)) :=
          sum_le_sum fun n hn => raw hl (mem_Icc.mp hn).1
    _ ≤ ((0.265 * L + (2 * D + 1)) + (0.265 * L + (2 * D + 1) + (2 * D + 2)))
          + 25 * R := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (split.trans (add_le_add b c))
        (mul_le_mul_of_nonneg_left rs (by norm_num))
    _ ≤ _ := by linarith only [hl]

end ZDen

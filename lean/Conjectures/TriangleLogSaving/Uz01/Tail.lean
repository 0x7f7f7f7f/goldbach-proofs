import Conjectures.TriangleLogSaving.Uz01.Tests

import Conjectures.TriangleLogSaving.Ux01.Part6
import Conjectures.TriangleLogSaving.Za01.Theta.Result

/-
SPDX-License-Identifier: Apache-2.0
The argument for absorbing a linear exponent is adapted from
ZetaWindow.decay_super in TriangleLogSaving/Za01/Laplace/Result,
by xiao-qiu-qiu (989ef8d71). Here we retain a second exponential
for uniform control of the two tails outside a moving interval.
-/

namespace UzTail
open ZetaWindow HalfLog Uz03Proof Finset Real Filter

private lemma absorb {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u)
    {t : ℝ} (ht : t ≤ exp (2*u)) :
    a*u - π * exp (2*u) ≤ a * log a - t := by
  have h : u - log a ≤ exp u / a := by
    have he := Real.add_one_le_exp (u - log a)
    rw [Real.exp_sub, Real.exp_log ha] at he
    linarith
  have h' := (le_div_iff₀ ha).mp h
  have hu' := Real.exp_le_exp.mpr (show u ≤ 2*u by linarith)
  have hπ := mul_le_mul_of_nonneg_right (show 2 ≤ π by linarith [Real.pi_gt_three])
    (Real.exp_pos (2*u)).le
  linarith

private lemma theta_bound (l b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, t ≤ exp (2*|x|) →
      exp (2*|x|)^b * |iteratedDeriv l phi x| ≤ C * exp (-t) := by
  obtain ⟨K, hK, hk⟩ := phi_decay l
  let a := 9/2 + 2*(l:ℝ) + 2*(b:ℝ)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨K * exp (a * log a), by positivity, fun x t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_left (hk x) (pow_nonneg (exp_pos _).le b)).trans
  rw [← Real.exp_nat_mul, mul_left_comm, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply Real.exp_le_exp.mpr
  have h := absorb ha (abs_nonneg x) ht
  unfold a at *
  linarith

private lemma ratio_bound {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    max ((n:ℝ)/N) ((N:ℝ)/n) ≤ exp (2*|node n - node N|) ∧
    max ((n:ℝ)/N) ((N:ℝ)/n) ≤ exp (2*|node n + node N|) := by
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : max ((n:ℝ)/N) ((N:ℝ)/n) ≤ exp (2*|node n - node N|) := by
    have he (k : ℕ) (hk : 1 ≤ (k:ℝ)) : exp (2 * node k) = k := by
      rw [node, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log (by linarith)]
    apply max_le
    · have hh := exp_le_exp.mpr (show 2*node n - 2*node N ≤ 2*|node n - node N| by
        linarith [le_abs_self (node n - node N)])
      rwa [exp_sub, he n hnr, he N hNr] at hh
    · have hh := exp_le_exp.mpr (show 2*node N - 2*node n ≤ 2*|node n - node N| by
        linarith [neg_le_abs (node n - node N)])
      rwa [exp_sub, he N hNr, he n hnr] at hh
  refine ⟨h, h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_le_two))⟩
  have h₁ : 0 ≤ node n := div_nonneg (log_nonneg hnr) zero_le_two
  have h₂ : 0 ≤ node N := div_nonneg (log_nonneg hNr) zero_le_two
  rw [abs_of_nonneg (add_nonneg h₁ h₂)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sample (l b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 1 ≤ N → 1 ≤ n →
      ∀ t : ℝ, t ≤ max ((n:ℝ)/N) ((N:ℝ)/n) →
        (n:ℝ)^b * |UzTests.wave l N (node n)| ≤ C * (N:ℝ)^b * exp (-t) := by
  obtain ⟨K, hK, hk⟩ := theta_bound l b
  refine ⟨2*K, by positivity, ?_⟩
  intro N n hN hn t ht
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hterm (x : ℝ) (hx : max ((n:ℝ)/N) ((N:ℝ)/n) ≤ exp (2*|x|)) :
      (n:ℝ)^b * |iteratedDeriv l phi x| ≤ (N:ℝ)^b * (K * exp (-t)) := by
    have he : (n:ℝ) ≤ (N:ℝ) * exp (2*|x|) := by
      rw [mul_comm]
      exact (div_le_iff₀ hpos).mp ((le_max_left _ _).trans hx)
    calc
      _ ≤ ((N:ℝ) * exp (2*|x|))^b * |iteratedDeriv l phi x| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he b) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hk x t (ht.trans hx)) (by positivity)
  obtain ⟨hm, hp⟩ := ratio_bound hN hn
  change (n:ℝ)^b * |iteratedDeriv l phi (node n - node N) +
      (-1:ℝ)^l * iteratedDeriv l phi (node n + node N)| ≤ _
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ (n:ℝ)^b)).trans
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_add]
  exact (add_le_add (hterm _ hm) (hterm _ hp)).trans_eq (by ring)

private lemma uniform (r b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, l ≤ r → ∀ N n : ℕ, 1 ≤ N → 1 ≤ n →
      ∀ t : ℝ, t ≤ max ((n:ℝ)/N) ((N:ℝ)/n) →
        (n:ℝ)^b * |UzTests.wave l N (node n)| ≤ C * (N:ℝ)^b * exp (-t) := by
  choose C hC h using fun l => sample l b
  let K := 1 + ∑ l ∈ range (r+1), C l
  have hsum : 0 ≤ ∑ l ∈ range (r+1), C l := sum_nonneg fun i _ => (hC i).le
  refine ⟨K, add_pos_of_pos_of_nonneg zero_lt_one hsum, ?_⟩
  intro l hl N n hN hn t ht
  have hk : C l ≤ K := by
    have hs := single_le_sum (f := C) (fun i _ => (hC i).le)
      (mem_range.mpr (Nat.lt_succ_of_le hl))
    unfold K
    linarith
  exact (h l N n hN hn t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (exp_pos _).le)

private lemma finite_sum {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₀ : ∀ n : ℕ, 1 ≤ n → |f n| ≤ A)
    (h₂ : ∀ n : ℕ, 1 ≤ n → (n:ℝ)^2 * |f n| ≤ B * (N:ℝ)^2)
    (W : Finset ℕ) (hW : ∀ n ∈ W, 1 ≤ n) :
    ∑ n ∈ W, |f n| ≤ (A+B) * N := by
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  rw [← sum_filter_add_sum_filter_not W (fun n => n ≤ N), add_mul]
  apply add_le_add
  · have hs : (W.filter fun n => n ≤ N) ⊆ Icc 1 N := by
      intro i hi
      obtain ⟨hw, hn⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨hW i hw, hn⟩
    have hcard : (W.filter fun n => n ≤ N).card ≤ N :=
      (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
    apply (sum_le_card_nsmul _ _ A (fun i hi => h₀ i (hW i (mem_filter.mp hi).1))).trans
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) ha
  · let M := max N (W.sup id)
    have hsub : (W.filter fun n => ¬ n ≤ N) ⊆ Ioc N M := by
      intro i hi
      obtain ⟨hw, hn⟩ := mem_filter.mp hi
      exact mem_Ioc.mpr ⟨lt_of_not_ge hn,
        (show i ≤ W.sup id from le_sup (f := id) hw).trans (le_max_right _ _)⟩
    have hrec : ∑ i ∈ Ioc N M, ((i:ℝ)^2)⁻¹ ≤ (N:ℝ)⁻¹ :=
      (sum_Ioc_inv_sq_le_sub (by omega : N ≠ 0) (show N ≤ M from le_max_left _ _)).trans
        (sub_le_self _ (by positivity))
    calc
      _ ≤ ∑ i ∈ Ioc N M, |f i| := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ i ∈ Ioc N M, B * (N:ℝ)^2 * ((i:ℝ)^2)⁻¹ := by
        refine sum_le_sum fun i hi => ?_
        have hi' : 1 ≤ i := hN.trans (mem_Ioc.mp hi).1.le
        have hip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from hi')
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact h₂ i hi'
      _ ≤ B * (N:ℝ)^2 * (N:ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = B * N := by field_simp

private lemma outside {N n : ℕ} {D : ℝ} (hN : 1 < (N:ℝ)) (hn : 0 < (n:ℝ))
    (hD : 0 < D) (ho : ¬ ((N:ℝ)/(D * Real.log N) ≤ n ∧ (n:ℝ) ≤ D*N*Real.log N)) :
    D * Real.log N ≤ max ((n:ℝ)/N) ((N:ℝ)/n) := by
  have hL := log_pos hN
  by_contra! ht
  apply ho
  have h₁ := (le_max_left _ _).trans ht.le
  have h₂ := (le_max_right _ _).trans ht.le
  constructor
  · rw [div_le_iff₀ (mul_pos hD hL), mul_comm]
    exact (div_le_iff₀ hn).mp h₂
  · rw [mul_right_comm]
    exact (div_le_iff₀ (zero_lt_one.trans hN)).mp h₁

theorem bounds (r p : ℕ) :
    ∃ D C : ℝ, 1 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ l : ℕ, l ≤ r →
    (∀ b : ℕ, ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      (n:ℝ)^b * |UzTests.wave l N (node n)| ≤ K) ∧
    (∀ W : Finset ℕ, (∀ n ∈ W, 1 ≤ n) →
      ∑ n ∈ W, |UzTests.wave l N (node n)| ≤ C * N) ∧
    ∀ n : ℕ, 1 ≤ n →
      ¬ ((N:ℝ)/(D*Real.log N) ≤ n ∧ (n:ℝ) ≤ D*N*Real.log N) →
      (n:ℝ)^p * |UzTests.wave l N (node n)| ≤ C / (N:ℝ)^2 / (n:ℝ)^2 := by
  obtain ⟨A, ha, h₀⟩ := uniform r 0
  obtain ⟨B, hb, h₂⟩ := uniform r 2
  obtain ⟨H, hh, hₚ⟩ := uniform r (p+2)
  let D : ℝ := ((p+4 : ℕ) : ℝ)
  let C : ℝ := A+B+H
  have hd : 1 < D := by unfold D; exact_mod_cast (show 1 < p+4 by omega)
  refine ⟨D, C, hd, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  intro l hl
  have hN' : 1 ≤ N := by omega
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans hNr
  have hzero (n : ℕ) : 0 ≤ max ((n:ℝ)/N) ((N:ℝ)/n) :=
    le_max_of_le_left (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro b
    obtain ⟨K, _, hk⟩ := sample l b
    exact ⟨K * (N:ℝ)^b * exp (-0), fun n hn => hk N n hN' hn 0 (hzero n)⟩
  · intro W hW
    have ha' (n : ℕ) (hn : 1 ≤ n) : |UzTests.wave l N (node n)| ≤ A := by
      simpa using h₀ l hl N n hN' hn 0 (hzero n)
    have hb' (n : ℕ) (hn : 1 ≤ n) :
        (n:ℝ)^2 * |UzTests.wave l N (node n)| ≤ B * (N:ℝ)^2 := by
      simpa using h₂ l hl N n hN' hn 0 (hzero n)
    exact (finite_sum hN' (fun n => UzTests.wave l N (node n)) A B ha.le hb.le ha' hb' W hW).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh.le) hNp.le)
  · intro n hn ho
    have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    have ht := outside hNr hnp (zero_lt_one.trans hd) ho
    have he : exp (-(D*log (N:ℝ))) = ((N:ℝ)^(p+4))⁻¹ := by
      unfold D
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hNp]
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
    calc
      _ = (n:ℝ)^(p+2) * |UzTests.wave l N (node n)| := by rw [pow_add]; ring
      _ ≤ H * (N:ℝ)^(p+2) * exp (-(D*log (N:ℝ))) := hₚ l hl N n hN' hn _ ht
      _ = H / (N:ℝ)^2 := by
        rw [he, show p+4 = p+2+2 by omega, pow_add _ (p+2)]
        field_simp
      _ ≤ C / (N:ℝ)^2 :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_left (add_pos ha hb).le) (by positivity)

end UzTail

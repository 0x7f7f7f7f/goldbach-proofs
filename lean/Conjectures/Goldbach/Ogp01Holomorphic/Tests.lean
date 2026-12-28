import Mathlib
import Conjectures.Goldbach.Ogp01Holomorphic.Start
import Conjectures.Goldbach.Ogp01Holomorphic.Price
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSDSpec.Trace.Est.Probe
section
open Filter
noncomputable section
namespace CurveBSD
namespace BSDSpec.Trace.Est
open Real Finset
def stirling : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k+1, j =>
      -(k * stirling k j + (if j = 0 then 0 else stirling k (j-1))) / (k+1 : ℝ)
lemma stirling_zero {k j : ℕ} (h : k < j) : stirling k j = 0 := by
  induction k generalizing j with
  | zero => rw [stirling, ite_eq_right (by omega)]
  | succ k ih =>
    rw [stirling, ite_eq_right (by omega), ih (show k < j by omega), ih (by omega)]
    simp
lemma stirling_ne (k : ℕ) : stirling k k ≠ 0 := by
  induction k with
  | zero => simp [stirling]
  | succ k ih =>
    rw [stirling, ite_eq_right (by omega), Nat.add_sub_cancel, stirling_zero (by omega),
      mul_zero, zero_add]
    exact div_ne_zero (neg_ne_zero.mpr ih) (by positivity)
def logCoeff (k : ℕ) (ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ j ∈ range (k+1), stirling k j * iteratedDeriv j ψ y
lemma logCoeff_zero (ψ : ℝ → ℂ) (y : ℝ) : logCoeff 0 ψ y = ψ y := by
  simp [logCoeff, stirling]
variable {ψ : ℝ → ℂ}
lemma hasDerivAt_logCoeff (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (k : ℕ) (y : ℝ) :
    HasDerivAt (logCoeff k ψ)
      (-(k+1 : ℂ) * logCoeff (k+1) ψ y - k * logCoeff k ψ y) y := by
  let S j := (stirling k j : ℂ)
  let D j := iteratedDeriv j ψ y
  let prev j := if j = 0 then 0 else stirling k (j-1)
  have sum_prev :
      ∑ j ∈ range (k+2), (prev j : ℂ) * D j = ∑ j ∈ range (k+1), S j * D (j+1) := by
    rw [sum_range_succ']
    simp [prev, S]
  have pad :
      ∑ j ∈ range (k+2), S j * D j = logCoeff k ψ y := by
    rw [sum_range_succ, show S (k+1) = 0 by simp [S, stirling_zero], zero_mul, add_zero]
    rfl
  have recu : -(k+1 : ℂ) * logCoeff (k+1) ψ y =
      k * logCoeff k ψ y + ∑ j ∈ range (k+2), (prev j : ℂ) * D j := by
    rw [← pad, logCoeff, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [stirling]
    change -(k+1 : ℂ) * (↑(-(k * stirling k j + prev j) / (k+1 : ℝ)) * D j) = _
    unfold S
    push_cast
    field_simp
  rw [recu, sum_prev, add_sub_cancel_left]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
  rw [show D (j+1) = _ from congrFun iteratedDeriv_succ y]
  exact (hψ.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) _).hasDerivAt
def logPoly (u : ℕ) (ψ : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑ k ∈ range u, logCoeff k ψ t * (x : ℂ) ^ k
lemma logPoly_zero {u : ℕ} (hu : 0 < u) (y : ℝ) :
    logPoly u ψ y 0 = ψ y := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simp [logPoly, sum_range_succ', logCoeff_zero]
lemma hasDerivAt_logPoly {r : ℝ} (hr : 1 + r ≠ 0) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (u : ℕ) (y : ℝ) :
    HasDerivAt (fun s => logPoly u ψ (y + log (1 + s)) s)
      (-(u : ℂ) * logCoeff u ψ (y + log (1+r)) * (r : ℂ) ^ (u-1) / (1+r)) r := by
  have ha := (((hasDerivAt_id' r).const_add 1).log hr).const_add y
  induction u with
  | zero => simpa [logPoly] using (hasDerivAt_const r (0 : ℂ))
  | succ k ih =>
    have hb := (hasDerivAt_logCoeff hψ k _).scomp r ha
    have ht := hb.mul ((hasDerivAt_id' r).ofReal_comp.pow k)
    unfold logPoly
    simp_rw [sum_range_succ]
    convert! ih.add ht using 1
    have : (1:ℂ) + r ≠ 0 := by exact_mod_cast hr
    simp only [Function.comp_apply, Complex.real_smul, Pi.pow_apply]
    cases k <;> simp only [Nat.add_sub_cancel] <;> push_cast <;> field_simp <;> ring
lemma logRemainder {u : ℕ} (hu : 0 < u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ψ : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → ∀ {C : ℝ},
    (∀ j ≤ u, ∀ y, ‖iteratedDeriv j ψ y‖ ≤ C) →
    ∀ {x : ℝ}, |x| ≤ 1/2 → ∀ t,
      ‖ψ (t-log (1+x)) - logPoly u ψ t x‖ ≤ B * C * |x| ^ u := by
  let A := ∑ j ∈ range (u+1), |stirling u j|
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨2 * u * A, by positivity, ?_⟩
  intro ψ hψ C hC x hx t
  have hC0 := (norm_nonneg _).trans (hC u le_rfl t)
  have bound (y : ℝ) : ‖logCoeff u ψ y‖ ≤ A * C := by
    unfold A
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hC j (Nat.lt_succ_iff.mp (mem_range.mp hj)) y
  let y := t - log (1+x)
  let f (s : ℝ) := logPoly u ψ (y + log (1+s)) s
  let f' (r : ℝ) : ℂ :=
    -(u : ℂ) * logCoeff u ψ (y + log (1+r)) * (r : ℂ) ^ (u-1) / (1+r)
  let I := Set.Icc (-|x|) |x|
  have low {r} (hr : r ∈ I) : (1:ℝ)/2 ≤ 1+r := by linarith [hr.1]
  have D (r) (hr : r ∈ I) : HasDerivWithinAt f (f' r) I r :=
    (hasDerivAt_logPoly (ne_of_gt <| lt_of_lt_of_le (by norm_num) (low hr)) hψ u y).hasDerivWithinAt
  have B (r) (hr : r ∈ I) : ‖f' r‖ ≤ 2 * u * A * C * |x| ^ (u-1) := by
    have lo : (1:ℝ)/2 ≤ ‖(1:ℂ)+r‖ := (low hr).trans (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _)
    unfold f'
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_neg,
      Complex.norm_natCast]
    calc
      _ ≤ (u : ℝ) * (A*C) * |x| ^ (u-1) / (1/2) := by
        gcongr ?_ * ?_ * ?_ ^ _ / ?_
        · exact bound _
        · exact abs_le.mpr hr
      _ = _ := by ring
  have m := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le D B
    (show x ∈ I from abs_le.mp le_rfl)
    (show 0 ∈ I from abs_le.mp (by simp))
  rw [zero_sub, norm_neg, Real.norm_eq_abs, mul_assoc, ← pow_succ, Nat.sub_add_cancel hu] at m
  simpa [f, logPoly_zero hu, y] using m
end BSDSpec.Trace.Est
namespace BSDSpec.Trace.Est
open Finset
def tolerance (u : ℕ) : ℝ := 1 / (2 * (u+1 : ℝ))
lemma tolerance_pos (u : ℕ) : 0 < tolerance u := by unfold tolerance; positivity
variable {u : ℕ}
lemma pivot (P : Matrix (Fin u) (Fin u) ℂ) (act : Fin u → Prop)
    (row : ∀ i, ¬ act i → ∀ j, P i j = if i = j then 1 else 0)
    (norm_le : ∀ i j, ‖P i j‖ ≤ 1)
    (diag : ∀ i, P i i = 1)
    (small : ∀ i j, act i → act j → i ≠ j → ‖P i j‖ ≤ tolerance u) :
    ∃ Q, P * Q = 1 ∧ Q * P = 1 ∧ ∀ i j, ‖Q i j‖ ≤ 2 * (u+1 : ℝ) := by
  have tol := tolerance_pos u
  have est (x : Fin u → ℂ) : ‖x‖ ≤ 2 * (u+1 : ℝ) * ‖P.mulVec x‖ := by
    let y := P.mulVec x
    have off (j) (hj : ¬ act j) : x j = y j := by
      simp [y, Matrix.mulVec, dotProduct, row _ hj]
    have almost : ‖x-y‖ ≤ u * (tolerance u * ‖x‖ + ‖y‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      by_cases hi : ¬ act i
      · rw [Pi.sub_apply, off i hi, sub_self, norm_zero]
        positivity
      have hi : act i := not_not.mp hi
      rw [show x-y = (1-P).mulVec x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [show u * (tolerance u * ‖x‖ + ‖y‖) =
        ∑ _j : Fin u, (tolerance u * ‖x‖ + ‖y‖) by simp [mul_add]]
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.one_apply]
      by_cases hij : i = j
      · rw [ite_eq_left hij, hij, diag, sub_self, zero_mul, norm_zero]
        positivity
      rw [ite_eq_right hij, zero_sub, norm_mul, norm_neg]
      by_cases hj : act j
      · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
        exact mul_le_mul (small i j hi hj hij) (norm_le_pi_norm x j) (norm_nonneg _) tol.le
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [off j hj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le _ _)).trans (norm_le_pi_norm y j)
    have t : u * tolerance u ≤ 1/(2:ℝ) := by
      unfold tolerance; field_simp; linarith
    change ‖x‖ ≤ 2 * (u+1 : ℝ) * ‖y‖
    linarith [mul_le_mul_of_nonneg_right t (norm_nonneg x), norm_le_norm_sub_add x y]
  have inj : Function.Injective P.mulVec := by
    change Function.Injective P.toLin'
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    simpa [hx] using est x
  obtain ⟨Q,h1,h2⟩ := isUnit_iff_exists.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  refine ⟨Q,h1,h2, fun i j => ?_⟩
  let x := Q.col j
  refine (norm_le_pi_norm x i).trans ((est _).trans ?_)
  apply mul_le_of_le_one_right (by positivity)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  change ‖(P*Q) k j‖ ≤ _
  rw [h1, Matrix.one_apply]
  split <;> simp
open scoped ComplexConjugate
lemma pivot_real {P Q : Matrix (Fin u) (Fin u) ℂ}
    (h1 : P * Q = 1) (h2 : Q * P = 1)
    (hp : ∀ i j, (P i j).im = 0) (i j) : (Q i j).im = 0 := by
  have p : P.map conj = P := Matrix.ext fun i j => Complex.conj_eq_iff_im.mpr (hp i j)
  have q : Q.map conj = Q := by
    refine left_inv_eq_right_inv ?_ h1
    calc
      _ = Q.map conj * P.map conj := by rw [p]
      _ = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Complex.conj_eq_iff_im.mp (show (Q.map conj) i j = _ by rw [q])
end BSDSpec.Trace.Est
namespace BSDSpec.Trace.Est
open Sums Real MeasureTheory Filter
def tilt (c : ℕ → ℂ) (X : ℝ) (ψ : ℝ → ℂ) (j : ℕ) : ℂ :=
  test c X (iteratedDeriv j ψ)
def jet (c : ℕ → ℂ) (X a : ℝ) (ψ : ℝ → ℂ) (i : ℕ) : ℂ :=
  ((X ^ (-a) : ℝ) : ℂ) ^ i *
    ∑ j ∈ Finset.range (i+1), stirling i j * tilt c X ψ j
lemma jet_zero (c : ℕ → ℂ) (X a : ℝ) (ψ : ℝ → ℂ) :
    jet c X a ψ 0 = test c X ψ := by
  simp [jet, stirling, tilt]
structure Ready (real : Prop) (u : ℕ) (C Y : ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ
  supp : Function.support ψ ⊆ Set.Icc (-C) C
  im : real → ∀ t, (ψ t).im = 0
  ltwo : l2 ψ ≤ C
  sup : ∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ C * Y ^ (j + 1/2 : ℝ)
variable {u : ℕ}
def Hits (c : ℕ → ℂ) (real : Prop) (X a b : ℝ) (w s : Fin u → ℝ) (C : ℝ) : Prop :=
  ∀ i, 0 < w i → ∃ ψ, Ready real u C (X ^ b) ψ ∧
    X ^ s i ≤ ‖jet c X a ψ i.val‖ ∧
    (∀ j : Fin u, ‖jet c X a ψ j.val‖ ≤ ‖jet c X a ψ i.val‖) ∧
    (∀ j, 0 < w j → i ≠ j → ‖jet c X a ψ j.val‖ ≤ tolerance u * ‖jet c X a ψ i.val‖)
structure Budget (α Z d a b : ℝ) (w s : Fin u → ℝ) : Prop where
  many : 0 < u
  bpos : 0 < b
  gap : b < a
  below : a < 1
  depth : 4 < u * (a-b)
  za : Z * a < 1
  nonneg : ∀ i, 0 ≤ w i
  cap : ∀ i, d * w i < 1
  total : Z * a < ∑ i, d * w i
  target : ∀ i, 0 < w i → α - 1/2 + a/2 + w i < s i
lemma Budget.apos {α Z d a b : ℝ} {w s : Fin u → ℝ} (h : Budget α Z d a b w s) :
    0 < a := h.bpos.trans h.gap
lemma Ready.mono {real : Prop} {C C' Y Y' : ℝ} {ψ : ℝ → ℂ} (h : Ready real u C Y ψ)
    (hC : 0 ≤ C) (hC' : C ≤ C') (hY : 0 ≤ Y) (hY' : Y ≤ Y') :
    Ready real u C' Y' ψ :=
  ⟨h.smooth, h.supp.trans (Set.Icc_subset_Icc (neg_le_neg hC') hC'), h.im, h.ltwo.trans hC',
    fun j hj t => (h.sup j hj t).trans (by gcongr; exact hC.trans hC')⟩
lemma exists_depth {d : ℝ} (hd : 0 < d) (n : ℕ) : ∃ u : ℕ, n < u ∧ 4 < u * d := by
  obtain ⟨u, hu⟩ := exists_nat_gt (max (n:ℝ) (4/d))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hu
  exact ⟨u, by exact_mod_cast h1, (div_lt_iff₀ hd).mp h2⟩
structure Data where
  c : ℕ → ℂ
  α : ℝ
  Z : ℝ
  d : ℝ
  real : Prop
  α_nonneg : 0 ≤ α
  Z_nonneg : 0 ≤ Z
  d_one : real → d = 1
  d_two : ¬real → d = 2
  im : real → ∀ n, (c n).im = 0
  growth : Growth c α
  mild : Mild c α
  noHits {u : ℕ} {a b C : ℝ} {w s : Fin u → ℝ} :
    Budget α Z d a b w s → 0 < C → ∀ᶠ X in atTop, ¬ Hits c real X a b w s C
lemma Data.d_pos (D : Data) : 0 < D.d := by
  by_cases h : D.real
  · rw [D.d_one h]; norm_num
  · rw [D.d_two h]; norm_num
end BSDSpec.Trace.Est
end CurveBSD
end
end
-- BSDSpec.Trace.Sums.Basic
section
open Filter
noncomputable section
namespace CurveBSD.BSDSpec.Trace.Sums
open Set Real MeasureTheory
open Filter
section
variable {ι : Type*} {K : Set ℝ} {X : ℝ} {ψ : ℝ → ℂ}
theorem logAt_exp (hX : 0 < X) {n : ℕ} (hn : 2 ≤ n) : exp (logAt X n) = (n:ℝ) / X :=
  exp_log (by positivity)
def points (X : ℝ) (K : Set ℝ) : Set ℕ := {n | 2 ≤ n ∧ logAt X n ∈ K}
theorem points_size (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ n ∈ points X K, (n:ℝ) ≤ C * X := by
  obtain ⟨a, ha⟩ := hK.bddAbove
  refine ⟨exp a + 1, by linarith [exp_pos a], fun X hX n hn => ?_⟩
  rw [← div_le_iff₀ hX, ← logAt_exp hX hn.1]
  exact (exp_le_exp_of_le (ha hn.2)).trans (le_add_of_nonneg_right zero_le_one)
theorem finite_points (hX : 0 < X) (hK : IsCompact K) : (points X K).Finite := by
  obtain ⟨C, _, h⟩ := points_size hK
  exact (finite_Iic ⌊C * X⌋₊).subset fun n hn => Nat.le_floor (h X hX n hn)
theorem card_points (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 0 < X → ((points X K).ncard:ℝ) ≤ C * X := by
  obtain ⟨C, hC, h⟩ := points_size hK
  refine ⟨C, hC, fun X hX => ?_⟩
  have hs : points X K ⊆ Ioc 0 ⌊C * X⌋₊ :=
    fun n hn => ⟨lt_of_lt_of_le (by decide) hn.1, Nat.le_floor (h X hX n hn)⟩
  apply le_trans (Nat.cast_le.mpr (ncard_le_ncard hs))
  rw [← Finset.coe_Ioc, ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]
  exact Nat.floor_le (by positivity)
theorem weight_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ weight n :=
  div_nonneg (log_nonneg (by exact_mod_cast show 1 ≤ n by omega)) (by positivity)
variable (d e : ℕ → ℂ)
theorem test_eq_sum (u : Finset ℕ) (hu : ∀ n ∈ u, 2 ≤ n)
    (h : ∀ n : ℕ, 2 ≤ n → n ∉ u → ψ (logAt X n) = 0) :
    test d X ψ = ∑ n ∈ u, (weight n : ℂ) * d n * ψ (logAt X n) := by
  refine finsum_mem_eq_sum_of_subset _ ?_ (fun _ hn => hu _ hn)
  rintro n ⟨hn, h'⟩
  by_contra hnot
  exact h' (by simp [h n hn hnot])
theorem test_points (hψ : Function.support ψ ⊆ K) :
    test d X ψ = ∑ᶠ n ∈ points X K, (weight n : ℂ) * d n * ψ (logAt X n) :=
  finsum_mem_inter_support_eq' _ _ _ fun _ hn =>
    ⟨fun h => ⟨h, hψ (right_ne_zero_of_mul hn)⟩, fun h => h.1⟩
theorem test_sum (hX : 0 < X) (hK : IsCompact K) (hψ : Function.support ψ ⊆ K) :
    test d X ψ = ∑ n ∈ (finite_points hX hK).toFinset, (weight n : ℂ) * d n * ψ (logAt X n) :=
  (test_points d hψ).trans (finsum_mem_eq_finite_toFinset_sum _ _)
theorem test_add (hX : 0 < X) (hψ : HasCompactSupport ψ) :
    test (fun n => d n + e n) X ψ = test d X ψ + test e X ψ := by
  simp_rw [test_sum _ hX hψ (subset_tsupport ψ), mul_add, add_mul, Finset.sum_add_distrib]
theorem test_smul (c : ℂ) :
    test (fun n => c * d n) X ψ = c * test d X ψ := by
  unfold test
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun n _ => by ring
theorem L_zero (r : ℝ) (X : ℝ) (ψ : ℝ → ℂ) : L d r 0 X ψ = test d X ψ := by simp [L]
theorem finite_initial (X : ℝ) : {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X}.Finite :=
  (finite_Iic ⌊X⌋₊).subset fun _ hn => Nat.le_floor hn.2
variable {d e} {q : ι → ℕ}
structure GoodQ (q : ι → ℕ) : Prop where
  ge : ∀ v, 2 ≤ q v
  finite : ∀ n, {v | q v = n}.Finite
  bound : ∃ N, ∀ n, {v | q v = n}.ncard ≤ N
theorem GoodQ.preimage (g : GoodQ q) {s : Set ℕ} (h : s.Finite) :
    (q ⁻¹' s).Finite := h.preimage' fun b _ => g.finite b
theorem GoodQ.fin_test (g : GoodQ q) (hX : 0 < X) (hψ : HasCompactSupport ψ) :
    {v | ψ (logAt X (q v)) ≠ 0}.Finite :=
  (g.preimage (finite_points hX hψ)).subset fun v hv => ⟨g.ge v, subset_tsupport ψ hv⟩
theorem GoodQ.finsum (g : GoodQ q) {s : Set ℕ} (hs : s.Finite)
    (c : ι → ℂ) (u w : ℕ → ℂ) :
    ∑ᶠ n ∈ s, u n * aggregate q c n * w n =
      ∑ᶠ v ∈ q ⁻¹' s, u (q v) * c v * w (q v) := by
  have he : q ⁻¹' s = ⋃ n ∈ s, {v | q v = n} := by ext; simp
  rw [he, finsum_mem_biUnion _ hs (fun n _ => g.finite n)]
  · refine finsum_mem_congr rfl fun n _ => ?_
    rw [aggregate, mul_finsum_mem, finsum_mem_mul]
    exact finsum_mem_congr rfl fun v (h : q v = n) => by rw [h]
  · exact fun _ _ _ _ ne => disjoint_left.mpr fun v h₁ h₂ => ne (h₁.symm.trans h₂)
theorem GoodQ.test (g : GoodQ q) (hX : 0 < X) (hψ : HasCompactSupport ψ) (c : ι → ℂ) :
    test (aggregate q c) X ψ =
      ∑ᶠ v, (weight (q v) : ℂ) * c v * ψ (logAt X (q v)) := by
  rw [test_points _ (subset_tsupport ψ)]
  rw [g.finsum (finite_points hX hψ) c (fun n => weight n) (fun n => ψ (logAt X n))]
  conv => rhs; rw [← finsum_mem_univ]
  exact finsum_mem_inter_support_eq' _ _ _ fun v hv =>
    ⟨fun _ => trivial, fun _ => ⟨g.ge v, subset_tsupport ψ (right_ne_zero_of_mul hv)⟩⟩
theorem GoodQ.S (g : GoodQ q) (c : ι → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) :
    S (aggregate q c) r M X =
      (∑ᶠ v ∈ {v | (q v : ℝ) ≤ X}, (Real.log (q v) : ℂ) * c v) -
        M * (↑(X ^ (r+1) / (r+1)) : ℂ) := by
  have h := g.finsum (finite_initial X) c (fun n => Real.log n) (fun _ => 1)
  simp only [mul_one] at h
  have he : q ⁻¹' {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X} = {v | (q v : ℝ) ≤ X} := by
    ext; simp [g.ge]
  rw [Sums.S, h, he]
variable (c b : ι → ℂ)
theorem GoodQ.aggregate_sum (g : GoodQ q) (n : ℕ) :
    aggregate q c n = ∑ v ∈ (g.finite n).toFinset, c v :=
  finsum_mem_eq_finite_toFinset_sum _ _
theorem GoodQ.aggregate_add (g : GoodQ q) (n : ℕ) :
    aggregate q (fun v => c v + b v) n = aggregate q c n + aggregate q b n :=
  finsum_mem_add_distrib (g.finite n)
theorem aggregate_twist (z : ℕ → ℂ) (n : ℕ) :
    aggregate q (fun v => z (q v) * c v) n = z n * aggregate q c n := by
  unfold aggregate
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun v (hv : q v = n) => by rw [hv]
theorem aggregate_smul (z : ℂ) (n : ℕ) :
    aggregate q (fun v => z * c v) n = z * aggregate q c n :=
  aggregate_twist c (fun _ => z) n
variable {c b} {α β : ℝ}
theorem eventually_fiber {p : ι → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ n in cofinite, ∀ v, q v = n → p v := by
  refine eventually_cofinite.2 (((eventually_cofinite.1 h).image q).subset ?_)
  intro n hn
  obtain ⟨v, hv⟩ := not_forall.mp hn
  obtain ⟨hv, hv'⟩ := Classical.not_imp.mp hv
  exact ⟨v, hv', hv⟩
theorem aggregate_eventually (h : ∀ᶠ v in cofinite, c v = b v) :
    ∀ᶠ n in cofinite, aggregate q c n = aggregate q b n := by
  filter_upwards [eventually_fiber (q := q) h] with n hn
  exact finsum_mem_congr rfl hn
def GrowthAt (d : ℕ → ℂ) (α C : ℝ) : Prop :=
  ∀ n, 2 ≤ n → ‖d n‖ ≤ C * (n : ℝ) ^ α
theorem Growth.witness (g : Growth d α) : ∃ C > 0, GrowthAt d α C := g
theorem Growth.of_eventually {C : ℝ} (h : ∀ᶠ n : ℕ in cofinite, ‖d n‖ ≤ C * (n : ℝ) ^ α) :
    Growth d α := by
  obtain ⟨B, hB⟩ := ((eventually_cofinite.1 h).image (fun n => ‖d n‖ / (n : ℝ) ^ α)).bddAbove
  refine ⟨max C (max B 1), by positivity, fun n hn => ?_⟩
  by_cases h' : ‖d n‖ ≤ C * (n : ℝ) ^ α
  · exact h'.trans (by gcongr; exact le_max_left ..)
  rw [← div_le_iff₀ (by positivity)]
  apply le_trans _ ((le_max_left B _).trans (le_max_right _ _))
  exact hB ⟨n, h', rfl⟩
theorem eventually_two : ∀ᶠ n : ℕ in cofinite, 2 ≤ n :=
  eventually_cofinite.2 ((finite_Iio 2).subset fun _ h => not_le.mp h)
theorem Growth.congr_eventually (g : Growth d α) (h : ∀ᶠ n in cofinite, d n = e n) :
    Growth e α := by
  obtain ⟨C, _, hC⟩ := g
  apply Growth.of_eventually (C := C)
  filter_upwards [h, eventually_two] with n hn h'
  rw [← hn]; exact hC n h'
theorem Growth.mono (g : Growth d α) (h : α ≤ β) : Growth d β := by
  obtain ⟨C, hC, h'⟩ := g
  refine ⟨C, hC, fun n hn => (h' n hn).trans ?_⟩
  gcongr
  exact_mod_cast show 1 ≤ n by omega
theorem Growth.add (g : Growth d α) (g' : Growth e α) : Growth (fun n => d n + e n) α := by
  obtain ⟨C, hC, h⟩ := g
  obtain ⟨B, hB, h'⟩ := g'
  refine ⟨C+B, by positivity, fun n hn => (norm_add_le ..).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h n hn) (h' n hn)
theorem Growth.smul (g : Growth d α) (c : ℂ) : Growth (fun n => c * d n) α := by
  obtain ⟨C, hC, h⟩ := g
  refine ⟨(‖c‖+1)*C, by positivity, fun n hn => ?_⟩
  rw [norm_mul, mul_assoc]
  gcongr
  · linarith
  · exact h n hn
theorem Growth.rpow (g : Growth d α) (t : ℝ) :
    Growth (fun n => (↑((n:ℝ)^t) : ℂ) * d n) (α+t) := by
  obtain ⟨C, hC, h⟩ := g
  refine ⟨C, hC, fun n hn => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    rpow_add (by positivity), ← mul_assoc, mul_comm _ (_ ^ t)]
  gcongr
  exact h n hn
theorem GoodQ.norm_aggregate (g : GoodQ q) (c : ι → ℂ) (n : ℕ) {C : ℝ}
    (h : ∀ v, q v = n → ‖c v‖ ≤ C) :
    ‖aggregate q c n‖ ≤ {v | q v = n}.ncard * C := by
  rw [g.aggregate_sum, ncard_eq_toFinset_card _ (g.finite n), ← nsmul_eq_mul, ← Finset.sum_const]
  exact norm_sum_le_of_le _ (fun v hv => h v ((g.finite n).mem_toFinset.mp hv))
theorem GoodQ.growth_uniform (g : GoodQ q) (α C : ℝ) :
    ∃ D > 0, ∀ c : ι → ℂ,
    (∀ v, ‖c v‖ ≤ C * (q v : ℝ)^α) → GrowthAt (aggregate q c) α D := by
  obtain ⟨N, hN⟩ := g.bound
  refine ⟨((N:ℝ)+1) * max C 1, by positivity, fun c hc n hn => ?_⟩
  have h : ∀ v, q v = n → ‖c v‖ ≤ max C 1 * (n:ℝ)^α := by
    rintro v rfl
    exact (hc v).trans (by gcongr; exact le_max_left ..)
  rw [mul_assoc]
  apply (g.norm_aggregate c n h).trans
  gcongr
  exact (Nat.cast_le.mpr (hN n)).trans (le_add_of_nonneg_right zero_le_one)
theorem GoodQ.growth (g : GoodQ q) {C : ℝ} (h : ∀ᶠ v in cofinite, ‖c v‖ ≤ C * (q v : ℝ)^α) :
    Growth (aggregate q c) α := by
  obtain ⟨N, hN⟩ := g.bound
  apply Growth.of_eventually (C := (N:ℝ) * max C 1)
  filter_upwards [eventually_fiber (q := q) h] with n hn
  have h' : ∀ v, q v = n → ‖c v‖ ≤ max C 1 * (n:ℝ)^α := by
    rintro v rfl
    exact (hn v rfl).trans (by gcongr; exact le_max_left ..)
  rw [mul_assoc]
  apply (g.norm_aggregate c n h').trans
  gcongr
  exact hN n
theorem S_measurable (d : ℕ → ℂ) (r : ℝ) (M : ℂ) : Measurable (S d r M) := by
  let h := fun n : ℕ => (Real.log n : ℂ) * d n
  let D := fun y : ℝ => {n : ℕ | 2 ≤ n ∧ (n:ℝ) ≤ y}
  unfold S
  apply Measurable.sub _ (by fun_prop)
  have he (y : ℝ) : ∑ᶠ n ∈ D y, h n = ∑' n, (D y).indicator h n := by
    rw [finsum_mem_def]
    symm; apply tsum_eq_finsum
    refine (finite_initial y).subset ?_
    intro n hn
    by_contra hnot
    exact hn (indicator_of_notMem hnot _)
  change Measurable fun y => ∑ᶠ n ∈ D y, h n
  simp_rw [he]
  apply Measurable.tsum
  intro n
  classical
  by_cases hn : 2 ≤ n
  · simp [indicator, D, hn]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  · simp [indicator, D, hn]
theorem S_bound (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (hr : 0 ≤ r) (Y : ℝ) :
    ∃ C, ∀ y : ℝ, 0 ≤ y → y ≤ Y → ‖S d r M y‖ ≤ C := by
  refine ⟨(∑ n ∈ (finite_initial Y).toFinset, ‖(Real.log n : ℂ) * d n‖) +
          ‖M‖ * (Y ^ (r+1) / (r+1)), fun y hy hY => (norm_sub_le ..).trans ?_⟩
  apply add_le_add
  · rw [finsum_mem_eq_finite_toFinset_sum _ (finite_initial y)]
    refine (norm_sum_le ..).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro n hn
    rw [Finite.mem_toFinset] at hn ⊢
    exact ⟨hn.1, hn.2.trans hY⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
end
variable {d e : ℕ → ℂ} {K : Set ℝ} {X α C : ℝ} {ψ : ℝ → ℂ}
def mass (d : ℕ → ℂ) (X : ℝ) (K : Set ℝ) : ℝ :=
  ∑ᶠ n ∈ points X K, weight n * ‖d n‖
def Small (d : ℕ → ℂ) (α : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → mass d X K ≤ C * X^(α-1/2+ε)
theorem mass_eq (d : ℕ → ℂ) (hX : 0 < X) (hK : IsCompact K) :
    mass d X K = ∑ n ∈ (finite_points hX hK).toFinset, weight n * ‖d n‖ :=
  finsum_mem_eq_finite_toFinset_sum _ _
theorem test_mass (d : ℕ → ℂ) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) {M : ℝ} (h : ∀ t ∈ K, ‖ψ t‖ ≤ M) :
    ‖test d X ψ‖ ≤ mass d X K * M := by
  rw [test_sum d hX hK hs, mass_eq d hX hK, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun n hn => ?_)
  obtain ⟨hn, ht⟩ := (finite_points hX hK).mem_toFinset.mp hn
  have hw := weight_nonneg hn
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h _ ht) (by positivity)
theorem logAt_rpow (hX : 0 < X) {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (n:ℝ)^α = X^α * exp (α * logAt X n) := by
  rw [mul_comm α, exp_mul, logAt_exp hX hn,
    ← mul_rpow hX.le (by positivity), mul_div_cancel₀ _ hX.ne']
theorem rpow_points (α : ℝ) (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 0 < X → ∀ n ∈ points X K, (n:ℝ)^α ≤ D * X^α := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun t => exp (α*t)) (by fun_prop)
  refine ⟨max D 1, by positivity, fun X hX n hn => ?_⟩
  rw [logAt_rpow hX hn.1, mul_comm]
  gcongr
  exact (le_abs_self _).trans ((hD _ hn.2).trans (le_max_left ..))
theorem log_points (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ n ∈ points X K, log n ≤ D * log X := by
  obtain ⟨D, hD⟩ := hK.bddAbove
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨max D 0 / log 2 + 1, by positivity, fun X hX n hn => ?_⟩
  obtain ⟨hn, ht⟩ := hn
  have ht := (hD ht).trans (le_max_left D 0)
  rw [logAt, log_div (by positivity) (by positivity)] at ht
  have h : max D 0 ≤ max D 0 / log 2 * log X :=
    calc _ = max D 0 / log 2 * log 2 := by field_simp
         _ ≤ _ := by gcongr
  linarith
theorem atom_local (α C : ℝ) (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ n ∈ points X K, ∀ a : ℝ, a ≤ C * (n:ℝ)^α →
      weight n * a ≤ D * X^α * log X / X := by
  obtain ⟨D, hD, h⟩ := rpow_points (α-1) hK
  obtain ⟨E, hE, he⟩ := log_points hK
  refine ⟨E * (max C 1 * D), by positivity, fun X hX n hn a ha => ?_⟩
  have hn' := hn.1
  have hX' : 0 < X := by positivity
  have hL : 0 ≤ log X := log_nonneg (by linarith)
  calc
    _ ≤ weight n * (max C 1 * (n:ℝ)^α) := by
      exact mul_le_mul_of_nonneg_left (ha.trans (by gcongr; exact le_max_left ..)) (weight_nonneg hn')
    _ = log n * (max C 1 * (n:ℝ)^(α-1)) := by rw [weight, rpow_sub_one (by positivity)]; ring
    _ ≤ E * log X * (max C 1 * (D * X^(α-1))) := by
      apply mul_le_mul (he X hX n hn) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (h X hX' n hn) (by positivity)
    _ = _ := by rw [rpow_sub_one hX'.ne']; ring
theorem mass_log (α C : ℝ) (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ → ℂ,
    GrowthAt d α C → mass d X K ≤ D * X^α * log X := by
  obtain ⟨D, hD, h⟩ := atom_local α C hK
  obtain ⟨E, hE, he⟩ := card_points hK
  refine ⟨E*D, by positivity, fun X hX d hg => ?_⟩
  have hX' : 0 < X := by positivity
  have hL : 0 ≤ log X := log_nonneg (by linarith)
  rw [mass_eq d hX' hK]
  calc
    _ ≤ ∑ _n ∈ (finite_points hX' hK).toFinset, D * X^α * log X / X := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finite.mem_toFinset] at hn
      exact h X hX n hn _ (hg n hn.1)
    _ ≤ E * X * (D * X^α * log X / X) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ (finite_points hX' hK)]
      exact mul_le_mul_of_nonneg_right (he X hX') (by positivity)
    _ = _ := by field_simp
theorem absorb_log {X α C ε : ℝ} (hX : 0 < X) (hC : 0 ≤ C) (hε : 0 < ε) :
    C * X^α * log X ≤ C / ε * X^(α+ε) := by
  calc
    _ ≤ C * X^α * (X^ε / ε) := by gcongr; exact log_le_rpow_div hX.le hε
    _ = _ := by rw [rpow_add hX]; ring
theorem mass_local (α C : ℝ) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ → ℂ,
    GrowthAt d α C → mass d X K ≤ D * X^(α+ε) := by
  obtain ⟨D, hD, h⟩ := mass_log α C hK
  exact ⟨D / ε, by positivity, fun X hX d hg =>
    (h X hX d hg).trans (absorb_log (by positivity) hD.le hε)⟩
theorem test_local (α C : ℝ) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ → ℂ, GrowthAt d α C →
    ∀ ψ : ℝ → ℂ, Function.support ψ ⊆ K →
      ∀ M : ℝ, 0 ≤ M → (∀ t ∈ K, ‖ψ t‖ ≤ M) →
        ‖test d X ψ‖ ≤ D * X^(α+ε) * M := by
  obtain ⟨D, hD, h⟩ := mass_local α C hK hε
  exact ⟨D, hD, fun X hX d hg _ hs _ hM hψ =>
    (test_mass d (by positivity) hK hs hψ).trans
      (mul_le_mul_of_nonneg_right (h X hX d hg) hM)⟩
theorem Growth.small (hg : Growth d (α-1/2)) : Small d α := by
  intro K hK ε hε
  obtain ⟨C, _, hg⟩ := hg
  obtain ⟨D, hD, h⟩ := mass_local (α-1/2) C hK hε
  exact ⟨D, hD, fun X hX => h X hX d hg⟩
theorem Small.mild (h : Small d α) : Mild d α := by
  intro K hK ε hε
  obtain ⟨D, hD, h⟩ := h K hK ε hε
  refine ⟨0, D, hD, fun X hX ψ _ hs R hR hψ => ?_⟩
  apply (test_mass d (by positivity) hK hs (M := R)
    (fun _ _ => by simpa using hψ 0 le_rfl _)).trans
  gcongr
  exact h X hX
theorem Mild.add (hd : Mild d α) (he : Mild e α) : Mild (fun n => d n + e n) α := by
  intro K hK ε hε
  obtain ⟨j, D, hD, h⟩ := hd K hK ε hε
  obtain ⟨k, E, hE, h'⟩ := he K hK ε hε
  refine ⟨max j k, D + E, by positivity, fun X hX ψ hψ hs R hR hb => ?_⟩
  rw [test_add d e (by positivity)
    (HasCompactSupport.of_support_subset_isCompact hK hs), add_mul, add_mul]
  apply (norm_add_le ..).trans
  exact add_le_add
    (h X hX ψ hψ hs R hR (fun i hi => hb i (hi.trans (le_max_left ..))))
    (h' X hX ψ hψ hs R hR (fun i hi => hb i (hi.trans (le_max_right ..))))
theorem Growth.of_eventually_zero (h : ∀ᶠ n in cofinite, d n = 0) (α : ℝ) : Growth d α := by
  apply Growth.of_eventually (C := 0)
  filter_upwards [h] with n hn
  simp [hn]
theorem Mild.congr_eventually (hd : Mild d α) (h : ∀ᶠ n in cofinite, d n = e n) :
    Mild e α := by
  have he : Growth (fun n => e n - d n) (α-1/2) :=
    Growth.of_eventually_zero (h.mono fun n hn => sub_eq_zero.mpr hn.symm) _
  simpa only [add_sub_cancel] using hd.add he.small.mild
end CurveBSD.BSDSpec.Trace.Sums
end
end
-- BSDSpec.Trace.Est.Trigger
section
open Filter
noncomputable section
namespace CurveBSD
namespace BSDSpec.Trace.Est
open Sums Real MeasureTheory Filter
open BSD.P7
lemma test_scale (c : ℕ → ℂ) (X : ℝ) (z : ℂ) (ψ : ℝ → ℂ) :
    test c X (fun t => z * ψ t) = z * test c X ψ := by
  rw [test, test, mul_finsum_mem]
  exact finsum_mem_congr rfl (fun _ _ => mul_left_comm _ _ _)
def fee (u : ℕ) (C : ℝ) : ℝ := max (max C (C^2)) (2*(u+1))
lemma fee_one_le (u : ℕ) (C : ℝ) : 1 ≤ fee u C :=
  le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) u])
variable {real : Prop} {u : ℕ} {w s : Fin u → ℝ}
  {C X a b : ℝ} {c : ℕ → ℂ}
def Accurate (c : ℕ → ℂ) (real : Prop) (X a b : ℝ) (w s : Fin u → ℝ) (C : ℝ) :=
  ∀ ψ : ℝ → ℂ, Ready real u C (X ^ b) ψ →
    (real → ∀ j, (jet c X a ψ j).im = 0) ∧
    ∀ i, 0 < w i → ∀ t : ℝ, |t| ≤ 1 →
    ‖test c X (fun r => ψ (r - log (1 + t/X^a))) -
      ∑ j : Fin u, jet c X a ψ j.val * (t : ℂ) ^ j.val‖ ≤ X ^ (s i - 2)
lemma Ready.scale {Y : ℝ} {ψ : ℝ → ℂ} (h : Ready real u C Y ψ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz' : real → z.im = 0) :
    Ready real u C Y (fun t => z * ψ t) where
  smooth := contDiff_const.mul h.smooth
  supp := fun _ ht => h.supp (right_ne_zero_of_mul ht)
  im := fun r t => by simp [Complex.mul_im, hz' r, h.im r t]
  sup j hj t := by
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h.sup j hj t)
  ltwo := by
    simp_rw [l2, norm_mul, mul_pow, integral_const_mul,
      sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _)]
    exact (mul_le_of_le_one_left (sqrt_nonneg _) hz).trans h.ltwo
private lemma ready_zero (real : Prop) (u : ℕ) (hC : 0 ≤ C) {Y : ℝ} (hY : 0 ≤ Y) :
    Ready real u C Y (fun _ => 0) where
  smooth := contDiff_const
  supp := by simp
  im := by simp
  sup j _ t := by simp; positivity
  ltwo := by simpa [l2]
private structure HitRow (c : ℕ → ℂ) (real : Prop) (X a b : ℝ)
    (w s : Fin u → ℝ) (C : ℝ) (i : Fin u) (p : Fin u → ℂ) (ψ : ℝ → ℂ) : Prop where
  diagonal : p i = 1
  norm : ∀ j, ‖p j‖ ≤ 1
  small : ∀ j, 0 < w j → i ≠ j → ‖p j‖ ≤ tolerance u
  dormant : ¬ 0 < w i → ∀ j, p j = if i = j then 1 else 0
  im : real → ∀ j, (p j).im = 0
  ready : Ready real u C (X ^ b) ψ
  response : 0 < w i → ∀ t : ℝ, |t| ≤ 1 →
    ‖X ^ (-s i) • test c X (fun r => ψ (r - log (1 + t/X^a))) -
      ∑ j, p j * (t : ℂ) ^ j.val‖ ≤ X ^ (-(2:ℝ))
private lemma get_row (hC : 0 ≤ C) (hX : 0 < X)
    (h : Hits c real X a b w s C) (ha : Accurate c real X a b w s C) (i : Fin u) :
    ∃ p ψ, HitRow c real X a b w s C i p ψ := by
  by_cases hi : ¬ 0 < w i
  · refine ⟨fun j => if i = j then 1 else 0, _, by simp,
      fun _ => by split <;> simp, fun j _ hij => by simpa [hij] using (tolerance_pos u).le,
      fun _ _ => rfl, fun _ _ => by split <;> simp, ready_zero _ _ hC (by positivity),
      fun hp => False.elim (hi hp)⟩
  obtain ⟨ψ, hψ, hlo, hmax, hsmall⟩ := h i (not_not.mp hi)
  obtain ⟨hr, hres⟩ := ha ψ hψ
  let z := jet c X a ψ i
  have hz : 0 < ‖z‖ := (rpow_pos_of_pos hX _).trans_le hlo
  let k := ((X ^ s i : ℝ) : ℂ) / z
  have hk : ‖k‖ ≤ 1 := by
    unfold k
    rw [norm_div, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hz).mpr hlo
  have hk' (r : real) : k.im = 0 := by simp [k, Complex.div_im, z, hr r]
  refine ⟨fun j => jet c X a ψ j.val / z, _,
    div_self (norm_pos_iff.mp hz), fun j => ?_, fun j hj hij => ?_,
    fun hn => False.elim (hi hn),
    fun r j => by simp [Complex.div_im, z, hr r], hψ.scale hk hk',
    fun hp t ht => ?_⟩
  · rw [norm_div]; exact (div_le_one hz).mpr (hmax j)
  · rw [norm_div]; exact (div_le_iff₀ hz).mpr (hsmall j hj hij)
  · have kk : ((X ^ (-s i) : ℝ) : ℂ) * k = z⁻¹ := by
      unfold k
      rw [div_eq_mul_inv, ← mul_assoc, ← Complex.ofReal_mul, ← rpow_add hX]
      simp
    rw [test_scale, Complex.real_smul, ← mul_assoc, kk]
    simp_rw [div_eq_inv_mul _ z, mul_assoc, ← Finset.mul_sum]
    rw [← mul_sub, norm_mul, norm_inv, ← div_eq_inv_mul]
    apply (div_le_iff₀ hz).mpr
    refine (hres i hp t ht).trans ?_
    rw [sub_eq_add_neg, add_comm, rpow_add hX]
    gcongr
lemma trigger (hC : 0 ≤ C) (hX : 1 ≤ X) (hu : 0 < u) (hb : b ≤ a)
    (h : Hits c real X a b w s C) (ha : Accurate c real X a b w s C) :
    Kicks real w s X (X^a) (fee u C) (test c X) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  choose f ψ hf using get_row hC hX0 h ha
  let P : Matrix (Fin u) (Fin u) ℂ := .of f
  obtain ⟨Q,h1,h2,hq⟩ := pivot P (fun i => 0 < w i)
    (fun i => (hf i).dormant) (fun i => (hf i).norm)
    (fun i => (hf i).diagonal) (fun i j _ => (hf i).small j)
  have hr (r : real) (i j) : (P i j).im = 0 := (hf i).im r j
  have hc : C ≤ fee u C := le_max_of_le_left (le_max_left ..)
  have ready (i) : Ready real u (fee u C) (X ^ a) (ψ i) :=
    (hf i).ready.mono hC hc (by positivity) (by gcongr)
  refine ⟨P, Q, ψ, h1, h2,
    fun i j => ((hf i).norm j).trans (fee_one_le u C),
    fun i j => (hq i j).trans (le_max_right ..), hr,
    fun r => pivot_real h1 h2 (hr r), fun r i => (ready i).im r,
    fun i => (ready i).supp, ?_, ?_, ?_, ?_⟩
  · intro i t
    simpa [sqrt_eq_rpow] using (ready i).sup 0 (Nat.zero_le _) t
  · intro i
    refine le_trans ?_ (le_max_of_le_left (le_max_right ..))
    exact (sqrt_le_iff.mp (hf i).ready.ltwo).2
  · intro i x y
    rw [dist_eq_norm, dist_eq_norm]
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (ready i).smooth.differentiable (by simp) _)
      _ (Set.mem_univ _) (Set.mem_univ _)
    intro t _
    have hpow : (X ^ a) ^ ((1:ℕ)+1/2 : ℝ) = √(X ^ a) * X ^ a := by
      rw [rpow_add (by positivity), sqrt_eq_rpow, Nat.cast_one, rpow_one, mul_comm]
    simpa [← hpow] using (ready i).sup 1 hu t
  · intro i hi t ht
    exact ((hf i).response hi t ht).trans (le_mul_of_one_le_left (by positivity) (fee_one_le u C))
end BSDSpec.Trace.Est
namespace BSDSpec.Trace.Est
open Sums Real MeasureTheory Filter
open Finset
open scoped ComplexConjugate
variable {c : ℕ → ℂ} {X a b C : ℝ}
  {ψ : ℝ → ℂ} {K : Set ℝ}
lemma supp_D (hK : IsCompact K) (h : Function.support ψ ⊆ K) (j : ℕ) :
    Function.support (iteratedDeriv j ψ) ⊆ K := by
  refine (subset_tsupport _).trans ?_
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hK.isClosed.closure_subset_iff.mpr h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih
section
variable (L : ℂ →L[ℝ] ℂ)
lemma D_map (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (j : ℕ) :
    iteratedDeriv j (L ∘ ψ) = L ∘ iteratedDeriv j ψ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    ext1 y
    exact (L.hasFDerivAt.comp_hasDerivAt y (h.differentiable_iteratedDeriv _
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) y).hasDerivAt).deriv
lemma supp_map (h : Function.support ψ ⊆ K) : Function.support (L ∘ ψ) ⊆ K :=
  (Function.support_comp_subset (map_zero _) _).trans h
lemma test_map (hc : ∀ n, (c n).im = 0) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) :
    test c X (L ∘ ψ) = L (test c X ψ) := by
  rw [test_sum _ hX hK (supp_map L hs), test_sum _ hX hK hs, map_sum]
  refine sum_congr rfl fun n _ => ?_
  have : c n = ↑(c n).re := Complex.ext rfl (hc n)
  rw [this, ← Complex.ofReal_mul, ← Complex.real_smul, ← Complex.real_smul, map_smul]
  rfl
lemma tilt_map (hc : ∀ n, (c n).im = 0) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (j : ℕ) :
    tilt c X (L ∘ ψ) j = L (tilt c X ψ j) := by
  rw [tilt, D_map L hψ, test_map L hc hX hK (supp_D hK hs j)]
  rfl
end
lemma jet_real (hc : ∀ n, (c n).im = 0) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hr : ∀ t, (ψ t).im = 0)
    (j : ℕ) :
    (jet c X a ψ j).im = 0 := by
  have ht (i : ℕ) : conj (tilt c X ψ i) = tilt c X ψ i := by
    let L := Complex.conjCLE.toContinuousLinearMap
    have : L ∘ ψ = ψ := funext fun t => Complex.conj_eq_iff_im.mpr (hr t)
    change L _ = _
    rw [← tilt_map L hc hX hK hs hψ, this]
  rw [← Complex.conj_eq_iff_im]
  simp [jet, ht]
private def outer (C : ℝ) := Set.Icc (-C-1) (C+1)
private lemma supp_shift {x : ℝ} (hs : Function.support ψ ⊆ Set.Icc (-C) C) (hx : |x| ≤ 1/2) :
    Function.support (fun r => ψ (r - log (1+x))) ⊆ outer C := by
  intro y hy
  obtain ⟨lo,hi⟩ := hs (a := y - log (1+x)) hy
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have hp : 0 < 1+x := by linarith
  have : (1+x)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hp]; linarith
  constructor
  · linarith [one_sub_inv_le_log_of_pos hp]
  · linarith [log_le_sub_one_of_pos hp]
private lemma poly_sum (hX : 0 < X) (hK : IsCompact K) (hs : Function.support ψ ⊆ K)
    (u : ℕ) (a t : ℝ) :
    ∑ j : Fin u, jet c X a ψ j.val * (t : ℂ) ^ j.val =
      ∑ n ∈ (finite_points hX hK).toFinset, (weight n : ℂ) * c n *
        logPoly u ψ (logAt X n) (t / X^a) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => jet c X a ψ j * (t : ℂ)^j)]
  unfold logPoly
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [jet, tilt, test_sum _ hX hK (supp_D hK hs _), mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [logCoeff, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← rpow_neg hX.le, Complex.ofReal_mul, mul_pow]
  ring
variable {u : ℕ}
private lemma err_sum (hX : 0 < X) (hs : Function.support ψ ⊆ Set.Icc (-C) C)
    {t R : ℝ} (hx : |t / X^a| ≤ 1/2)
    (err : ∀ y, ‖ψ (y - log (1+t/X^a)) - logPoly u ψ y (t/X^a)‖ ≤ R) :
    ‖test c X (fun y => ψ (y - log (1+t/X^a))) -
      ∑ j : Fin u, jet c X a ψ j.val * (t : ℂ) ^ j.val‖ ≤ mass c X (outer C) * R := by
  have hk : IsCompact (outer C) := isCompact_Icc
  have hs' : Function.support ψ ⊆ outer C :=
    hs.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  rw [test_sum _ hX hk (supp_shift hs hx), poly_sum hX hk hs', mass_eq _ hX hk,
    sum_mul, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun n hn => ?_
  have hw := weight_nonneg ((finite_points hX hk).mem_toFinset.mp hn).1
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (err _) (by positivity)
lemma accurate {α d Z : ℝ} {w s : Fin u → ℝ} (h : Budget α Z d a b w s)
    (hC : 0 < C) (D : ℝ) (real : Prop) :
    ∀ᶠ X : ℝ in atTop, ∀ c, GrowthAt c α D → (real → ∀ n, (c n).im = 0) →
      Accurate c real X a b w s C := by
  obtain ⟨B,hB,hrem⟩ := logRemainder h.many
  obtain ⟨A,hA,hmass⟩ := mass_local α D
    (show IsCompact (outer C) from isCompact_Icc) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop h.apos).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (A*B*C)] with X hX hXa hbig
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 < X := by positivity
  intro c hg hr ψ hp
  refine ⟨fun r => jet_real (hr r) h0 isCompact_Icc hp.supp hp.smooth (hp.im r), ?_⟩
  intro i hi t ht
  have sup (j : ℕ) (hj : j ≤ u) (y) :
      ‖iteratedDeriv j ψ y‖ ≤ C * (X ^ b) ^ ((u:ℝ)+1/2) := by
    refine (hp.sup j hj y).trans ?_
    have : 1 ≤ X ^ b := one_le_rpow h1 h.bpos.le
    gcongr
  have hxe : |t / X^a| ≤ X ^ (-a) := by
    rw [rpow_neg h0.le, abs_div, abs_of_pos (rpow_pos_of_pos h0 a), ← one_div]
    gcongr
  have hx : |t / X^a| ≤ 1/2 := hxe.trans (by rw [rpow_neg h0.le, ← one_div]; gcongr)
  refine (err_sum h0 hp.supp hx (hrem hp.smooth sup hx)).trans ?_
  calc
    _ ≤ (A * X ^ (α+1/2)) * (B * (C * (X ^ b) ^ ((u:ℝ)+1/2)) * (X ^ (-a)) ^ u) := by
      apply mul_le_mul (hmass X hX c hg) _ (by positivity) (by positivity)
      gcongr
    _ = A*B*C * X ^ (α+1/2 + b*(u+1/2) + -a*u) := by
      rw [rpow_add h0 (_ + _) _, rpow_add h0 (α+1/2) (b*_),
        rpow_mul h0.le, rpow_mul_natCast h0.le]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hbig (by positivity)).trans ?_
      nth_rw 1 [← rpow_one X]
      rw [← rpow_add h0]
      exact rpow_le_rpow_of_exponent_le h1 (by linarith [h.target i hi, h.depth, h.gap])
end BSDSpec.Trace.Est
end CurveBSD
end
end

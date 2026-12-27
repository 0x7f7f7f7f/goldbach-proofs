import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Metric
noncomputable section
namespace TrEstimate


private lemma inside {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c w : ℂ} {r M : ℝ}
    (hr : 0 < r) (h : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) (hw : dist w c ≤ r) :
    ‖f w‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall (x := c) (r := r))
    hf.diffContOnCl ?_ (subset_closure (mem_closedBall.mpr hw))
  rwa [frontier_closedBall _ hr.ne']

-- Strip off one zero at a time. On the outer circle each factor has
-- modulus at least 8, while at the sample point it has modulus at most 4.
private lemma zeros {c w : ℂ} (hw : dist w c ≤ 1) (x : ℕ → ℂ) (n : ℕ)
    (hx : ∀ i < n, dist (x i) c ≤ 3) (hin : ∀ i < n, ∀ j < n, i ≠ j → x i ≠ x j)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hz : ∀ i < n, f (x i) = 0)
    {M : ℝ} (hb : ∀ z ∈ sphere c 11, ‖f z‖ ≤ M) :
    ‖f w‖ * 2 ^ n ≤ M := by
  induction n generalizing f M with
  | zero =>
    simpa using inside hf (by norm_num) hb (show dist w c ≤ 11 by linarith)
  | succ n ih =>
    let g := dslope f (x n)
    have hg : Differentiable ℂ g := fun z => ((hf.analyticAt z).dslope (x n)).differentiableAt
    have he (z : ℂ) : (z - x n) * g z = f z := by
      simpa only [smul_eq_mul, hz n (Nat.lt_succ_self n), sub_zero, g] using
        sub_smul_dslope f (x n) z
    have hn := hx n (Nat.lt_succ_self n)
    have hgz : ∀ i < n, g (x i) = 0 := by
      intro i hi
      have hne := hin i (by omega) n (by omega) hi.ne
      exact (mul_eq_zero.mp ((he _).trans (hz i (by omega)))).resolve_left (sub_ne_zero.mpr hne)
    have hgb : ∀ z ∈ sphere c 11, ‖g z‖ ≤ M / 8 := by
      intro z h
      have hd : 8 ≤ ‖z - x n‖ := by
        rw [← dist_eq_norm_sub]
        linarith [mem_sphere.mp h, dist_triangle z (x n) c]
      have hi := hb z h
      rw [← he z, norm_mul] at hi
      linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (g z))]
    have hrec := ih (fun i hi => hx i (by omega))
      (fun i hi j hj => hin i (by omega) j (by omega)) hg hgz hgb
    have hd : ‖w - x n‖ ≤ 4 := by
      rw [← dist_eq_norm_sub]
      linarith [dist_triangle_right w (x n) c]
    rw [← he w, norm_mul, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ ‖g w‖ * 2 ^ n by positivity)]


-- The two sides of a point on an equally spaced grid give two factorials.
private lemma gapProd (m i : ℕ) (hi : i ≤ m) :
    (∏ j ∈ (range (m + 1)).erase i, |(i : ℝ) - j|) =
      (i.factorial : ℝ) * (m - i).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  let g (j : ℕ) := if j = i then (1 : ℝ) else |(i : ℝ) - j|
  have hl : (∏ j ∈ range i, g j) = (i.factorial : ℝ) := by
    rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    have he : (i : ℝ) - ↑(i - 1 - j) = ↑(j + 1 : ℕ) := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show i = j + 1 + (i - 1 - j) by omega)
    simp only [g, ite_eq_right (show i - 1 - j ≠ i by omega), he, Nat.abs_cast]
  have hu : (∏ j ∈ range (k + 1), g (i + j)) = (k.factorial : ℝ) := by
    rw [prod_range_succ', show g (i + 0) = 1 by simp [g], mul_one,
      ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j _
    rw [show g (i + (j + 1)) = |(i : ℝ) - ↑(i + (j + 1) : ℕ)| by
      simp only [g, ite_eq_right (show i + (j + 1) ≠ i by omega)]]
    rw [Nat.cast_add, sub_add_cancel_left, abs_neg, Nat.abs_cast]
  calc
    _ = ∏ j ∈ (range (i + k + 1)).erase i, g j := by
      exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
    _ = _ := by
      rw [prod_erase _ (show g i = 1 by simp [g]), Nat.add_assoc, prod_range_add, hl, hu,
        Nat.add_sub_cancel_left]


private lemma factorialBound (m i : ℕ) :
    (m : ℝ) ^ i ≤ 3 ^ m * (i.factorial : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < i.factorial)).mp
  apply (Real.pow_div_factorial_le_exp m (by positivity) i).trans
  calc
    Real.exp m = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _

private lemma denom {x : ℕ → ℂ} {c : ℂ} {m : ℕ} (hm : 0 < (m : ℝ))
    (hx : ∀ i ≤ m, dist (x i) c = 2 + (i : ℝ) / m) (i : ℕ) (hi : i ≤ m) :
    1 ≤ 9 ^ m * ∏ j ∈ (range (m + 1)).erase i, ‖x i - x j‖ := by
  have hcard : ((range (m + 1)).erase i).card = m := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)), card_range]
    rfl
  have h : (∏ j ∈ (range (m+1)).erase i, |(i : ℝ) - j|) ≤
      ∏ j ∈ (range (m+1)).erase i, ((m : ℝ) * ‖x i - x j‖) := by
    refine prod_le_prod₀ (fun j _ => abs_nonneg _) ?_
    intro j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
    have hjd := abs_dist_sub_le (x i) (x j) c
    rw [hx i hi, hx j hj', add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hm,
      dist_eq_norm_sub] at hjd
    rw [mul_comm]
    exact (div_le_iff₀ hm).mp hjd
  rw [gapProd _ _ hi, prod_mul_distrib, prod_const, hcard] at h
  apply le_of_mul_le_mul_left _ (pow_pos hm m)
  calc
    (m : ℝ) ^ m * 1 = (m : ℝ) ^ i * (m : ℝ) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi, mul_one]
    _ ≤ (3 ^ m * (i.factorial : ℝ)) * (3 ^ m * ((m-i).factorial : ℝ)) :=
      mul_le_mul (factorialBound _ _) (factorialBound _ _) (by positivity) (by positivity)
    _ = 9 ^ m * ((i.factorial : ℝ) * (m-i).factorial) := by
      rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      rw [mul_left_comm ((m : ℝ) ^ m)]
      exact mul_le_mul_of_nonneg_left h (by positivity)


private def basis (x : ℕ → ℂ) (m i : ℕ) (z : ℂ) :=
  ∏ j ∈ (range (m+1)).erase i, (z - x j) / (x i - x j)

private lemma basisBound {x : ℕ → ℂ} {c : ℂ} {m : ℕ} (hm : 0 < (m : ℝ))
    (hx : ∀ i ≤ m, dist (x i) c = 2 + (i : ℝ) / m) (i : ℕ) (hi : i ≤ m)
    {z : ℂ} (hz : dist z c ≤ 11) :
    ‖basis x m i z‖ ≤ (2 ^ m : ℝ) ^ 7 := by
  let S := (range (m + 1)).erase i
  have hs : S.card = m := by
    unfold S
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)),
      card_range]
    rfl
  have hnum : (∏ j ∈ S, ‖z - x j‖) ≤ 14 ^ m := by
    calc
      _ ≤ ∏ _j ∈ S, (14 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        intro j hj
        have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
        have hd := (div_le_one hm).mpr (show (j : ℝ) ≤ m by exact_mod_cast hj')
        rw [← dist_eq_norm_sub]
        linarith [dist_triangle_right z (x j) c, hx j hj']
      _ = _ := by rw [prod_const, hs]
  have hden : 1 ≤ 9 ^ m * ∏ j ∈ S, ‖x i - x j‖ := denom hm hx i hi
  have hp : 0 < ∏ j ∈ S, ‖x i - x j‖ := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 9 ^ m) hh]
  rw [basis, prod_div_distrib, norm_div, norm_prod, norm_prod]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ 14 ^ m := hnum
    _ = 14 ^ m * (1 : ℝ) := (mul_one _).symm
    _ ≤ 14 ^ m * (9 ^ m * ∏ j ∈ S, ‖x i - x j‖) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_pow, ← pow_mul, Nat.mul_comm m, pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hp.le

-- Subtract the Lagrange polynomial through the small values and apply
-- the preceding zero estimate to the remainder.
set_option maxHeartbeats 800000 in
private lemma interpolation {x : ℕ → ℂ} {c w : ℂ} {m : ℕ} (hm : 0 < (m : ℝ))
    (hx : ∀ i ≤ m, dist (x i) c = 2 + (i : ℝ) / m) (hw : dist w c ≤ 1)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsmall : ∀ i ≤ m, ‖f (x i)‖ * (2 ^ m : ℝ) ^ 9 ≤ 1)
    {M : ℝ} (hb : ∀ z ∈ sphere c 11, ‖f z‖ ≤ M) :
    ‖f w‖ * (2 ^ m : ℝ) ≤ M + 2 := by
  let P (z : ℂ) := ∑ i ∈ range (m+1), f (x i) * basis x m i z
  have hdiff : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun i _ => (differentiable_const _).mul ?_
    exact Differentiable.fun_finsetProd fun j _ =>
      (differentiable_id.sub (differentiable_const (x j))).div_const _
  have hin : ∀ i < m+1, ∀ j < m+1, i ≠ j → x i ≠ x j := by
    intro i hi j hj hne he
    have heq := (hx i (by omega)).symm.trans ((congrArg (fun t => dist t c) he).trans
      (hx j (by omega)))
    have he' := (div_left_inj₀ hm.ne').mp (add_left_cancel heq)
    exact hne (by exact_mod_cast he')
  have hz : ∀ i < m+1, (f - P) (x i) = 0 := by
    intro i hi
    rw [Pi.sub_apply, sub_eq_zero]
    unfold P
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [basis, prod_eq_one, mul_one]
      intro j hj
      exact div_self (sub_ne_zero.mpr
        (hin i hi j (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm))
    · intro j _ hji
      rw [basis, prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_range.mpr hi⟩), mul_zero]
      rw [sub_self, zero_div]
  have hP (z : ℂ) (hz' : dist z c ≤ 11) : ‖P z‖ * 2 ^ m ≤ 1 := by
    have hpow : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ m)
    unfold P
    rw [mul_assoc, one_mul]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity :
      (0 : ℝ) ≤ 2 ^ m * 2 ^ m)).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ range (m + 1), (1 : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [norm_mul]
        calc
          _ ≤ ‖f (x i)‖ * (2 ^ m : ℝ) ^ 7 * (2 ^ m * 2 ^ m) := by
            gcongr
            exact basisBound hm hx i hi' hz'
          _ = ‖f (x i)‖ * (2 ^ m : ℝ) ^ 9 := by ring
          _ ≤ 1 := hsmall i hi'
      _ ≤ _ := by simpa using hpow
  have hrec := zeros hw x (m+1) (by
    intro i hi
    have hi' := Nat.le_of_lt_succ hi
    rw [hx i hi']
    linarith [(div_le_one hm).mpr (show (i : ℝ) ≤ m by exact_mod_cast hi')])
    hin (hf.sub hdiff) hz (M := M+1) (by
      intro z h
      have hp := hP z (mem_sphere.mp h).le
      have hle : ‖P z‖ ≤ 1 := by
        exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans hp
      exact (norm_sub_le _ _).trans (add_le_add (hb z h) hle))
  rw [Pi.sub_apply, pow_succ] at hrec
  have ht := norm_add_le (f w - P w) (P w)
  rw [sub_add_cancel] at ht
  have hpos : 0 ≤ ‖f w - P w‖ * 2 ^ m := by positivity
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 ^ m), hP w (by linarith)]


-- If every radius were bad, take one small value at each grid radius.
-- Choosing the grid size logarithmic in K contradicts the large sample.
private lemma goodCircle {c w : ℂ} {K : ℝ} (hk : 2 ≤ K)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ sphere c 11, ‖f z‖ ≤ K)
    (hw : dist w c ≤ 1) (hl : 1 ≤ ‖f w‖ * K) :
    ∃ r : ℝ, 2 ≤ r ∧ r ≤ 3 ∧ ∀ z ∈ sphere c r, 1 ≤ ‖f z‖ * K ^ 45 := by
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_pow₀ hk1 (n := 4)) (by norm_num : (1 : ℝ) < 2)
  let m := n + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have hm' : (2 : ℝ)^m ≤ K^5 := by
    unfold m
    rw [pow_succ, show K^5 = K^4 * K by ring]
    exact mul_le_mul hn hk (by norm_num) (by positivity)
  by_contra! h
  have hp (i : ℕ) : ∃ z : ℂ, i ≤ m →
      dist z c = 2 + (i : ℝ) / m ∧ ‖f z‖ * (2 ^ m : ℝ) ^ 9 ≤ 1 := by
    by_cases hi : i ≤ m
    · have hi' := (div_le_one hm).mpr (show (i : ℝ) ≤ m by exact_mod_cast hi)
      obtain ⟨z, hz, hsmall⟩ := h (2 + (i : ℝ) / m)
        (le_add_of_nonneg_right (by positivity)) (by linarith)
      refine ⟨z, fun _ => ⟨mem_sphere.mp hz, le_trans ?_ hsmall.le⟩⟩
      rw [show K ^ 45 = (K ^ 5) ^ 9 by rw [← pow_mul]]
      gcongr
    · exact ⟨c, fun hh => (hi hh).elim⟩
  let x i := (hp i).choose
  have hxi (i : ℕ) (hi : i ≤ m) := (hp i).choose_spec hi
  have hbound := interpolation (x := x) hm (fun i hi => (hxi i hi).1)
    hw hf (fun i hi => (hxi i hi).2) hb
  have hlt : K + 2 < K ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ K^2 by nlinarith) hk0.le]
  have hbig : K ^ 3 ≤ ‖f w‖ * 2 ^ m := by
    calc
      _ ≤ ‖f w‖ * K * K ^ 3 := le_mul_of_one_le_left (by positivity) hl
      _ = ‖f w‖ * K ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn'.le (norm_nonneg _)
  exact (not_le.mpr hlt) (hbig.trans hbound)


-- Control the quotient only on the circle. The difference V - a U
-- satisfies the maximum modulus estimate even at interior zeros of U.
private lemma ratio {U V : ℂ → ℂ} (hU : Differentiable ℂ U) (hV : Differentiable ℂ V)
    {c : ℂ} {r K δ : ℝ} (hr : 2 ≤ r) (hr' : r ≤ 3) (hk : 0 < K) (hd : 0 ≤ δ)
    (hl : ∀ z ∈ sphere c r, 1 ≤ ‖U z‖ * K ^ 45)
    (hW : ∀ z ∈ sphere c r, ‖U z * deriv V z - V z * deriv U z‖ ≤ δ) :
    ∃ a : ℂ, ∀ z ∈ sphere c r, ‖(V / U) z - a‖ ≤ 12 * K ^ 90 * δ := by
  have hr0 : 0 ≤ r := by linarith
  let g := (V / U) ∘ circleMap c r
  have hg (t : ℝ) : DifferentiableAt ℝ g t ∧ ‖deriv g t‖ ≤ δ * (K ^ 45) ^ 2 * 3 := by
    let z := circleMap c r t
    have hz : z ∈ sphere c r := circleMap_mem_sphere c hr0 t
    have hl' := hl z hz
    have hne : U z ≠ 0 := by
      intro he
      norm_num [he] at hl'
    have hu : ‖U z‖⁻¹ ≤ K ^ 45 := (inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr hne)).mpr hl'
    have hder := (((hV z).hasDerivAt.div (hU z).hasDerivAt hne).comp t
      (hasDerivAt_circleMap c r t))
    refine ⟨hder.differentiableAt, ?_⟩
    unfold g
    rw [hder.deriv, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I,
      norm_circleMap_zero, abs_of_nonneg hr0, mul_one, div_eq_mul_inv, ← inv_pow,
      mul_comm (deriv V z) (U z)]
    exact mul_le_mul (mul_le_mul (hW z hz) (pow_le_pow_left₀ (by positivity) hu 2)
      (by positivity) hd) hr' hr0 (by positivity)
  refine ⟨g 0, ?_⟩
  intro z hz
  let t := (z - c).arg
  have he : circleMap c r t = z := by
    have hn : ‖z - c‖ = r := by rw [← dist_eq_norm_sub, mem_sphere.mp hz]
    have hsub : circleMap c r t - c = z - c := by
      rw [circleMap_sub_center, ← hn, circleMap_zero_norm_arg]
    exact sub_left_inj.mp hsub
  have ht : ‖t - 0‖ ≤ 4 := by
    rw [sub_zero, Real.norm_eq_abs]
    exact (Complex.abs_arg_le_pi _).trans Real.pi_le_four
  have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).1) (fun t _ => (hg t).2) (Set.mem_univ 0) (Set.mem_univ t)
  have hgt : g t = (V / U) z := by simp only [g, Function.comp_apply, he]
  rw [hgt] at hmv
  exact hmv.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))


private lemma approxDisk {U V : ℂ → ℂ} (hU : Differentiable ℂ U) (hV : Differentiable ℂ V)
    {c w : ℂ} {K δ : ℝ} (hk : 2 ≤ K) (hd : 0 ≤ δ)
    (hb : ∀ z, dist z c ≤ 11 → ‖U z‖ ≤ K)
    (hw : dist w c ≤ 1) (hl : 1 ≤ ‖U w‖ * K)
    (hW : ∀ z, dist z c ≤ 3 → ‖U z * deriv V z - V z * deriv U z‖ ≤ δ) :
    ∃ a : ℂ, ∀ z, dist z c ≤ 2 → ‖V z - a * U z‖ ≤ 12 * K ^ 91 * δ := by
  have hk0 : 0 < K := by linarith
  obtain ⟨r, hr, hr', hc⟩ := goodCircle hk hU (fun z hz => hb z (mem_sphere.mp hz).le) hw hl
  obtain ⟨a, ha⟩ := ratio hU hV hr hr' hk0 hd hc
    (fun z hz => hW z ((mem_sphere.mp hz).le.trans hr'))
  refine ⟨a, fun z hz => inside (f := fun t => V t - a * U t)
    (hV.sub (hU.const_mul a)) (by linarith : 0 < r) ?_ (hz.trans hr)⟩
  intro t ht
  have hne : U t ≠ 0 := by
    intro he
    have hh := hc t ht
    norm_num [he] at hh
  have he : V t - a * U t = ((V / U) t - a) * U t := by
    rw [Pi.div_apply, sub_mul, div_mul_cancel₀ _ hne]
  change ‖V t - a * U t‖ ≤ _
  rw [he, norm_mul]
  have ht' := mem_sphere.mp ht
  exact (mul_le_mul (ha t ht) (hb t (by linarith)) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

private def height (t : ℝ) : ℂ := Complex.I * t

private lemma height_dist (t s : ℝ) : dist (height t) (height s) = |t - s| := by
  rw [dist_eq_norm_sub, height, height, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

-- Consecutive disks contain the same large sample, so the differences
-- of the local constants add along the chain.
set_option maxHeartbeats 600000 in
private lemma glue {U V : ℂ → ℂ} {K E : ℝ} (hk : 2 ≤ K) (hE : 0 ≤ E)
    {T : ℕ} (hb : ∀ t, ‖U (height t)‖ ≤ K)
    (hsample : ∀ j : ℕ, j ≤ T → ∃ w, dist w (height j) ≤ 1 ∧ 1 ≤ ‖U w‖ * K)
    (hloc : ∀ j : ℕ, j ≤ T → ∃ a : ℂ, ∀ z, dist z (height j) ≤ 2 → ‖V z - a * U z‖ ≤ E) :
    ∃ a : ℂ, ∀ t : ℝ, 0 ≤ t → t ≤ T → ‖V (height t) - a * U (height t)‖ ≤
      E + T * (2 * E * K) * K := by
  have hk0 : 0 ≤ K := by linarith
  obtain ⟨a, ha⟩ := hloc 0 (Nat.zero_le _)
  have step (j : ℕ) (hj : j ≤ T) :
      ∃ b : ℂ, (∀ z, dist z (height j) ≤ 2 → ‖V z - b * U z‖ ≤ E) ∧
        ‖b - a‖ ≤ j * (2 * E * K) := by
    induction j with
    | zero => exact ⟨a, ha, by simp⟩
    | succ j ih =>
      obtain ⟨b, hb', hab⟩ := ih (by omega)
      obtain ⟨d, hd⟩ := hloc (j+1) hj
      obtain ⟨w, hw, hl⟩ := hsample j (by omega)
      have hdist : dist w (height (↑(j+1 : ℕ))) ≤ 2 := by
        apply (dist_triangle w (height j) _).trans
        rw [height_dist, Nat.cast_succ, sub_add_cancel_left, abs_neg, abs_one]
        linarith
      have hdiff : ‖d - b‖ * ‖U w‖ ≤ 2 * E := by
        rw [← norm_mul, show (d-b)*U w = (V w - b * U w) - (V w - d * U w) by ring]
        exact (norm_sub_le _ _).trans ((add_le_add (hb' w (by linarith)) (hd w hdist)).trans_eq
          (by ring))
      have hdb : ‖d - b‖ ≤ 2 * E * K := by
        calc
          _ ≤ ‖d - b‖ * (‖U w‖ * K) := le_mul_of_one_le_right (norm_nonneg _) hl
          _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdiff hk0
      refine ⟨d, hd, ?_⟩
      have htri := norm_add_le (d - b) (b - a)
      rw [sub_add_sub_cancel] at htri
      rw [Nat.cast_succ]
      exact htri.trans ((add_le_add hdb hab).trans_eq (by ring))
  refine ⟨a, ?_⟩
  intro t ht ht'
  let j := ⌊t⌋₊
  have hj : (j : ℝ) ≤ t := Nat.floor_le ht
  have hjT : (j : ℝ) ≤ T := hj.trans ht'
  obtain ⟨b, hb', hab⟩ := step j (by exact_mod_cast hjT)
  have hdist : dist (height t) (height j) ≤ 2 := by
    rw [height_dist, abs_of_nonneg (sub_nonneg.mpr hj)]
    have he : t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  rw [show V (height t) - a * U (height t) =
    (V (height t) - b * U (height t)) + (b - a) * U (height t) by ring]
  apply (norm_add_le _ _).trans
  refine add_le_add (hb' _ hdist) ?_
  rw [norm_mul]
  exact mul_le_mul (hab.trans (mul_le_mul_of_nonneg_right hjT (by positivity)))
    (hb t) (norm_nonneg _) (by positivity)


private def series (N : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, a n * Complex.exp (z * Real.log n)

private lemma series_diff (N : ℕ) (a : ℕ → ℂ) : Differentiable ℂ (series N a) := by
  refine Differentiable.fun_sum fun n _ => ?_
  exact ((differentiable_id.mul_const (Real.log n : ℂ)).cexp).const_mul _

private lemma series_bound {N : ℕ} {u : ℕ → ℂ}
    (hu : (∑ n ∈ Icc 1 N, ‖u n‖) ≤ 1) {z : ℂ} (hz : z.re ≤ 11) :
    ‖series N u z‖ ≤ (N : ℝ) ^ 11 := by
  unfold series
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖u n‖ * (N : ℝ) ^ 11 := by
      refine sum_le_sum fun n hn => ?_
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ Real.exp (↑(11 : ℕ) * Real.log n) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using hz)
            (Real.log_nonneg hn'))
        _ = (n : ℝ)^11 := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Icc.mp hn).2) _
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hu

private lemma logGapAux {N n k : ℕ} (hk : 1 ≤ k) (h : k < n) (hn : n ≤ N) :
    1 ≤ (N : ℝ) * (Real.log n - Real.log k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := Real.one_sub_inv_le_log_of_pos (div_pos hn' hk')
  rw [inv_div, Real.log_div hn'.ne' hk'.ne'] at he
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
  have hlow : 1 / (n : ℝ) ≤ Real.log n - Real.log k := by
    apply le_trans _ he
    rw [le_sub_iff_add_le, ← add_div, div_le_one hn']
    linarith
  calc
    (1 : ℝ) = n * (1 / (n : ℝ)) := by field_simp
    _ ≤ (N : ℝ) * (1 / (n : ℝ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma logGap {N n k : ℕ} (hn : n ∈ Icc 1 N) (hk : k ∈ Icc 1 N) (hne : n ≠ k) :
    1 ≤ (N : ℝ) * |Real.log n - Real.log k| := by
  rcases hne.lt_or_gt with h | h
  · rw [abs_sub_comm]
    exact (logGapAux (mem_Icc.mp hn).1 h (mem_Icc.mp hk).2).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · exact (logGapAux (mem_Icc.mp hk).1 h (mem_Icc.mp hn).2).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

private def wave (x t : ℝ) : ℂ := Complex.exp (t * (Complex.I * (x : ℂ)))

private lemma wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private def primWave (x t : ℝ) : ℂ :=
  if x = 0 then t else (wave x t - 1) / (Complex.I * (x : ℂ))

private lemma primWave_zero (x : ℝ) : primWave x 0 = 0 := by
  simp [primWave, wave]

private lemma primWave_deriv (x t : ℝ) : HasDerivAt (primWave x) (wave x t) t := by
  unfold primWave
  by_cases hx : x = 0
  · subst x
    simpa [wave] using (hasDerivAt_id' t).ofReal_comp
  · have hne : Complex.I * (x : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    have hd := (((((hasDerivAt_id' (t : ℂ)).mul_const (Complex.I * (x : ℂ))).cexp).sub_const
      1).div_const (Complex.I * (x : ℂ))).comp_ofReal
    rw [one_mul, mul_div_cancel_right₀ _ hne] at hd
    simpa only [wave, ite_eq_right hx] using hd

private lemma primWave_bound {x L : ℝ} (hx : 1 ≤ L * |x|) (t : ℝ) :
    ‖primWave x t‖ ≤ 2 * L := by
  have hx' : x ≠ 0 := by
    intro he
    norm_num [he] at hx
  rw [primWave, ite_eq_right hx', norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply (div_le_iff₀ (abs_pos.mpr hx')).mpr
  apply (norm_sub_le _ _).trans
  rw [wave_norm, norm_one]
  linarith


-- Average against the k-th frequency using an explicit primitive.
private lemma average {N : ℕ} {b : ℕ → ℂ} {D T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ T → ‖series N b (height t)‖ ≤ D) (k : ℕ) :
    ‖∑ n ∈ Icc 1 N, b n * primWave (Real.log n - Real.log k) T‖ ≤ D * T := by
  let P (t : ℝ) := ∑ n ∈ Icc 1 N, b n * primWave (Real.log n - Real.log k) t
  have hd (t : ℝ) : HasDerivAt P (series N b (height t) * wave (-Real.log k) t) t := by
    have he : series N b (height t) * wave (-Real.log k) t =
        ∑ n ∈ Icc 1 N, b n * wave (Real.log n - Real.log k) t := by
      unfold series
      rw [sum_mul]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_assoc, wave, wave, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_sub]
      unfold height
      congr 2
      ring
    rw [he]
    exact HasDerivAt.fun_sum (fun n _ =>
      (primWave_deriv (Real.log n - Real.log k) t).const_mul (b n))
  have hmv := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) (C := D)
    (by
      intro t ht
      rw [(hd t).deriv, norm_mul, wave_norm, mul_one]
      exact hb t ht.1 ht.2)
    (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  have h0 : P 0 = 0 := by simp [P, primWave_zero]
  rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hT] at hmv
  exact hmv

-- At a largest coefficient, the other frequencies contribute at most
-- half the diagonal term by 4 (N - 1) ≤ N².
private lemma recover {N : ℕ} (hN : 2 ≤ N) {b : ℕ → ℂ} {D : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ (N : ℝ) ^ 3 → ‖series N b (height t)‖ ≤ D) :
    ∀ r ∈ Icc 1 N, ‖b r‖ ≤ 2 * D := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let S := Icc 1 N
  obtain ⟨k, hk, hmax⟩ := exists_max_image S (fun n => ‖b n‖)
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let T := (N : ℝ)^3
  let q (n : ℕ) := b n * primWave (Real.log n - Real.log k) T
  have hdiag : ‖q k‖ = ‖b k‖ * T := by
    simp only [q, sub_self, primWave, ite_true, norm_mul, Complex.norm_of_nonneg
      (show 0 ≤ T by unfold T; positivity)]
  have hoff : ‖∑ n ∈ S.erase k, q n‖ ≤ (N - 1 : ℝ) * (‖b k‖ * (2 * N)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ S.erase k, ‖b k‖ * (2 * N) := by
        refine sum_le_sum fun n hn' => ?_
        obtain ⟨hne, hns⟩ := mem_erase.mp hn'
        unfold q
        rw [norm_mul]
        exact mul_le_mul (hmax n hns) (primWave_bound (logGap hns hk hne) T)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by
        have hcard : S.card = N := by simp [S, Nat.card_Icc]
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hk, hcard, Nat.cast_sub (by omega),
          Nat.cast_one]
  have hav : ‖∑ n ∈ S, q n‖ ≤ D * T := average (by positivity) hb k
  have he : q k = (∑ n ∈ S, q n) - ∑ n ∈ S.erase k, q n := by
    rw [← sum_erase_add S q hk, add_sub_cancel_left]
  have htop := norm_sub_le (∑ n ∈ S, q n) (∑ n ∈ S.erase k, q n)
  rw [← he, hdiag] at htop
  intro r hr
  apply (hmax r hr).trans
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  unfold T at hav htop
  have hpos := mul_nonneg (sq_nonneg ((N : ℝ) - 2)) (mul_nonneg hn.le (norm_nonneg (b k)))
  linarith


private lemma minor {N : ℕ} (hN : 2 ≤ N) {u v : ℕ → ℂ}
    (hu : (∑ n ∈ Icc 1 N, ‖u n‖) ≤ 1)
    {a : ℂ} {D : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ (N : ℝ)^3 →
      ‖series N v (height t) - a * series N u (height t)‖ ≤ D)
    {r s : ℕ} (hr : r ∈ Icc 1 N) (hs : s ∈ Icc 1 N) :
    ‖u r * v s - u s * v r‖ ≤ 4 * D := by
  let b (n : ℕ) := v n - a * u n
  have hrec := recover (b := b) (D := D) hN (by
    intro t ht ht'
    have he : series N b (height t) = series N v (height t) - a * series N u (height t) := by
      unfold series b
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      ring
    rw [he]
    exact h t ht ht')
  have hb (n : ℕ) (hn : n ∈ Icc 1 N) : ‖u n‖ ≤ 1 :=
    (single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) hn).trans hu
  have ht (i j : ℕ) (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) : ‖u i * b j‖ ≤ 2 * D := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb i hi)).trans (hrec j hj)
  rw [show u r * v s - u s * v r = u r * b s - u s * b r by unfold b; ring]
  exact (norm_sub_le_of_le (ht r s hr hs) (ht s r hs hr)).trans_eq (by ring)

private lemma total {K δ T : ℝ} (hk : 2 ≤ K) (hd : 0 ≤ δ) (ht : T ≤ K) :
    let E := 12 * K ^ 91 * δ
    4 * (E + T * (2 * E * K) * K) ≤ 144 * K ^ 94 * δ := by
  intro E
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 ≤ K := by linarith
  have he : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ 4 * (E * K ^ 3 + K * (2 * E * K) * K) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (le_mul_of_one_le_right he (one_le_pow₀ hk1))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hk0)
    _ = _ := by unfold E; ring

private lemma re_bound (z : ℂ) (t : ℝ) : |z.re| ≤ dist z (height t) := by
  rw [dist_eq_norm_sub]
  simpa [height, Complex.mul_re] using Complex.abs_re_le_norm (z - height t)

end TrEstimate

open TrEstimate

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.Tr01 : (open scoped Classical in
∀ B : ℝ, 0 < B → ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
 ∀ N : ℕ, 2 ≤ N →
 let S := Finset.Icc 1 N
 let F := fun (a : ℕ → ℂ) (z : ℂ) => ∑ n ∈ S, a n * Complex.exp (z * Real.log n)
 ∀ u v : ℕ → ℂ, (∑ n ∈ S, ‖u n‖) ≤ 1 → (∑ n ∈ S, ‖v n‖) ≤ 1 →
 (∀ j : ℕ, j ≤ N^3 → ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
    (N:ℝ)^(-B) ≤ ‖F u ((x:ℂ)+Complex.I*j)‖) →
 ∀ δ : ℝ, 0 ≤ δ →
 (∀ z : ℂ, |z.re| ≤ 5 →
   ‖F u z * deriv (F v) z - F v z * deriv (F u) z‖ ≤ δ) →
 ∀ r ∈ S, ∀ s ∈ S, ‖u r * v s - u s * v r‖ ≤ C*(N:ℝ)^A * δ) := by
  intro B hB
  refine ⟨(B + 11) * (94 : ℕ), 144, by positivity, by norm_num, ?_⟩
  intro N hN S F u v hu _hv hsample δ hd hW r hr s hs
  let K := (N : ℝ) ^ (B + 11)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn0 : (0 : ℝ) < N := by linarith
  have hpow : (N : ℝ) ^ 11 ≤ K := by
    unfold K
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    linarith
  have hk : 2 ≤ K := hn.trans ((le_self_pow₀ hn1 (by decide : 11 ≠ 0)).trans hpow)
  have ht : (↑(N ^ 3) : ℝ) ≤ K := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hn1 (by decide : 3 ≤ 11)).trans hpow
  have hb (z : ℂ) (hz : z.re ≤ 11) : ‖F u z‖ ≤ K := (series_bound hu hz).trans hpow
  have hlarge (j : ℕ) (hj : j ≤ N ^ 3) :
      ∃ w, dist w (height j) ≤ 1 ∧ 1 ≤ ‖F u w‖ * K := by
    obtain ⟨x, hx, hx', h⟩ := hsample j hj
    refine ⟨(x : ℂ) + Complex.I * j, ?_, ?_⟩
    · rw [height, Complex.ofReal_natCast, dist_eq_norm_sub, add_sub_cancel_right,
        Complex.norm_of_nonneg hx]
      exact hx'
    · rw [Real.rpow_neg hn0.le] at h
      have hle := (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hn0 B)).mp h
      exact hle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : B ≤ B + 11)) (norm_nonneg _))
  have hlocal (j : ℕ) (hj : j ≤ N ^ 3) :
      ∃ a : ℂ, ∀ z, dist z (height j) ≤ 2 → ‖F v z - a * F u z‖ ≤ 12 * K ^ 91 * δ := by
    obtain ⟨w, hw, hl⟩ := hlarge j hj
    refine approxDisk (series_diff N u) (series_diff N v) hk hd ?_ hw hl ?_
    · exact fun z hz => hb z ((le_abs_self z.re).trans ((re_bound z j).trans hz))
    · intro z hz
      exact hW z (((re_bound z j).trans hz).trans (by norm_num))
  have hk0 : 0 ≤ K := by linarith
  obtain ⟨a, ha⟩ := glue hk (by positivity : 0 ≤ 12 * K ^ 91 * δ)
    (fun t => hb (height t) (by norm_num [height, Complex.mul_re])) hlarge hlocal
  rw [Real.rpow_mul_natCast hn0.le]
  apply le_trans _ (total hk hd ht)
  apply minor (a := a) hN hu _ hr hs
  intro t ht₀ ht₁
  exact ha t ht₀ (by rw [Nat.cast_pow]; exact ht₁)

end


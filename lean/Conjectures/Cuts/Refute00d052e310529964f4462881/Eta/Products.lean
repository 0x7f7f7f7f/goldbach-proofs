import Conjectures.Cuts.Refute00d052e310529964f4462881.Chart

/- Euler factors in the open unit disc. -/
noncomputable section
open Metric Filter
open scoped Real Topology
namespace Mesh.Eta

def D (q : ℂ) : ℂ := ∏' j : ℕ, (1 - q ^ (j + 1))

def oddPart (q : ℂ) : ℂ := D (-q) / D (q^2)

def T (q : ℂ) : ℂ := D (q^2) * oddPart q ^ 2

def H (q : ℂ) : ℂ := oddPart q ^ 24

lemma radius_pos (t : ℝ) : 0 < r t := Real.exp_pos _

lemma radius_lt {t : ℝ} (ht : 0 < t) : r t < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ht)

lemma power_lt {q : ℂ} (hq : ‖q‖ < 1) {j : ℕ} (hj : j ≠ 0) : ‖q^j‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hj

lemma factor_ne {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) : 1 - q^(j+1) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he := power_lt hq (Nat.succ_ne_zero j)
  rw [← h, norm_one] at he
  exact lt_irrefl _ he

lemma geo_sum {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖-(q ^ (n + 1))‖) := by
  simp only [norm_neg, norm_pow]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)

lemma D_ne {q : ℂ} (hq : ‖q‖ < 1) : D q ≠ 0 := by
  unfold D
  simp_rw [sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1))
    (fun n => by rw [← sub_eq_add_neg]; exact factor_ne hq n) (geo_sum hq)

lemma odd_ne {q : ℂ} (hq : ‖q‖ < 1) : oddPart q ≠ 0 :=
  div_ne_zero (D_ne (by simpa using hq : ‖-q‖ < 1)) (D_ne (power_lt hq two_ne_zero))

lemma T_ne {q : ℂ} (hq : ‖q‖ < 1) : T q ≠ 0 :=
  mul_ne_zero (D_ne (power_lt hq two_ne_zero)) (pow_ne_zero 2 (odd_ne hq))

lemma H_ne {q : ℂ} (hq : ‖q‖ < 1) : H q ≠ 0 :=
  pow_ne_zero 24 (odd_ne hq)

lemma T_zero : T 0 = 1 := by simp [T, oddPart, D]

lemma H_zero : H 0 = 1 := by simp [H, oddPart, D]

lemma D_diff : DifferentiableOn ℂ D (ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow

lemma D_analytic {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ D q :=
  D_diff.analyticAt (isOpen_ball.mem_nhds (by simpa [mem_ball] using hq))

lemma D_sq_analytic {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun z : ℂ => D (z^2)) q := by
  exact (D_analytic (power_lt hq two_ne_zero)).fun_comp
    (f := fun z : ℂ => z^2) (x := q) (by fun_prop)

lemma odd_analytic {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ oddPart q := by
  have h := D_analytic (by simpa using hq : ‖-q‖ < 1)
  exact (h.fun_comp (f := fun z : ℂ => -z) (x := q) (by fun_prop)).div
    (D_sq_analytic hq) (D_ne (power_lt hq two_ne_zero))

lemma T_analytic : AnalyticOnNhd ℂ T (ball 0 1) := by
  intro q hq
  have h : ‖q‖ < 1 := by simpa [mem_ball] using hq
  exact (D_sq_analytic h).mul ((odd_analytic h).pow 2)

lemma H_analytic : AnalyticOnNhd ℂ H (ball 0 1) := by
  intro q hq
  have h : ‖q‖ < 1 := by simpa [mem_ball] using hq
  exact (odd_analytic h).pow 24

end Mesh.Eta

end

/- Separate odd and even powers before taking limits. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace Mesh.Eta

def block (q : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, (1 - q^(j+1))

def odds (q : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, (1 + q^(2*j+1))

lemma block_next (q : ℂ) (n : ℕ) :
    block q (n+1) = block q n * (1 - q^(n+1)) := by
  rw [block, block, prod_range_succ]

lemma odds_next (q : ℂ) (n : ℕ) :
    odds q (n+1) = odds q n * (1 + q^(2*n+1)) := by
  rw [odds, odds, prod_range_succ]

lemma block_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : block q n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne hq i

lemma neg_odd (q : ℂ) (n : ℕ) : (-q)^(2*n+1) = -q^(2*n+1) := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, mul_neg]

lemma block_split (q : ℂ) (n : ℕ) :
    block (-q) (2*n) = odds q n * block (q^2) n := by
  induction n with
  | zero => simp [block, odds]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, block_next, block_next,
      ih, odds_next, block_next, neg_odd, sub_neg_eq_add,
      show 2*n+1+1 = 2*(n+1) by omega, pow_mul, neg_sq]
    ring

lemma odds_pair (q : ℂ) (n : ℕ) :
    odds q n * odds (-q) n = odds (-(q^2)) n := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    rw [odds_next, odds_next, odds_next, ← ih, neg_odd, neg_odd,
      ← pow_mul, mul_comm 2 (2*n+1), pow_mul]
    ring

lemma block_limit {q : ℂ} (hq : ‖q‖ < 1) : Tendsto (block q) atTop (𝓝 (D q)) := by
  have hm : Multipliable (fun j : ℕ => 1 - q^(j+1)) := by
    simp_rw [sub_eq_add_neg]
    exact multipliable_one_add_of_summable (geo_sum hq)
  exact hm.hasProd.tendsto_prod_nat

lemma odds_limit {q : ℂ} (hq : ‖q‖ < 1) : Tendsto (odds q) atTop (𝓝 (oddPart q)) := by
  have hq2 := power_lt hq (j := 2) two_ne_zero
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h := (block_limit (q := -q) (by simpa using hq)).comp hd
  refine (h.div (block_limit hq2) (D_ne hq2)).congr (fun n => ?_)
  change block (-q) (2*n) / block (q^2) n = odds q n
  rw [block_split, mul_div_cancel_right₀ _ (block_ne hq2 n)]

lemma odd_pair {q : ℂ} (hq : ‖q‖ < 1) :
    oddPart q * oddPart (-q) = oddPart (-(q^2)) := by
  have h := (odds_limit hq).mul (odds_limit (q := -q) (by simpa using hq))
  exact tendsto_nhds_unique (h.congr (odds_pair q))
    (odds_limit (by rw [norm_neg]; exact power_lt hq two_ne_zero))

lemma T_negative {q : ℂ} (hq : ‖q‖ < 1) :
    T (-q) = D q ^ 2 / D (q^2) := by
  have h := D_ne (power_lt hq (j := 2) two_ne_zero)
  rw [T, oddPart, neg_neg, neg_sq]
  field_simp

lemma T_positive {q : ℂ} (hq : ‖q‖ < 1) :
    T q = D (q^2) ^ 5 / (D q ^ 2 * D (q^4) ^ 2) := by
  have h1 := D_ne hq
  have h2 := D_ne (power_lt hq (j := 2) two_ne_zero)
  have h4 := D_ne (power_lt hq (j := 4) (by norm_num))
  have he := odd_pair hq
  unfold oddPart at he
  rw [neg_neg, neg_neg, neg_sq, neg_sq, ← pow_mul] at he
  norm_num at he
  have ho : oddPart q = D (q^2)^2 / (D q * D (q^4)) := by
    change oddPart q * (D q / D (q^2)) = D (q^2) / D (q^4) at he
    rw [← eq_div_iff (div_ne_zero h1 h2)] at he
    rw [he]
    field_simp
  rw [T, ho, div_pow, mul_pow, ← mul_div_assoc]
  congr 1
  ring

end Mesh.Eta

end

/- At the negative real radius each factor attains its minimum modulus. -/
noncomputable section
open Filter
namespace Mesh.Eta

lemma lower_difference {a : ℝ} (ha' : a ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖1 - (a : ℂ)‖ ≤ ‖1 - z‖ := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr ha'), Complex.ofReal_one]
  calc
    1 - a ≤ 1 - ‖z‖ := sub_le_sub_left hz _
    _ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z

lemma block_min {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : ‖z‖ ≤ a) (n : ℕ) :
    ‖block (a : ℂ) n‖ ≤ ‖block z n‖ := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block_next, block_next, norm_mul, norm_mul, ← Complex.ofReal_pow]
    have hp : ‖z^(n+1)‖ ≤ a^(n+1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hz _
    exact mul_le_mul ih (lower_difference (pow_le_one₀ ha ha'.le) hp)
      (norm_nonneg _) (norm_nonneg _)

lemma D_min {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖D (a : ℂ)‖ ≤ ‖D z‖ := by
  have hc : ‖(a : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg ha]; exact ha'
  exact le_of_tendsto_of_tendsto (block_limit hc).norm (block_limit (hz.trans_lt ha')).norm
    (Eventually.of_forall (block_min ha ha' hz))

lemma odds_min {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : ‖z‖ ≤ a) (n : ℕ) :
    ‖odds (-(a:ℂ)) n‖ ≤ ‖odds z n‖ := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    rw [odds_next, odds_next, norm_mul, norm_mul, neg_odd, ← sub_eq_add_neg,
      ← Complex.ofReal_pow]
    have hp : ‖-(z^(2*n+1))‖ ≤ a^(2*n+1) := by
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hz _
    have he := lower_difference (pow_le_one₀ ha ha'.le) hp
    rw [sub_neg_eq_add] at he
    exact mul_le_mul ih he (norm_nonneg _) (norm_nonneg _)

lemma odd_min {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖oddPart (-(a:ℂ))‖ ≤ ‖oddPart z‖ := by
  have hc : ‖-(a:ℂ)‖ < 1 := by rw [norm_neg, Complex.norm_of_nonneg ha]; exact ha'
  exact le_of_tendsto_of_tendsto (odds_limit hc).norm (odds_limit (hz.trans_lt ha')).norm
    (Eventually.of_forall (odds_min ha ha' hz))

theorem T_min (y : ℝ) (hy : 0 < y) (q : ℂ) (hq : ‖q‖ ≤ r y) :
    ‖T (-(r y:ℂ))‖ ≤ ‖T q‖ := by
  have hr := (radius_pos y).le
  have hr' := radius_lt hy
  have h2 : ‖q^2‖ ≤ r y ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg q) hq _
  rw [T, T, norm_mul, norm_mul, norm_pow, norm_pow, neg_sq, ← Complex.ofReal_pow]
  exact mul_le_mul (D_min (sq_nonneg _) (pow_lt_one₀ hr hr' two_ne_zero) h2)
    (pow_le_pow_left₀ (norm_nonneg _) (odd_min hr hr' hq) 2)
    (sq_nonneg _) (norm_nonneg _)

theorem H_min (y : ℝ) (hy : 0 < y) (q : ℂ) (hq : ‖q‖ ≤ r y) :
    ‖H (-(r y:ℂ))‖ ≤ ‖H q‖ := by
  rw [H, H, norm_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (odd_min (radius_pos y).le (radius_lt hy) hq) 24

end Mesh.Eta

end

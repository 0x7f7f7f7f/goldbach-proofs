import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Rational

noncomputable section
namespace ConeGF
open scoped Classical
variable {r p K D q : ℕ} {H : E r → ℝ} {μ : N r → ℝ}

private theorem hpos' (hp : ∀ x ∈ Q r, x ≠ 0 → 0 < H x) (v : N r) (hv : v ≠ 0) :
    0 < H (X v) := by
  refine hp _ (fun i => Nat.cast_nonneg _) fun h => hv ?_
  funext i
  have hi : (v i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

theorem unit_ok (hq : 2 ≤ q) (hp : ∀ x ∈ Q r, x ≠ 0 → 0 < H x)
    (hn : ∀ n, 0 ≤ μ n) (hs : HasSum μ 1) (z : E r) (hz : ∀ i, |z i| < 1) :
    ok q H μ z := by
  have hb (n : N r) : |mono z n| ≤ 1 := by
    rw [mono, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hz i).le
  constructor
  · apply Summable.of_norm_bounded hs.summable
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn n)]
    exact mul_le_of_le_one_right (hn n) (hb n)
  intro v hv
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hn' : 0 ≤ (q:ℝ)^(-H (X v)) := by positivity
  exact (mul_le_of_le_one_right hn' ((le_abs_self _).trans (hb v))).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hq' (neg_neg_of_pos (hpos' hp v hv)))

def line (w : N r) (t : ℝ) : E r := fun i => t^(w i)
theorem line_mono (w : N r) (t : ℝ) (n : N r) : mono (line w t) n = t^(wt w n) := by
  simp only [mono,line,wt,← pow_mul, Finset.prod_pow_eq_pow_sum]

private def asPoly (w : N r) (f : Poly r) : Polynomial ℚ :=
  ∑ n ∈ f.coeff.support, Polynomial.C (f.coeff n) * Polynomial.X^(wt w n)

private theorem line_ev (w : N r) (f : Poly r) (t : ℝ) :
    ev (line w t) f = Polynomial.aeval t (asPoly w f) := by
  rw [ev_poly,asPoly,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast, line_mono]

theorem line_ok (hq : 2 ≤ q) (w : N r) (hp : ∀ x ∈ Q r, x ≠ 0 → 0 < H x)
    (c : ℚ) (hc : ∀ x ∈ Q r, (c:ℝ) * L w D x ≤ H x)
    (t : ℝ) (ht : 0 ≤ t) (htR : t < (q:ℝ)^((c:ℝ)/D))
    (hs : Summable (fun n => μ n * t^(wt w n))) :
    ok q H μ (line w t) := by
  refine ⟨by simpa only [line_mono] using hs, fun v hv => ?_⟩
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hqp := zero_lt_one.trans hq'
  rw [line_mono]
  by_cases h : wt w v = 0
  · rw [h, pow_zero, mul_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq' (neg_neg_of_pos (hpos' hp v hv))
  rw [Real.rpow_neg hqp.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hqp _),mul_one]
  refine (pow_lt_pow_left₀ htR ht h).trans_le ?_
  rw [← Real.rpow_mul_natCast hqp.le]
  apply Real.rpow_le_rpow_of_exponent_le hq'.le
  convert hc (X v) (fun i => Nat.cast_nonneg _) using 1
  simp only [wt,L,X,Nat.cast_sum,Nat.cast_mul]
  ring

theorem spec_rat {w : N r} {c : ℚ} {U W : Poly r}
    (hq : 2 ≤ q) (hp : ∀ x ∈ Q r, x ≠ 0 → 0 < H x)
    (hc : ∀ x ∈ Q r, (c:ℝ) * L w D x ≤ H x)
    (h : ∀ z, ok q H μ z → ev z W ≠ 0 ∧ ev z W * (∑' n, μ n * mono z n) = ev z U)
    (hs : ∀ t : ℝ, 0 ≤ t → t < (q:ℝ)^((c:ℝ)/D) → Summable (fun n => μ n * t^(wt w n))) :
    ∃ P Q : Polynomial ℚ, ∀ t : ℝ, 0 ≤ t → t < (q:ℝ)^((c:ℝ)/D) →
      Polynomial.aeval t Q ≠ 0 ∧
      (∑' n, μ n * t^(wt w n)) = Polynomial.aeval t P / Polynomial.aeval t Q := by
  refine ⟨asPoly w U,asPoly w W, fun t ht htR => ?_⟩
  obtain ⟨ha,hb⟩ := h _ (line_ok hq w hp c hc t ht htR (hs t ht htR))
  rw [← line_ev,← line_ev]
  refine ⟨ha, (eq_div_iff ha).mpr ?_⟩
  rw [mul_comm]
  simpa only [line_mono] using hb

end ConeGF

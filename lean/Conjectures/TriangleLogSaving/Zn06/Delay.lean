import Conjectures.TriangleLogSaving.Zn06.Cancel
import Conjectures.TriangleLogSaving.Zk04.Notch

/- Adapted from the ZK04 Notch module by allezgavin. Each subtracted
   rational spike now carries a unit delay. The product estimate keeps
   the exponentially small factor on the far left. -/
noncomputable section
open MeasureTheory Filter ZE Finset Complex Causal
open scoped Real Topology ComplexConjugate
open private Causal.NotchAux.root_order Causal.NotchAux.mul_error Causal.NotchAux.pow_error
  Causal.NotchAux.denom_bound Causal.NotchAux.wt Causal.NotchAux.wt_local
  Causal.NotchAux.flipRoot Causal.NotchAux.flip_twice
  from Conjectures.TriangleLogSaving.Zk04.Notch

namespace OneSide.Delay
variable {T : ℝ}

def weight (z : ℂ) (a : Root T) := (ord a.val : ℝ) * ‖spike a.val z‖
private def late (a z : ℂ) := Complex.exp (z-(a-1/2)) * spike a z
private def factor (a : Root T) (z : ℂ) := (1-late a.val z)^ord a.val
private def pay (z : ℂ) (a : Root T) := (ord a.val : ℝ) * ‖late a.val z‖
private def prodB (T : ℝ) (z : ℂ) := ∏' a : Root T, factor a z

private lemma pay_bound (z : ℂ) (a : Root T) :
    pay z a ≤ Real.exp (z.re+1) * weight z a := by
  rw [pay,late,weight,norm_mul,Complex.norm_exp,mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  norm_num
  linarith [a.property.1.1]

private lemma prod_error (z : ℂ) (s : Finset (Root T)) :
    ‖(∏ a ∈ s, factor a z)-1‖ + 1 ≤ Real.exp (∑ a ∈ s, pay z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Real.exp_add]
    exact (Causal.NotchAux.mul_error _ _).trans
      (mul_le_mul (Causal.NotchAux.pow_error _ _) ih (by positivity) (by positivity))

private lemma analytic_late (a : Root T) (z : ℂ) (hz : z.re < 4) :
    AnalyticAt ℂ (fun w => 1 - late a.val w) z := by
  have hd : 10 + (a.val-1/2) - z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (Causal.NotchAux.denom_bound a z hz))
  have hs : AnalyticAt ℂ (spike a.val) z :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) hd).fun_pow 12
  have he : AnalyticAt ℂ (fun w => Complex.exp (w-(a.val-1/2))) z := by fun_prop
  exact analyticAt_const.sub (he.mul hs)

private lemma regular (f : Root T → ℂ → ℂ) (ha : ∀ a, analyticLeft (f a))
    (hb : ∀ a z, ‖f a z - 1‖ + 1 ≤ Real.exp (pay z a))
    (w : ℂ) (hw : w.re < 4) (hs : Summable (weight (T := T) w)) :
    AnalyticAt ℂ (fun z => ∏' a, f a z) w ∧ Multipliable (fun a => f a w) := by
  let K := {z : ℂ | z.re < 4} ∩ Metric.ball w 1
  have hK : IsOpen K := (isOpen_lt Complex.continuous_re continuous_const).inter Metric.isOpen_ball
  have hmem : w ∈ K := ⟨hw, Metric.mem_ball_self (by norm_num)⟩
  have hdiff : ∀ a, DifferentiableOn ℂ (f a) K :=
    fun a z hz => (ha a z hz.1).differentiableAt.differentiableWithinAt
  let u := fun a : Root T => (Real.exp 5 * 2^12) * weight w a
  have hu : Summable u := hs.mul_left _
  have hb' : ∀ᶠ a in cofinite, ∀ z ∈ K, ‖f a z - 1‖ ≤ 2 * u a := by
    filter_upwards [hu.tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with a h
    intro z hz
    have h0 : 0 ≤ u a := by unfold u weight; positivity
    have h1 : |u a| ≤ 1 := by rw [abs_of_nonneg h0]; exact le_of_lt h
    have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_le h1)
    rw [abs_of_nonneg h0] at h2
    have h3 : pay z a ≤ u a := by
      apply (pay_bound z a).trans
      unfold u
      rw [mul_assoc]
      have hl : weight z a ≤ 2^12 * weight w a :=
        Causal.NotchAux.wt_local a w z hw hz.1 hz.2
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [show z.re < 4 from hz.1])) hl
        (by unfold weight; positivity) (by positivity)
    linarith [(hb a z).trans (Real.exp_le_exp.mpr h3)]
  have hprod : HasProdLocallyUniformlyOn f (fun z => ∏' a, f a z) K := by
    have h := Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun a z => f a z - 1) hK (hu.mul_left 2) hb'
      (fun a => (hdiff a).continuousOn.sub continuousOn_const)
    simpa only [show ∀ a : ℂ, 1 + (a - 1) = a from fun a => by ring] using h
  refine ⟨?_, (hprod.hasProd hmem).multipliable⟩
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  exact (hprod.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_finsetProd fun i _ => hdiff i) hK).analyticAt (hK.mem_nhds hmem)

private lemma real_prod (z : ℂ) (hp : Multipliable (fun a : Root T => factor a z)) :
    prodB T (star z) = star (prodB T z) := by
  let e : Root T ≃ Root T := ⟨Causal.NotchAux.flipRoot, Causal.NotchAux.flipRoot, Causal.NotchAux.flip_twice, Causal.NotchAux.flip_twice⟩
  change (∏' a : Root T, factor a (conj z)) = conj (∏' a : Root T, factor a z)
  rw [← e.tprod_eq (fun a => factor a (conj z))]
  refine Eq.trans ?_ (hp.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).tprod_eq
  apply tprod_congr
  intro a
  change (1-late (conj a.val) (conj z))^ord (conj a.val) = conj (factor a z)
  rw [(Causal.NotchAux.root_order a.property.1).2]
  simp [factor, late, spike, map_ofNat, ← Complex.exp_conj]

private lemma divide_prod (hs : ∀ z : ℂ, z.re < 4 → Summable (weight (T := T) z))
    (a : Root T) : divAt (prodB T) (a.val-1/2) (ord a.val) := by
  classical
  let g := fun i : Root T => fun z : ℂ => if i = a then 1 else factor i z
  have hg (i : Root T) : analyticLeft (g i) := by
    by_cases hi : i = a
    · simp only [g, hi, ite_true]
      exact fun _ _ => analyticAt_const
    · simp only [g, hi, ite_false]
      exact fun z hz => (analytic_late i z hz).fun_pow _
  have hb (i : Root T) (z : ℂ) : ‖g i z - 1‖ + 1 ≤ Real.exp (pay z i) := by
    dsimp [g]
    split
    · rw [sub_self, norm_zero, zero_add]
      apply Real.one_le_exp
      unfold pay
      positivity
    · exact Causal.NotchAux.pow_error _ _
  have reg := fun z hz => regular g hg hb z hz (hs z hz)
  let c := a.val-1/2
  let f := fun z => 1-late a.val z
  have hc : c.re < 4 := by
    norm_num [c]
    linarith [a.property.1.2.1]
  have hzero : f c = 0 := by norm_num [f, c, late, spike]
  refine ⟨fun z => dslope f c z ^ ord a.val * (∏' i, g i z),
    (((analytic_late a c hc).dslope _).fun_pow _).mul (reg c hc).1, ?_⟩
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hc] with z hz
  have hupdate : Function.update (fun i : Root T => factor i z) a 1 = fun i => g i z := by
    funext i
    by_cases hi : i = a <;> simp [g, hi]
  have hp : Multipliable (Function.update (fun i : Root T => factor i z) a 1) := by
    rw [hupdate]
    exact (reg z hz).2
  have hsplit : prodB T z = factor a z * ∏' i, g i z :=
    Multipliable.tprod_eq_mul_tprod_ite' a hp
  rw [hsplit, ← mul_assoc, ← mul_pow]
  have he := sub_smul_dslope f c z
  rw [hzero, sub_zero, smul_eq_mul] at he
  change _ = ((z-c)*dslope f c z)^ord a.val * _
  rw [he]
  rfl

private lemma bound_prod (z : ℂ) (hp : Multipliable (fun a : Root T => factor a z))
    (R : ℝ) (hb : ∀ A : Finset (Root T), ∑ a ∈ A, pay z a ≤ R) :
    ‖prodB T z - 1‖ ≤ Real.exp R - 1 := by
  have ht : Tendsto (fun A : Finset (Root T) => ∏ a ∈ A, factor a z)
      atTop (𝓝 (prodB T z)) := hp.hasProd
  exact le_of_tendsto (ht.sub_const 1).norm (Eventually.of_forall fun A =>
    le_sub_iff_add_le.mpr ((prod_error z A).trans (Real.exp_le_exp.mpr (hb A))))


theorem delayed (hs : ∀ z : ℂ, z.re < 4 → Summable (weight (T := T) z)) :
    ∃ B : ℂ → ℂ, analyticLeft B ∧ realLeft B ∧
      (∀ a : ℂ, ZE.zero a → T < |a.im| → 0 < ord a ∧ divAt B (a-1/2) (ord a)) ∧
      ∀ z : ℂ, z.re ≤ 3 → ∀ H : ℝ, (∀ s : Finset (Root T), ∑ a ∈ s, weight z a ≤ H) →
        ‖B z - 1‖ ≤ Real.exp (Real.exp (z.re+1) * H) - 1 := by
  have hr (z : ℂ) (hz : z.re < 4) :
      AnalyticAt ℂ (prodB T) z ∧ Multipliable (fun a : Root T => factor a z) :=
    regular factor (fun a w hw => (analytic_late a w hw).fun_pow _)
      (fun a w => Causal.NotchAux.pow_error _ _) z hz (hs z hz)
  refine ⟨prodB T, fun z hz => (hr z hz).1, fun z hz => real_prod z (hr z hz).2,
    fun a ha ht => ⟨(Causal.NotchAux.root_order ha).1, divide_prod hs ⟨a,ha,ht⟩⟩, ?_⟩
  intro z hz H hb
  refine bound_prod z (hr z (by linarith)).2 _ (fun s => ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb s) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  exact sum_le_sum fun a _ => pay_bound z a

end OneSide.Delay

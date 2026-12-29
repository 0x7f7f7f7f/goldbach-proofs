import Conjectures.TriangleLogSaving.Zn06.Division
import Conjectures.TriangleLogSaving.Zk01.Repair
import Conjectures.TriangleLogSaving.Ze01.ZeroSum

/- Use the contractive notches of ZK01 on the finite complementary set of zeros.
   The multiplicity estimate is the one used to sum the exponential weights in ZE01. -/
noncomputable section
open Filter ZE ZetaWindow
open scoped ENat
open private GridStability.xi_order_at_zero from Conjectures.TriangleLogSaving.Ze02.Vertical.Quotient
open private SharpZ.RepairAux.notchWave SharpZ.RepairAux.notch SharpZ.RepairAux.notchAnalytic
  SharpZ.RepairAux.notchBound SharpZ.RepairAux.nearMul SharpZ.RepairAux.nearPow
  from Conjectures.TriangleLogSaving.Zk01.Repair
open private ZE.absTotal ZE.wt from Conjectures.TriangleLogSaving.Ze01.ZeroSum

namespace OneSide

structure Low (T : ℝ) (P : ℂ → ℂ) : Prop where
  reg : ∀ z : ℂ, |z.re| < 3 → AnalyticAt ℂ P z
  le : ∀ z : ℂ, |z.re| < 3 → ‖P z‖ ≤ 1
  close : ∀ z : ℂ, |z.re| < 3 → ‖P z - 1‖ ≤ 80*T^2 * Real.exp ((T-|z.im|)/10)
  vanish : ∀ z : ℂ, ZE.zero z → |z.im| ≤ T → analyticOrderAt xi z ≤ analyticOrderAt P z

private abbrev Node := {z : ℂ // ZE.zero z}
private def ord (a : Node) := analyticOrderNatAt riemannZeta a.val
private def factor (a : Node) := SharpZ.RepairAux.notch a.val ^ ord a

private lemma node_re (a : Node) : |a.val.re| ≤ 1 := by
  rw [abs_of_pos a.property.1]
  exact a.property.2.1.le

private lemma product_reg (A : Finset Node) {z : ℂ} (hz : |z.re| < 3) :
    AnalyticAt ℂ (∏ a ∈ A, factor a) z := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact analyticAt_const
  | @insert a A h ih =>
    rw [Finset.prod_insert h]
    exact ((SharpZ.RepairAux.notchAnalytic (node_re a) hz).pow (ord a)).mul ih

private lemma product_bd {T : ℝ} (A : Finset Node) (hA : ∀ a ∈ A, |a.val.im| ≤ T)
    {z : ℂ} (hz : |z.re| < 3) :
    ‖(∏ a ∈ A, factor a) z‖ ≤ 1 ∧
    ‖(∏ a ∈ A, factor a) z - 1‖ ≤
      (∑ a ∈ A, (ord a : ℝ)) * (4*Real.exp ((T-|z.im|)/10)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A h ih =>
    have ha := hA a (Finset.mem_insert_self _ _)
    have hA (b : Node) (hb : b ∈ A) := hA b (Finset.mem_insert_of_mem hb)
    obtain ⟨hr,he⟩ := ih hA
    obtain ⟨hn,hd⟩ := SharpZ.RepairAux.notchBound (node_re a) hz
    have hm : ‖factor a z‖ ≤ 1 := by
      rw [factor,Pi.pow_apply,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hn
    rw [Finset.prod_insert h, Pi.mul_apply, Finset.sum_insert h, add_mul]
    constructor
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hr
    · apply (SharpZ.RepairAux.nearMul hm).trans
      refine add_le_add ((SharpZ.RepairAux.nearPow hn _).trans ?_) he
      refine mul_le_mul_of_nonneg_left (hd.trans ?_) (by positivity)
      gcongr
      linarith [abs_sub_abs_le_abs_sub z.im a.val.im]

private lemma product_zero (A : Finset Node) (a : Node) (ha : a ∈ A) :
    analyticOrderAt xi a.val ≤ analyticOrderAt (∏ b ∈ A, factor b) a.val := by
  classical
  have hv : |a.val.re| < 3 := (node_re a).trans_lt (by norm_num)
  have hn := SharpZ.RepairAux.notchAnalytic (node_re a) hv
  have ho : 1 ≤ analyticOrderAt (SharpZ.RepairAux.notch a.val) a.val :=
    Order.one_le_iff_ne_zero.mpr (hn.analyticOrderAt_ne_zero.mpr
      (by simp [SharpZ.RepairAux.notch,SharpZ.RepairAux.notchWave]))
  rw [← Finset.mul_prod_erase A factor ha, factor, analyticOrderAt_mul (hn.pow _) (product_reg _ hv),
    analyticOrderAt_pow hn, nsmul_eq_mul, ← (GridStability.xi_order_at_zero a.property).2]
  exact le_add_right (le_mul_of_one_le_right (by exact bot_le) ho)

theorem low_exists {T : ℝ} (hT : 3 ≤ T) : ∃ P, Low T P := by
  classical
  have h : {a : Node | |a.val.im| ≤ T}.Finite := by
    have he := zeroSum.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-T/40))
    refine (mem_cofinite.mp he).subset ?_
    intro a ha
    change |a.val.im| ≤ T at ha
    change ¬ (analyticOrderNatAt riemannZeta a.val : ℝ) * Real.exp (-|a.val.im| / 40) < Real.exp (-T/40)
    apply not_lt.mpr
    have hm : 1 ≤ (analyticOrderNatAt riemannZeta a.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (GridStability.xi_order_at_zero a.property).1
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hm)
    exact Real.exp_le_exp.mpr (by linarith)
  let A := h.toFinset
  have hA (a : Node) : a ∈ A ↔ |a.val.im| ≤ T := h.mem_toFinset
  have hh (a : Node) (ha : a ∈ A) := (hA a).mp ha
  refine ⟨∏ a ∈ A, factor a, fun _ hz => product_reg _ hz,
    fun _ hz => (product_bd A hh hz).1, fun z hz => ?_,
    fun z hs ht => product_zero A ⟨z,hs⟩ ((hA _).mpr ht)⟩
  apply (product_bd A hh hz).2.trans
  have ht : ∑ a ∈ A, (ord a : ℝ) ≤ 20*T^2 := ZE.absTotal A T hT hh
  refine (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ 4*Real.exp ((T-|z.im|)/10))).trans ?_
  exact le_of_eq (by ring)

end OneSide

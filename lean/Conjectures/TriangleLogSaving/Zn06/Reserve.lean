import Conjectures.TriangleLogSaving.Zn06.Cushion
import Conjectures.TriangleLogSaving.Zk04.Upper

/- Convolve the buffer with any coarse admissible law from ZK04.
   Its small cost ensures that enough mass lies before the delay. -/
noncomputable section
open MeasureTheory Filter ZE Set
namespace OneSide

structure Reserve (T : ℝ) (r : ℝ → ℝ) : Prop where
  fast : ZE.fast 2 r
  pos : Causal.posSupp r
  zero : Van T r
  nn : ∀ x, 0 ≤ r x
  lower : ∀ x, 1/4 ≤ x → cover T x / 2 ≤ r x
  cost : (∫ x, paid r x) ≤ 8*Real.log T

variable {T : ℝ} {f : ℝ → ℝ}

private lemma conv_fast (ht : 0 < T) (hf : Proper T f) : fast 2 (conv f (cushion T)) := by
  have hb : BddAbove (range fun x => ‖cushion T x‖) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg (cushion_nonneg ht _)]
    exact cushion_top ht _
  have hc : Continuous (conv f (cushion T)) :=
    hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      hf.prob.2.1 (cushion_fast ht).1
  obtain ⟨A,hA,ha⟩ := hf.fast.2
  let w (y : ℝ) := Real.exp (2*y)*cushion T y
  have hi : Integrable w := cushion_weight ht
  have hw : 0 ≤ ∫ y, w y := integral_nonneg fun y =>
    mul_nonneg (Real.exp_pos _).le (cushion_nonneg ht _)
  refine ⟨hc,A*((∫ y, w y)+1),by positivity,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · rw [conv_pos hf.pos (cushion_supp T) x hx,abs_zero]
    positivity
  rw [abs_of_nonneg hx,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((hi.comp_sub_left x).const_mul (A*Real.exp (-(2*x))))
    (f := fun y => f y * cushion T (x-y)) (ae_of_all _ fun y => ?_)).trans
  · rw [integral_const_mul,integral_sub_left_eq_self]
    linarith [mul_pos hA (Real.exp_pos (-(2*x)))]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cushion_nonneg ht _)]
  apply (mul_le_mul_of_nonneg_right (ha y) (cushion_nonneg ht _)).trans
  unfold w
  rw [← mul_assoc, mul_assoc A (Real.exp (-(2*x))),← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
    (cushion_nonneg ht _)
  linarith [le_abs_self y]

private lemma conv_lower (ht : 0 < T) (hf : Proper T f) (hm : charge f ≤ 1/32)
    {x : ℝ} (hx : 1/4 ≤ x) :
    cover T x/2 ≤ conv f (cushion T) x := by
  let L (y : ℝ) := cover T x * (f y - 16*(paid f y - f y))
  have hg := fast_paid hf.fast
  have hi := hf.prob.2.1
  have hL : Integrable L := (hi.sub ((hg.sub hi).const_mul 16)).const_mul _
  have hr : Integrable (fun y => f y * cushion T (x-y)) := by
    have hc := hf.fast.1
    have hd := (cushion_fast ht).1
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.prob.1 _),abs_of_nonneg (cushion_nonneg ht _)]
    exact mul_le_of_le_one_right (hf.prob.1 _) (cushion_top ht _)
  have h₁ (y : ℝ) : L y ≤ f y * cushion T (x-y) := by
    rcases lt_or_ge y 0 with hy|hy
    · simp [L,paid,hf.pos y hy]
    have hh := le_mul_of_one_le_left (hf.prob.1 y) (Real.one_le_exp_iff.mpr
      (by linarith : 0 ≤ y/2))
    rcases le_or_gt y (1/8) with hy'|hy'
    · rw [mul_comm]
      unfold L
      apply le_trans _ (mul_le_mul_of_nonneg_right (cushion_lift ht hx hy hy') (hf.prob.1 y))
      exact mul_le_mul_of_nonneg_left (by unfold paid; linarith) (cover_pos ht _).le
    have hn : f y - 16*(paid f y-f y) ≤ 0 := by
      have hv : 1+1/16 ≤ Real.exp (y/2) := by linarith [Real.add_one_le_exp (y/2)]
      unfold paid
      linarith [mul_le_mul_of_nonneg_right hv (hf.prob.1 y)]
    exact (mul_nonpos_of_nonneg_of_nonpos (cover_pos ht _).le hn).trans
      (mul_nonneg (hf.prob.1 _) (cushion_nonneg ht _))
  apply le_trans _ (integral_mono hL hr h₁)
  unfold L
  rw [integral_const_mul,integral_sub hi ((show Integrable (fun y => paid f y-f y) from hg.sub hi).const_mul 16),integral_const_mul,
    integral_sub hg hi,hf.prob.2.2]
  rw [div_eq_mul_one_div]
  unfold charge at hm
  exact mul_le_mul_of_nonneg_left (by linarith) (cover_pos ht _).le

private lemma conv_paid (f g : ℝ → ℝ) : paid (conv f g) = conv (paid f) (paid g) := by
  funext x
  unfold paid conv
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_mul_mul_comm (Real.exp _),← Real.exp_add]
  ring_nf

lemma reserve_of (ht : 0 < T) (hl : 1 ≤ Real.log T) (hf : Proper T f) (hm : charge f ≤ 1/32) :
    Reserve T (conv f (cushion T)) := by
  refine ⟨conv_fast ht hf,conv_pos hf.pos (cushion_supp _),
    (hf.vanish le_rfl).conv_right hf.fast (cushion_fast ht),
    fun x => integral_nonneg fun y => mul_nonneg (hf.prob.1 y) (cushion_nonneg ht _),
    fun _ hx => conv_lower ht hf hm hx,?_⟩
  rw [conv_paid,conv_mass (fast_paid hf.fast) (fast_paid (cushion_fast ht))]
  have h₁ : 0 ≤ ∫ x, paid (cushion T) x := integral_nonneg fun x =>
    mul_nonneg (Real.exp_pos _).le (cushion_nonneg ht x)
  have h₂ : (∫ x, paid f x) ≤ 2 := by unfold charge at hm; linarith
  exact (mul_le_mul h₂ (cushion_cost ht hl) h₁ (by norm_num)).trans_eq (by ring)

theorem reserves : ∀ᶠ T : ℝ in atTop, ∃ r, Reserve T r := by
  obtain ⟨C,hC,h⟩ := Causal.upper
  filter_upwards [h,eventually_logs 1 1 (32*C),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hs he ht hl
  obtain ⟨v,⟨f,hf,hp,hpos,hk,rfl⟩,hv⟩ := hs
  have hh : Proper T f := ⟨hf,hp,hpos,hk⟩
  refine ⟨_,reserve_of ht hl hh ?_⟩
  change T*charge f ≤ C*Real.log T at hv
  rw [pow_one,pow_one] at he
  exact le_of_mul_le_mul_left (by linarith) ht

end OneSide

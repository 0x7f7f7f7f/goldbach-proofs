import Conjectures.TriangleLogSaving.Rl05.Lift
import Conjectures.TriangleLogSaving.Rl05.QuarticBounds

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open scoped Classical
variable {K n : ℕ} {b : Base} {g h : Many.Grid K} {D : Device} {r t : ℝ}

structure Regular (b : Base) (m : ℝ → ℝ) : Prop where
  ct : Continuous m
  period : Function.Periodic m (2*Real.pi)
  lo : ∀ t, b.w (-1) ≤ m t
  hi : ∀ t, m t ≤ b.w 2
  diff : ∀ {t r}, |t-r| ≤ b.w (-599990) → |m t - m r| ≤ b.w (-599970)

lemma Regular.pos {m : ℝ → ℝ} (hm : Regular b m) (t : ℝ) : 0 < m t :=
  (b.p (-1)).trans_le (hm.lo t)

lemma row_diff (D : Device) (b : Base) (t r : ℝ) (i : ℕ) :
    ‖rowVec D b t i - rowVec D b r i‖ ≤ ((i:ℝ)*decay 2^i)*|t-r| := by
  rw [rowVec,rowVec,← sub_mul,norm_mul,cis_norm,mul_one,Angles.turn,Angles.turn,
    ← mul_sub,norm_mul,D.A.z_norm]
  refine (mul_le_mul_of_nonneg_left (cis_lip ..) (pow_nonneg (decay_nn _) _)).trans_eq ?_
  rw [← sub_mul,neg_sub_neg,abs_mul,abs_sub_comm r t,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  ring

lemma short_diff (hd : Sized D b K) (ht : |t-r| ≤ b.w (-599990)) (a : ℕ) :
    ‖prefix2 K (rowVec D b t) a - prefix2 K (rowVec D b r) a‖ ≤ b.w (-599989) := by
  have hh : ∑ i ∈ range (K+1), (i:ℝ)*decay 2^i ≤ b.w 1 :=
    (Angles.weighted.sum_le_tsum _ fun i _ =>
      mul_nonneg (by positivity) (pow_nonneg (decay_nn _) i)).trans hd.fee
  refine le_trans ?_ (b.mul_le hh ht (abs_nonneg _) (by decide))
  rw [Finset.sum_mul,prefix2,prefix2,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  split
  · exact row_diff D b t r i
  rw [sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (decay_nn _) i)) (abs_nonneg _)

lemma visit_diff (hd : Sized D b K) (ht : |t-r| ≤ b.w (-599990)) (a : ℕ) (s v : ℝ) :
    ‖visit K (rowVec D b t) a s v - visit K (rowVec D b r) a s v‖ ≤ b.w (-599987) := by
  let z := orb s*turn v
  have hz : ‖z‖ ≤ 3/4 := orb_cap ..
  have hs := hasSum_geometric_of_lt_one (norm_nonneg z) (show ‖z‖ < 1 by linarith)
  have hn : ∑ i ∈ range (K+1), ‖z‖^i ≤ 4 := by
    apply (hs.summable.sum_le_tsum _ fun i _ => pow_nonneg (norm_nonneg z) i).trans
    rw [hs.tsum_eq]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hv := geo_floor K hz
  change ‖prefix3 K (rowVec D b t) a z / polyG K z -
    prefix3 K (rowVec D b r) a z / polyG K z‖ ≤ _
  rw [← sub_div,norm_div,div_le_iff₀ (by linarith)]
  have hh : (b.w (-599989))*4 ≤ (b.w (-599987))*(1/8) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),mul_assoc]
    exact b.mul_le le_rfl (hd.num (by norm_num)) (by norm_num) (by decide)
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_left hv (b.nn _)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (b.nn _))
  rw [prefix3,prefix3,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (short_diff hd ht _) (by positivity)

lemma amount_diff (hr : Many.Ready g b) (hg : g.factor ≤ 2) (hp : 0 ≤ g.factor)
    (f w : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 128) (hw : ∀ i, ‖w i‖ ≤ 128)
    (he : ∀ i, ‖f i - w i‖ ≤ b.w (-599987)) :
    |2*g.factor*(∑ i ∈ g.right, ‖f i‖^2/(i:ℝ)) -
       2*g.factor*(∑ i ∈ g.right, ‖w i‖^2/(i:ℝ))| ≤ b.w (-599970) := by
  have h1 := hr.num (show (256:ℝ) ≤ 10^80 by norm_num)
  have h2 := hr.num (show (4:ℝ) ≤ 10^80 by norm_num)
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg zero_le_two hp),← sum_sub_distrib]
  have hx : 2*g.factor ≤ b.w 1 := (by linarith : 2*g.factor ≤ 4).trans h2
  refine b.mul_le hx (j := -599985) ?_ (abs_nonneg _) (by decide)
  apply le_trans _ (b.mul_le (le_refl (b.w (-599986))) (g.right_cost.trans hr.debt)
    (by positivity) (by decide))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),div_eq_mul_inv,sq_sub_sq,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (b.mul_le ((show ‖f i‖ + ‖w i‖ ≤ 256 by
    linarith [hf i,hw i]).trans h1) ((abs_norm_sub_norm_le ..).trans (he i)) (abs_nonneg _)
    (by decide)) (by positivity)

def mTwo (D : Device) (b : Base) (g : Many.Grid K) (t : ℝ) :=
  numTwo g (rowVec D b t)
def mThree (D : Device) (b : Base) (h : Many.Grid K) (s v t : ℝ) :=
  numThree h (rowVec D b t) s v

lemma short_ct (D : Device) (b : Base) (K a : ℕ) :
    Continuous fun t => prefix2 K (rowVec D b t) a := by
  unfold prefix2
  apply continuous_finsetSum
  intro i _
  split
  · exact row_ct D b i
  exact continuous_const

lemma mTwo_ct (D : Device) (b : Base) (g : Many.Grid K) :
    Continuous (mTwo D b g) := by
  unfold mTwo numTwo baseSum score
  exact continuous_const.mul (continuous_finsetSum g.right fun i _ =>
    ((short_ct D b K i).norm.pow 2).div_const (i:ℝ))

lemma mThree_ct (D : Device) (b : Base) (h : Many.Grid K) (s : ℝ) :
    Continuous fun p : ℝ × ℝ => mThree D b h s p.2 p.1 := by
  have hz : Continuous fun p : ℝ × ℝ => orb s * turn p.2 := by
    unfold turn
    fun_prop
  have hc (a : ℕ) : Continuous fun p : ℝ × ℝ =>
      visit K (rowVec D b p.1) a s p.2 := by
    unfold visit quotient prefix3 polyG
    refine Continuous.div (continuous_finsetSum _ fun i _ =>
      ((short_ct D b K _).comp continuous_fst).mul (hz.pow i))
      (continuous_finsetSum _ fun i _ => hz.pow i) ?_
    intro p
    exact geo_ne K (orb_cap s p.2)
  unfold mThree numThree sampled
  exact continuous_const.mul (continuous_finsetSum h.right fun a _ =>
    ((hc a).norm.pow 2).div_const (a:ℝ))

lemma regular_two (hd : Sized D b K) (hc : Coupled g h n)
    (hl : Many.Ready g b) (hr : Many.Ready h b) : Regular b (mTwo D b g) := by
  have hb (t : ℝ) := (num_bounds hc hl hr (row_priced D b t) (row_zero D b t) 0 0).1
  refine ⟨mTwo_ct ..,fun t => ?_,fun t => (hb t).1,fun t => (hb t).2,?_⟩
  · unfold mTwo
    rw [row_periodic D b t]
  intro t r ht
  have hm (p : ℝ) (a : ℕ) : ‖prefix2 K (rowVec D b p) a‖ ≤ 128 :=
    (prefix_bound ..).trans ((shield_cap _ _ (row_priced D b p)).trans (by norm_num))
  exact amount_diff hl (by rw [factor2 hc.two]; norm_num) (by rw [factor2 hc.two]; norm_num)
    _ _ (hm t) (hm r) (fun a => (short_diff hd ht a).trans (b.le (by decide)))

lemma regular_three (hd : Sized D b K) (hc : Coupled g h n)
    (hl : Many.Ready g b) (hr : Many.Ready h b) (s v : ℝ) :
    Regular b (mThree D b h s v) := by
  have hb (t : ℝ) := (num_bounds hc hl hr (row_priced D b t) (row_zero D b t) s v).2
  refine ⟨?_,fun t => ?_,fun t => (hb t).1,fun t => (hb t).2,?_⟩
  · have hg : Continuous (fun t : ℝ => (t,v)) := continuous_id'.prodMk continuous_const
    have hx := (mThree_ct D b h s).comp hg
    exact hx
  · unfold mThree
    rw [row_periodic D b t]
  intro t r ht
  have hm (p : ℝ) (a : ℕ) := visit_upper (row_priced D b p) K a s v
  exact amount_diff hr (by rw [factor3 hc.three]; norm_num) (by rw [factor3 hc.three]; norm_num)
    _ _ (hm t) (hm r) (fun a => visit_diff hd ht a s v)
end Twist.RL
end

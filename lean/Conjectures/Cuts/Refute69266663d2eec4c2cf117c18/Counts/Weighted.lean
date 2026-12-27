import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Counts.Result
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Signals

/- Exact summation by parts for a finite list of weighted samples.
A norming real functional reduces the complex estimate to the real
fundamental theorem for absolutely continuous functions. -/

open MeasureTheory Finset Filter
open scoped NNReal
noncomputable section
namespace Annulus
namespace Shell

open Counts (wt wt_nonneg)

def running (S : Finset ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  ∑ v ∈ S.filter (fun v => r v ≤ t), wt v

def discrepancy (S : Finset ℝ) (r : ℝ → ℝ) (a c t : ℝ) :=
  running S r t - c*(t-a)

def charge (S : Finset ℝ) (r : ℝ → ℝ) (a b c : ℝ) :=
  |discrepancy S r a c b| + ∫ t in a..b, |discrepancy S r a c t|

section

variable {a b : ℝ} {g f : ℝ → ℝ} {S : Finset ℝ} {r : ℝ → ℝ}

private lemma running_mul (S : Finset ℝ) (r g : ℝ → ℝ) (t : ℝ) :
    running S r t * g t =
      ∑ v ∈ S, wt v * (Set.Ici (r v)).indicator g t := by
  simp only [running,sum_filter,sum_mul,Set.indicator,Set.mem_Ici]
  exact sum_congr rfl fun v _ => by split <;> simp

private lemma jump_int (hg : IntervalIntegrable g volume a b) (v x : ℝ) :
    IntervalIntegrable (fun t => wt v * (Set.Ici x).indicator g t) volume a b := by
  exact intervalIntegrable_iff.mpr
    ((hg.def'.integrable.indicator measurableSet_Ici).const_mul _)

private lemma running_mul_int (S : Finset ℝ) (r : ℝ → ℝ) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => running S r t * g t) volume a b := by
  simp_rw [running_mul S r g]
  exact intervalIntegrable_iff.mpr
    (integrable_finsetSum _ fun v _ => (jump_int hg v (r v)).def'.integrable)

lemma discrepancy_int (S : Finset ℝ) (r : ℝ → ℝ) (a b c : ℝ) :
    IntervalIntegrable (discrepancy S r a c) volume a b := by
  have hi : IntervalIntegrable (running S r) volume a b := by
    simpa only [mul_one] using running_mul_int S r
      (show IntervalIntegrable (fun _ => (1:ℝ)) volume a b from intervalIntegrable_const)
  exact hi.sub ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)

private lemma jump_formula (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    {x : ℝ} (hx : x ∈ Set.Ioc a b) (v : ℝ) :
    (∫ t in a..b, wt v * (Set.Ici x).indicator (deriv f) t) = wt v * (f b - f x) := by
  have hset : Set.Ioc a b ∩ Set.Ici x = Set.Icc x b := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx.1.trans_le h.1,h.2⟩,h.1⟩⟩
  have hsub : Set.uIcc x b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hx.2,Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hx.1.le le_rfl
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hab,
    setIntegral_indicator measurableSet_Ici,hset,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.2,(hf.mono hsub).integral_deriv_eq_sub]

private lemma running_formula (hab : a ≤ b) (hr : ∀ v ∈ S, r v ∈ Set.Ioc a b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    (∫ t in a..b, running S r t * deriv f t) =
      running S r b * f b - ∑ v ∈ S, wt v * f (r v) := by
  have he : S.filter (fun v => r v ≤ b) = S :=
    filter_true_of_mem (fun v hv => (hr v hv).2)
  simp_rw [running_mul S r (deriv f)]
  rw [intervalIntegral.integral_finsetSum
    (f := fun v t => wt v * (Set.Ici (r v)).indicator (deriv f) t)
    (fun v _ => jump_int hf.intervalIntegrable_deriv _ _),running,he,sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [jump_formula hab hf (hr v hv),mul_sub]

private lemma linear_formula (hf : AbsolutelyContinuousOnInterval f a b) :
    (∫ t in a..b, (t-a) * deriv f t) = (b-a)*f b - ∫ t in a..b, f t := by
  have hl : LipschitzOnWith 1 (fun t : ℝ => t-a) (Set.uIcc a b) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro t _ u _
    simp
  have he := hl.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hf
  have hd (t : ℝ) : deriv (fun x : ℝ => x-a) t = 1 :=
    ((hasDerivAt_id' t).sub_const a).deriv
  simpa only [hd,one_mul,sub_self,zero_mul,sub_zero] using he

private lemma discrepancy_mul (S : Finset ℝ) (r : ℝ → ℝ) (a c t x : ℝ) :
    discrepancy S r a c t * x = running S r t * x - c*((t-a)*x) := by
  rw [discrepancy,sub_mul,mul_assoc]

private lemma residual_int (S : Finset ℝ) (r : ℝ → ℝ) (c : ℝ)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => discrepancy S r a c t * g t) volume a b := by
  simp_rw [discrepancy_mul]
  exact (running_mul_int S r hg).sub
    ((hg.continuousOn_mul (continuous_id.sub continuous_const).continuousOn).const_mul _)

lemma signed_formula (hab : a ≤ b) (hr : ∀ v ∈ S, r v ∈ Set.Ioc a b)
    (hf : AbsolutelyContinuousOnInterval f a b) (c : ℝ) :
    (∑ v ∈ S, wt v * f (r v)) - c * (∫ t in a..b, f t) =
      discrepancy S r a c b * f b - ∫ t in a..b, discrepancy S r a c t * deriv f t := by
  have hi : IntervalIntegrable (fun t => c*((t-a)*deriv f t)) volume a b :=
    (hf.intervalIntegrable_deriv.continuousOn_mul
      (continuous_id.sub continuous_const).continuousOn).const_mul _
  simp_rw [discrepancy_mul]
  rw [intervalIntegral.integral_sub (running_mul_int S r hf.intervalIntegrable_deriv) hi,
    intervalIntegral.integral_const_mul,running_formula hab hr hf,linear_formula hf]
  ring

private lemma real_estimate (hab : a ≤ b) (hr : ∀ v ∈ S, r v ∈ Set.Ioc a b)
    {K : ℝ≥0} (hl : LipschitzOnWith K f (Set.Icc a b)) (hu : ‖f b‖ ≤ K) (c : ℝ) :
    |(∑ v ∈ S, wt v * f (r v)) - c * (∫ t in a..b, f t)| ≤
      (K:ℝ) * charge S r a b c := by
  have hf : AbsolutelyContinuousOnInterval f a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rwa [Set.uIcc_of_le hab]
  rw [signed_formula hab hr hf,charge,mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,mul_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hu) (abs_nonneg _)
  · rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_on_of_le_Ioo hab
        (residual_int S r c hf.intervalIntegrable_deriv).abs
        ((discrepancy_int S r a b c).abs.const_mul _) ?_)
    intro t ht
    have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hl
    rw [abs_mul,mul_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hd) (abs_nonneg _)

lemma sample_estimate (hab : a ≤ b) (hr : ∀ v ∈ S, r v ∈ Set.Ioc a b)
    {F : ℝ → ℂ} {K : ℝ≥0} (hl : LipschitzOnWith K F (Set.Icc a b))
    (hu : ‖F b‖ ≤ K) (c : ℝ) :
    ‖(∑ v ∈ S, wt v • F (r v)) - c • (∫ t in a..b, F t)‖ ≤
      (K:ℝ) * charge S r a b c := by
  let E := (∑ v ∈ S, wt v • F (r v)) - c • (∫ t in a..b, F t)
  obtain ⟨L,hL,hE⟩ := exists_dual_vector'' ℝ E
  have hn (z : ℂ) : ‖L z‖ ≤ ‖z‖ :=
    (L.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hl' : LipschitzOnWith K (fun t => L (F t)) (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_norm_sub_le] at hl ⊢
    intro t ht u hu'
    rw [← map_sub]
    exact (hn _).trans (hl ht hu')
  have hs := real_estimate hab hr hl' ((hn _).trans hu) c
  have hi : IntervalIntegrable F volume a b := hl.continuousOn.intervalIntegrable_of_Icc hab
  change L E = ‖E‖ at hE
  change ‖E‖ ≤ _
  rw [← hE]
  unfold E
  rw [map_sub,map_sum,map_smul,← L.intervalIntegral_comp_comm hi]
  simp only [map_smul,smul_eq_mul]
  exact (le_abs_self _).trans hs

end

/- Coordinates for the two directions, with the same open left endpoint
in both counts. The weight of each ordinate is independent of z. -/

def coord (H T y s v : ℝ) := s*(Real.log T*(y-v))/H

def nodes (G : Finset ℝ) (m : ℕ) (H T y s : ℝ) :=
  G.filter (fun v => B m < coord H T y s v ∧ coord H T y s v ≤ C m)

def test (z s d : ℝ) := bil 1 z (z - s*d)

def side (G : Finset ℝ) (m : ℕ) (H T y z s : ℝ) :=
  (∑ v ∈ nodes G m H T y s, wt v • test z s (coord H T y s v)) -
    (H/(2*Real.pi)) • (∫ d in B m..C m, test z s d)

def deviation (G : Finset ℝ) (m : ℕ) (H T y s t : ℝ) :=
  |discrepancy (nodes G m H T y s) (coord H T y s) (B m) (H/(2*Real.pi)) t|

def allowance (G : Finset ℝ) (m : ℕ) (H T y s : ℝ) :=
  charge (nodes G m H T y s) (coord H T y s) (B m) (C m) (H/(2*Real.pi))

def weight (G : Finset ℝ) (m : ℕ) (k H T y : ℝ) :=
  k * (allowance G m H T y 1 + allowance G m H T y (-1))

lemma start_nonneg (m : ℕ) : 0 ≤ B m := by unfold B; positivity

lemma ordered (m : ℕ) : B m ≤ C m := le_add_of_nonneg_right (by positivity)

lemma allowance_eq (G : Finset ℝ) (m : ℕ) (H T y s : ℝ) :
    allowance G m H T y s = deviation G m H T y s (C m) +
      ∫ t in B m..C m, deviation G m H T y s t := rfl

lemma allowance_nonneg (G : Finset ℝ) (m : ℕ) (H T y s : ℝ) :
    0 ≤ allowance G m H T y s := by
  rw [allowance_eq]
  exact add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg (ordered m)
    (fun _ _ => abs_nonneg _))

lemma deviation_int (G : Finset ℝ) (m : ℕ) (H T y s : ℝ) :
    IntervalIntegrable (deviation G m H T y s) volume (B m) (C m) :=
  (discrepancy_int _ _ _ _ _).abs

lemma deviation_eq (G : Finset ℝ) (m : ℕ) (H T y s : ℝ) {t : ℝ} (ht : t ≤ C m) :
    deviation G m H T y s t = halfDisc G T H (B m) t y s := by
  have he : (nodes G m H T y s).filter (fun v => coord H T y s v ≤ t) =
      G.filter (fun v => B m < coord H T y s v ∧ coord H T y s v ≤ t) := by
    ext v
    rw [nodes,mem_filter,mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h =>
      ⟨⟨h.1,h.2.1,h.2.2.trans ht⟩,h.2.2⟩⟩
  rw [deviation,discrepancy,running,he,show H/(2*Real.pi)*(t-B m) =
    H*(t-B m)/(2*Real.pi) by ring]
  rfl

variable {H s k : ℝ} {m : ℕ}

def lip (hk : 0 < k) (z : ℝ) : ℝ≥0 := ⟨k/(1+z^2),by positivity⟩

lemma in_band (hs : |s| = 1) {d : ℝ} (hd : d ∈ Set.Icc (B m) (C m)) :
    |s*d| ≤ C m := by
  rw [abs_mul,hs,one_mul,abs_of_nonneg ((start_nonneg m).trans hd.1)]
  exact hd.2

lemma test_lipschitz (hk : 0 < k) (hr : RegularSlice m k) (z : ℝ) (hs : |s| = 1) :
    LipschitzOnWith (lip hk z) (test z s) (Set.Icc (B m) (C m)) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro t ht u hu
  refine ((hr z _ (in_band hs ht)).2 _ (in_band hs hu)).trans_eq ?_
  rw [← mul_sub,abs_mul,hs,one_mul,Real.norm_eq_abs]
  rfl

lemma side_bound (hk : 0 < k) (hr : RegularSlice m k)
    (G : Finset ℝ) (H T y z : ℝ) (hs : |s| = 1) :
    ‖side G m H T y z s‖ ≤ k/(1+z^2) * allowance G m H T y s := by
  have hv : ∀ v ∈ nodes G m H T y s, coord H T y s v ∈ Set.Ioc (B m) (C m) :=
    fun v h => (mem_filter.mp h).2
  have hu : ‖test z s (C m)‖ ≤ lip hk z :=
    (hr z _ (in_band hs (Set.right_mem_Icc.mpr (ordered m)))).1
  exact sample_estimate (ordered m) hv (test_lipschitz hk hr z hs) hu (H/(2*Real.pi))

private lemma split_one (a b x : ℝ) (ha : 0 ≤ a) (v : ℂ) :
    (if a < |x| ∧ |x| ≤ b then v else 0) =
      (if a < x ∧ x ≤ b then v else 0) + (if a < -x ∧ -x ≤ b then v else 0) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,ite_eq_right (show ¬ (a < -x ∧ -x ≤ b) from
      fun hx => by linarith [hx.1]),add_zero]
  · rw [abs_of_nonpos h,ite_eq_right (show ¬ (a < x ∧ x ≤ b) from
      fun hx => by linarith [hx.1]),zero_add]

lemma split_samples (G : Finset ℝ) (m : ℕ) (hh : 0 < H) (T y z : ℝ) :
    (∑ v ∈ G.filter (fun v => B m < |Real.log T * (y-v)|/H ∧
       |Real.log T * (y-v)|/H ≤ C m),
       (mult v:ℂ) * bil 1 z (z - Real.log T*(y-v)/H)) =
    (∑ v ∈ nodes G m H T y 1, wt v • test z 1 (coord H T y 1 v)) +
    (∑ v ∈ nodes G m H T y (-1), wt v • test z (-1) (coord H T y (-1) v)) := by
  simp only [nodes,sum_filter,← sum_add_distrib,coord,test,one_mul,neg_one_mul,neg_div,
    neg_neg,wt,Complex.real_smul,Complex.ofReal_natCast]
  refine sum_congr rfl fun v _ => ?_
  have he := split_one (B m) (C m) (Real.log T*(y-v)/H) (start_nonneg m)
    ((mult v:ℂ)*bil 1 z (z - Real.log T*(y-v)/H))
  rwa [abs_div,abs_of_pos hh] at he

lemma split_side (hk : 0 < k) (hr : RegularSlice m k)
    (G : Finset ℝ) (hh : 0 < H) (T y z : ℝ) :
    sliceErr G m H T y z = side G m H T y z 1 + side G m H T y z (-1) := by
  have hi (s : ℝ) (hs : |s| = 1) : IntervalIntegrable (test z s) volume (B m) (C m) :=
    (test_lipschitz hk hr z hs).continuousOn.intervalIntegrable_of_Icc (ordered m)
  have he : ann m z =
      (∫ d in B m..C m, test z 1 d) + (∫ d in B m..C m, test z (-1) d) := by
    rw [← intervalIntegral.integral_add (hi 1 (by norm_num)) (hi (-1) (by norm_num)),
      intervalIntegral.integral_of_le (ordered m)]
    simp only [ann,test,one_mul,neg_one_mul,sub_neg_eq_add]
  rw [sliceErr,split_samples G m hh,he,side,side]
  simp only [Complex.real_smul,mul_add]
  abel

lemma bound_weight (hk : 0 < k) (hr : RegularSlice m k)
    (G : Finset ℝ) (hh : 0 < H) (T y z : ℝ) :
    ‖sliceErr G m H T y z‖ ≤ weight G m k H T y/(1+z^2) := by
  rw [split_side hk hr G hh]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (side_bound hk hr G H T y z (show |(1:ℝ)| = 1 by norm_num))
    (side_bound hk hr G H T y z (show |(-1:ℝ)| = 1 by norm_num))).trans_eq
      (by unfold weight; ring)


/- The averaging hypothesis is uniform in the moving right endpoint.
Integrating it costs exactly the length of the shell. -/

lemma sum_allowance (G : Finset ℝ) (m : ℕ) (H T s M : ℝ)
    (h : ∀ t ∈ Set.Icc (B m) (C m),
      (∑ y ∈ G, wt y * halfDisc G T H (B m) t y s) ≤ M) :
    (∑ y ∈ G, wt y * allowance G m H T y s) ≤ M + (C m - B m)*M := by
  let f := fun y t => wt y * deviation G m H T y s t
  have hi (y : ℝ) : IntervalIntegrable (f y) volume (B m) (C m) :=
    (deviation_int G m H T y s).const_mul _
  have hj : IntervalIntegrable (fun t => ∑ y ∈ G, f y t) volume (B m) (C m) :=
    intervalIntegrable_iff.mpr (integrable_finsetSum _ fun y _ => (hi y).def'.integrable)
  have hu (t : ℝ) (ht : t ∈ Set.Icc (B m) (C m)) : (∑ y ∈ G, f y t) ≤ M := by
    simp only [f,deviation_eq G m H T _ s ht.2]
    exact h t ht
  have he : (∑ y ∈ G, wt y * allowance G m H T y s) =
      (∑ y ∈ G, f y (C m)) + ∫ t in B m..C m, ∑ y ∈ G, f y t := by
    rw [intervalIntegral.integral_finsetSum (f := f) (fun y _ => hi y),← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold f
    rw [allowance_eq,mul_add,intervalIntegral.integral_const_mul]
  rw [he]
  refine add_le_add (hu _ (Set.right_mem_Icc.mpr (ordered m))) ?_
  exact (intervalIntegral.integral_mono_on (ordered m) hj
    (intervalIntegrable_const (c := M)) hu).trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul])

end Shell

open Shell

theorem weighted_counts (rh : RiemannHypothesis) (m : ℕ) (hm : 1 ≤ m)
    (k : ℝ) (hk : 0 < k) (hs : RegularSlice m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in Filter.atTop, ∀ᶠ T : ℝ in Filter.atTop, ∀ G : Finset ℝ,
      Complete T G → ∃ W : ℝ → ℝ, (∀ y ∈ G, 0 ≤ W y) ∧
        (∑ y ∈ G, (mult y:ℝ)*W y) ≤ D * (2:ℝ)^(20*j) * (T*Real.log T) ∧
        ∀ y ∈ G, ∀ z : ℝ, ‖sliceErr G m (width j) T y z‖ ≤ W y/(1+z^2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 1 ≤ B m := one_le_mul_of_one_le_of_one_le
    (by linarith [Real.pi_gt_three]) hm'
  have hc := hb.trans (ordered m)
  have hw := sub_nonneg.mpr (ordered m)
  refine ⟨2*k*(1+(C m-B m)),by positivity,?_⟩
  filter_upwards [average_counts rh (C m) hc] with j hj
  filter_upwards [hj] with T ht
  intro G hg
  have hh : 0 < width j := by unfold width; positivity
  refine ⟨weight G m k (width j) T,fun y _ => ?_,?_,fun y _ z => bound_weight hk hs G hh T y z⟩
  · exact mul_nonneg hk.le (add_nonneg (allowance_nonneg _ _ _ _ _ _) (allowance_nonneg _ _ _ _ _ _))
  · let M := (2:ℝ)^(20*j) * (T*Real.log T)
    have ha (s : ℝ) (habs : |s| = 1) :
        (∑ y ∈ G, Counts.wt y * allowance G m (width j) T y s) ≤ M + (C m-B m)*M :=
      sum_allowance G m (width j) T s M
        (fun t h => ht G hg (B m) t s (start_nonneg m) h.1 h.2 habs)
    calc
      _ = k * ((∑ y ∈ G, Counts.wt y * allowance G m (width j) T y 1) +
            ∑ y ∈ G, Counts.wt y * allowance G m (width j) T y (-1)) := by
        rw [← sum_add_distrib,mul_sum]
        refine sum_congr rfl fun y _ => ?_
        unfold weight Counts.wt
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (add_le_add (ha 1 (by norm_num)) (ha (-1) (by norm_num))) hk.le).trans_eq
          (by unfold M; ring)

end Annulus

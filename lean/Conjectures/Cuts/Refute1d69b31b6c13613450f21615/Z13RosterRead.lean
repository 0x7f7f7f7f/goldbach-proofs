import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z12Lobe
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z05Gap

section PartRosterRead
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped Classical ComplexConjugate

lemma roster_read (h : Many.Bench S b j) (x : X K) (r : ℝ) (hr : r ≤ 4)
    {f : ℂ → ℂ} (hf : tsupport f ⊆ tile j r) :
    S.reader j f x = ∑ z ∈ roster S j r x, (mult S x z:ℂ)*f z := by
  rw [Many.Spec.reader,h.cell.table.eq,trace,roster_eq h x r hr]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro z hz hn
  have he : z ∉ tsupport f := fun H => hn (mem_filter.mpr ⟨hz,hf H⟩)
  rw [image_eq_zero_of_notMem_tsupport he,mul_zero]

lemma wave_read (h : Many.Bench S b j) (x : X K) (hT : 1 ≤ T) (hl : 2 ≤ l) :
    S.cellWave T l j x = ∑ z ∈ roster S j 1 x, (mult S x z:ℂ)*piece j T l z :=
  roster_read h x _ (by norm_num) ((weigh_piece j hT hl).support.trans Set.inter_subset_left)

lemma sample_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hc : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc 1 2)) :
    sample (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, sample (f i) := by
  unfold sample
  simp_rw [mul_sum]
  exact integral_finsetSum _ fun i hi => sample_int_on (hc i hi)

lemma sample_const (c : ℂ) (f : ℝ → ℂ) :
    sample (fun v => c*f v) = c*sample f := by
  unfold sample;simp_rw [mul_left_comm (feel _) c,integral_const_mul]

lemma sample_same {f g : ℝ → ℂ} (he : ∀ v ∈ Set.Icc (1:ℝ) 2, f v=g v) :
    sample f = sample g := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  by_cases h : feel v = 0
  · rw [h,zero_mul,zero_mul]
  have hh := feel_on h
  rw [he v ⟨by linarith [hh.1],by linarith [hh.2]⟩]
end Twist
end
end PartRosterRead

section PartNeighbor
noncomputable section
namespace Twist
open Osc Finset MeasureTheory
open PrimeRows (X coord)

variable {j k : ℤ} {T : ℝ} {z y : ℂ}

def neighbors (T : ℝ) (j : ℤ) := (indices T).filter fun k => distAt j k < 4
def wide (T : ℝ) (z : ℂ) := bell (z.re/T)
def spotSide (j : ℤ) (T : ℝ) (z : ℂ) := bell (z.re-j)*wide T z
def mixed (j : ℤ) (T : ℝ) (z : ℂ) := ∑ k ∈ neighbors T j, spotSide k T z
lemma wide_nn (T : ℝ) (z : ℂ) : 0 ≤ wide T z := bell_nonneg _
lemma wide_le (T : ℝ) (z : ℂ) : wide T z ≤ 1 := bell_le _
lemma spot_nn (j : ℤ) (T : ℝ) (z : ℂ) : 0 ≤ spotSide j T z :=
  mul_nonneg (bell_nonneg _) (wide_nn _ _)
lemma spot_le (j : ℤ) (T : ℝ) (z : ℂ) : spotSide j T z ≤ 1 :=
  (mul_le_of_le_one_left (wide_nn _ _) (bell_le _)).trans (wide_le ..)
lemma spot_on (h : spotSide j T z ≠ 0) : |z.re-j| < 1 :=
  lt_of_not_ge (fun hn => h (by rw [spotSide,bell_off hn,zero_mul]))

lemma mixed_nn (j : ℤ) (T : ℝ) (z : ℂ) : 0 ≤ mixed j T z := sum_nonneg fun _ _ => spot_nn ..
lemma global_partition (hT : 1 ≤ T) (z : ℂ) :
    ∑ k ∈ indices T, spotSide k T z = wide T z := by
  simp only [spotSide,← sum_mul]
  by_cases h : |z.re| ≤ T
  · rw [indices,partition (by linarith : |z.re| ≤ T+2),one_mul]
  have he : wide T z = 0 := by
    apply bell_off
    have hp := zero_lt_one.trans_le hT
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hp,one_mul]
    exact (not_le.mp h).le
  rw [he,mul_zero]
lemma mixed_le (hT : 1 ≤ T) (j : ℤ) (z : ℂ) : mixed j T z ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => spot_nn ..)).trans
    ((global_partition hT _).trans_le (wide_le ..))
lemma mixed_wide (hT : 1 ≤ T) (hz : |z.re-j| ≤ 2) : mixed j T z = wide T z := by
  rw [← global_partition hT z]
  refine sum_subset (filter_subset _ _) fun k hk hn => ?_
  by_contra he
  apply hn
  refine mem_filter.mpr ⟨hk,?_⟩
  unfold distAt
  linarith [abs_sub_le (k:ℝ) z.re (j:ℝ),abs_sub_comm (k:ℝ) z.re,spot_on he]
end Twist
end
end PartNeighbor

section PartEnvelope
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

lemma on_closed {f : ℂ → ℂ} :
    AnalyticOnNhd ℂ f (closedBall c r) ↔ ∀ z, ‖z-c‖ ≤ r → AnalyticAt ℂ f z := by
  simp only [AnalyticOnNhd,mem_closedBall,dist_eq_norm]

lemma disc_max (hr : 0 < r) (h : AnalyticOnNhd ℂ f (closedBall c r))
    (he : ∀ z, ‖z-c‖ = r → ‖f z‖ ≤ M) (hz : ‖z-c‖ ≤ r) :
    ‖f z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.differentiableOn.diffContOnCl_ball (subset_refl _)) (fun w hw => he w ?_) ?_
  · rwa [closure_ball c hr.ne',mem_closedBall,dist_eq_norm]
  rwa [frontier_ball c hr.ne',mem_sphere,dist_eq_norm] at hw

structure Dome (c : ℂ) (r M : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < r
  an : AnalyticOnNhd ℂ f (closedBall c r)
  bound : ∀ z, ‖z-c‖ ≤ r → ‖f z‖ ≤ M

lemma drop_eq (f : ℂ → ℂ) (x z : ℂ) : (z-x)*dslope f x z = f z-f x :=
  sub_smul_dslope f x z
lemma drop_zero (hx : f x = 0) (z : ℂ) : (z-x)*dslope f x z = f z := by
  rw [drop_eq,hx,sub_zero]
lemma Dome.nn (h : Dome c r M f) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound c (by simp [h.pos.le]))

lemma Dome.drop (h : Dome c r M f) (hx : ‖x-c‖ ≤ r/2) :
    Dome c r (4*M/r) (dslope f x) := by
  have hr := h.pos
  refine ⟨hr,h.an.dslope x, fun z hz => disc_max hr (h.an.dslope x) ?_ hz⟩
  intro w hw
  have hd : r/2 ≤ ‖w-x‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub w x c]
  have he := norm_sub_le (f w) (f x)
  rw [← drop_eq,norm_mul] at he
  rw [le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (dslope f x w)),
    h.bound w hw.le,h.bound x (by linarith)]
end Twist
end
end PartEnvelope

section PartNewton
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

lemma Dome.restrict (h : Dome c r M f) (hD : 0 < D) (hle : D ≤ r) : Dome c D M f :=
  ⟨hD,h.an.mono (closedBall_subset_closedBall hle),fun z hz => h.bound z (hz.trans hle)⟩

lemma Dome.unit_drop (h : Dome c 1 M f) (hx : ‖x-c‖ ≤ 1/2) :
    Dome c 1 (4*M) (dslope f x) := by simpa only [div_one] using h.drop hx

lemma factor_bound (f : ℂ → ℂ) (x z : ℂ) :
    ‖f z‖ ≤ ‖f x‖ + ‖z-x‖ * ‖dslope f x z‖ := by
  rw [← norm_mul,drop_eq]
  exact (norm_le_norm_sub_add _ _).trans_eq (add_comm _ _)

lemma increment (h : ‖f y‖ ≤ M) (g : ‖f x‖ ≤ M) (he : ‖y-x‖ = D) :
    D*‖dslope f x y‖ ≤ 2*M := by
  rw [← he,← norm_mul,drop_eq,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h g)

lemma pair_plus (c : ℂ) (q : ℝ) (hq : 0 < q) : ‖c+q-c‖ = q := by
  rw [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos hq]
lemma pair_minus (c : ℂ) (q : ℝ) (hq : 0 < q) : ‖c-q-c‖ = q := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hq]
lemma pair_diff (c : ℂ) (q : ℝ) (hq : 0 < q) : ‖c-q-(c+q)‖ = 2*q := by
  rw [show c-q-(c+q) = -(2*(q:ℂ)) by ring,norm_neg,norm_mul,Complex.norm_ofNat,norm_real,
    Real.norm_eq_abs,abs_of_pos hq]
lemma increment_q (hq : 0 < q) (h : ‖f y‖ ≤ M*q^3) (g : ‖f x‖ ≤ M*q^3)
    (he : ‖y-x‖ = q) :
    ‖dslope f x y‖ ≤ 2*M*q^2 := by
  apply (mul_le_mul_iff_right₀ hq).mp
  exact (increment h g he).trans_eq (by ring)
end Twist
end
end PartNewton

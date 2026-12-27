import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z02Circle

section PartLift
noncomputable section
namespace Twist.Angles
open Complex Filter Topology Set
variable {A : Angles} {t : ℝ} {d : ℝ → ℂ}

lemma safe_zero (he : A.sum 0 t = 0) (hd : Continuous d) (hg : (d t / A.vec t).im ≠ 0) :
    ∃ u ∈ 𝓝 t, Safe (A.sum 0) d u := by
  obtain ⟨c,hc,h⟩ := cross_lower (vec_ne he) hg
  have hh : ∀ᶠ v in 𝓝 t, 100000*|v-t| < c :=
    (show Continuous (fun v : ℝ => 100000*|v-t|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa)
  have he' : ∀ᶠ v in 𝓝 t, ‖d v-d t‖ < c/2 :=
    (hd.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using half_pos hc)
  refine ⟨{v | 100000*|v-t| < c ∧ ‖d v-d t‖ < c/2},hh.and he', c/2,half_pos hc,
    fun v hv y hy _ => ?_⟩
  obtain ⟨h₁,h₂⟩ := hv
  have hw := (expansion he v).trans
    (mul_le_mul_of_nonneg_right h₁.le (pow_nonneg (abs_nonneg _) _))
  let a := A.sum 0 v + y*d v
  let b := A.vec t * ((v-t:ℝ):ℂ) ^ A.order t + y*d t
  have hb : c*(|v-t|^A.order t+y) ≤ ‖b‖ := by
    simpa only [abs_pow,abs_of_nonneg hy,ofReal_pow,b] using h ((v-t)^A.order t) y
  have hh : ‖a-b‖ ≤ c*|v-t|^A.order t+y*(c/2) := by
    unfold a b;rw [add_sub_add_comm,← mul_sub]
    refine (norm_add_le _ _).trans (add_le_add hw ?_)
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_left h₂.le hy
  change _ ≤ ‖a‖
  have hn := norm_sub_norm_le b a
  rw [norm_sub_rev] at hn
  linarith only [hb,hh,hn]

lemma controlled (A : Angles) : ∃ p q : ℝ,
    Safe (A.sum 0) (A.steer p q) (Icc (-10) 10) := by
  obtain ⟨p,q,h⟩ := A.transverse
  refine ⟨p,q,safe_compact isCompact_Icc (fun t ht => ?_)⟩
  by_cases he : A.sum 0 t = 0
  · exact safe_zero he (A.continuous_steer p q) (h t ⟨ht,he⟩)
  exact safe_nonzero A.ct (A.continuous_steer p q) he
end Twist.Angles
end
end PartLift

section PartLever
noncomputable section
namespace Twist.Angles
open Many Osc Complex Finset
variable (A : Angles)

def tilt (p q : ℝ) (n : ℕ) : ℝ := if n=2 then 1 else if n=3 then p else if n=4 then q else 0
def tune (p q y : ℝ) : Tune := fun i n =>
  if i = 2 then A.germ n - n*A.germ 1 + y * tilt p q n else 0

lemma ready (p q y : ℝ) : Many.modify {2} (A.tune p q y) = A.tune p q y := by
  ext i n
  by_cases h : i=2
  · subst i
    by_cases hn : 2 ≤ n
    · simp [Many.modify,hn]
    have ha : n=0 ∨ n=1 := by omega
    rcases ha with rfl|rfl <;> simp [Many.modify,tune,germ,unit,tilt]
  simp [Many.modify,tune,h]

def jolted (K : ℕ) (p q y t : ℝ) :=
  ∑ n ∈ range (K+1), A.turn t n * cis (y*tilt p q n)
def move (t y : ℝ) (n : ℕ) := A.turn t n * (cis y-1)

lemma effect {K : ℕ} (hK : 4 ≤ K) (p q y t : ℝ) :
    A.jolted K p q y t - (A.ringAt K).val t =
      A.move t y 2 + A.move t (y*p) 3 + A.move t (y*q) 4 := by
  rw [jolted,Sound.val]
  simp_rw [term,Fin.sum_univ_eq_sum_range (A.turn t)]
  rw [← sum_sub_distrib]
  let u : Finset ℕ := {2,3,4}
  have hs : u ⊆ range (K+1) := by
    intro n hn;simp [u] at hn;rw [mem_range];omega
  rw [← sum_subset hs]
  · norm_num [u,tilt,move];ring
  intro n _ hn
  simp [u] at hn
  simp [tilt,hn.1,hn.2.1,hn.2.2,cis_zero]

lemma move_est (t y : ℝ) (n : ℕ) :
    ‖A.move t y n - (y:ℂ)*(A.turn t n*I)‖ ≤ y^2 := by
  have hh : ‖A.turn t n‖ ≤ 1 := by
    rw [turn_norm];exact pow_le_one₀ (decay_nn _) (by linarith [decay_bound.2])
  rw [move,show _ - (y:ℂ)*(A.turn t n*I) = A.turn t n * (cis y-1-y*I)
    from show A.turn t n*(cis y-1) - (y:ℂ)*(A.turn t n*I) = _ by ring,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hh).trans
  simpa only [sq_abs] using cis_two y
end Twist.Angles
end
end PartLever

section PartEnd
noncomputable section
namespace Twist.Angles
open Many Osc Complex Filter Topology Finset
variable (A : Angles)

lemma weighted :
    Summable (fun n : ℕ => (n:ℝ)*decay 2^n) := by
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖decay 2‖ < 1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (decay_nn _)];linarith [decay_bound.2])

def tax := ∑' n : ℕ, (n:ℝ)*(decay 2)^n
lemma tax_nn : 0 ≤ tax := tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg (decay_nn _) _)

lemma end_bound (K : ℕ) (t : ℝ) :
    ‖A.sum 0 t - (A.ringAt K).val t‖ ≤ tax/(K+1:ℝ) := by
  have he : HasSum (A.turn t) (A.sum 0 t) := by simpa only [pow_zero,mul_one] using A.sums 0 t
  rw [Sound.val]
  simp_rw [term,Fin.sum_univ_eq_sum_range (A.turn t)]
  rw [← he.tsum_eq,← he.summable.sum_add_tsum_nat_add (K+1),add_sub_cancel_left]
  have hs : Summable (fun n : ℕ => A.turn t (n+(K+1))) := (summable_nat_add_iff _).mpr he.summable
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs.norm) (by positivity : 0 ≤ (K:ℝ)+1)).trans
  rw [← tsum_mul_right]
  unfold tax
  rw [← weighted.sum_add_tsum_nat_add (K+1)]
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => mul_nonneg (by positivity)
    (pow_nonneg (decay_nn _) _))
  refine (hs.norm.mul_right _).tsum_le_tsum ?_ ((summable_nat_add_iff _).mpr weighted)
  intro n;rw [turn_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right (by push_cast;linarith) (pow_nonneg (decay_nn _) _)
end Twist.Angles
end
end PartEnd

section PartDrift
noncomputable section
namespace Twist.Angles
open Many Osc Complex Finset
variable (A : Angles)

lemma distance {K : ℕ} (hK : 4 ≤ K) (p q y t : ℝ) :
    ‖A.jolted K p q y t - (A.sum 0 t + y*A.steer p q t)‖ ≤
      tax / (K+1:ℝ) + (1+p^2+q^2)*y^2 := by
  let r := (A.ringAt K).val t
  have hh : ‖r - A.sum 0 t‖ ≤ tax/(K+1:ℝ) := by rw [norm_sub_rev];exact A.end_bound K t
  rw [show A.jolted K p q y t - (A.sum 0 t + y*A.steer p q t) = r-A.sum 0 t +
      (A.jolted K p q y t-r-y*A.steer p q t) by abel]
  apply (norm_add_le _ _).trans (add_le_add hh ?_)
  unfold r;rw [A.effect hK]
  let f (u : ℝ) (n : ℕ) := A.move t u n - u*(A.turn t n*I)
  have h : ‖f y 2 + f (y*p) 3 + f (y*q) 4‖ ≤ y^2 + (y*p)^2 + (y*q)^2 :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (A.move_est _ _ _) (A.move_est _ _ _))) (A.move_est _ _ _))
  convert h using 1
  · unfold f steer;push_cast;ring_nf
  ring

lemma steer_norm (p q t : ℝ) : ‖A.steer p q t‖ ≤ 1+|p|+|q| := by
  have hh (n) : ‖A.turn t n*I‖ ≤ 1 := by
    rw [norm_mul,norm_I,mul_one,turn_norm];exact pow_le_one₀ (decay_nn _) (by linarith [decay_bound.2])
  have he (a : ℝ) (n) : ‖(a:ℂ)*(A.turn t n*I)‖ ≤ |a| := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh n)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hh 2) (he p 3))) (he q 4))

lemma cis_n (t : ℝ) (n : ℕ) : cis (t*n)=cis t ^n := by
  induction n with
  | zero => simp [cis_zero]
  | succ n ih => push_cast;rw [mul_add,mul_one,cis_add,ih,pow_succ]

lemma wrap (t : ℝ) : ∃ w : ℝ, |w| ≤ Real.pi ∧ cis t = cis w := by
  have he := Complex.norm_mul_exp_arg_mul_I (cis t)
  rw [cis_norm,ofReal_one,one_mul] at he
  exact ⟨_,abs_arg_le_pi _,he.symm⟩

lemma jolted_congr {t w : ℝ} (h : cis t = cis w) (K : ℕ) (p q y : ℝ) :
    A.jolted K p q y t = A.jolted K p q y w := by
  simp only [jolted,turn,cis_n,cis_neg,h]
end Twist.Angles
end
end PartDrift

section PartDevice
noncomputable section
namespace Twist
open Many Osc Complex Angles

/-- Fixed choices of the two angular directions, independent of K. -/
structure Device where
  A : Angles
  p : ℝ
  q : ℝ
  c : ℝ
  pos : 0 < c
  lower : ∀ t ∈ Set.Icc (-10:ℝ) 10, ∀ y : ℝ, 0 ≤ y → y ≤ c →
    c*y ≤ ‖A.sum 0 t + y*A.steer p q t‖

lemma device : Nonempty Device := by
  obtain ⟨A⟩ := triangle
  obtain ⟨p,q,c,hc,hl⟩ := A.controlled
  exact ⟨A,p,q,c,hc,hl⟩

def wob (b : Base) := b.w (-1198976)
def Device.swing (D : Device) (b : Base) := D.A.tune D.p D.q (wob b)
def Device.amplitude (D : Device) (b : Base) (K : ℕ) := D.A.jolted K D.p D.q (wob b)
structure Sized (D : Device) (b : Base) (K : ℕ) : Prop extends Rich b where
  big : 4 ≤ K
  vast : b.w 1000000000000000 ≤ K
  fee : tax ≤ b.w 1
  cost : 1+D.p^2+D.q^2 ≤ b.w 1
  cap : 1+|D.p|+|D.q| ≤ b.w 1
  floor : b.w (-1) ≤ D.c

namespace Sized
variable {D : Device} {b : Base} {K : ℕ}

lemma close (h : Sized D b K) (t : ℝ) :
    ‖D.amplitude b K t - (D.A.sum 0 t + wob b*D.A.steer D.p D.q t)‖ ≤ b.w (-2000000) := by
  refine (D.A.distance h.big _ _ _ _).trans (b.add_le (i := -2000001) (j := -2000001)
    ?_ ?_ le_rfl le_rfl)
  · rw [div_le_iff₀ (by positivity)]
    apply h.fee.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (h.vast.trans (le_add_of_nonneg_right zero_le_one)) (b.nn _))
    rw [b.prod];exact b.le (by decide)
  unfold wob;rw [b.pow];exact b.mul_le h.cost le_rfl (b.nn _) (by decide)

lemma all (h : Sized D b K) (t : ℝ) : b.w (-1198978) ≤ ‖D.amplitude b K t‖ := by
  obtain ⟨w,hw,he⟩ := wrap t
  rw [Device.amplitude,D.A.jolted_congr he]
  have ht := h.close w
  have hy : wob b ≤ D.c := (b.le (by decide)).trans h.floor
  have hn : 0 ≤ wob b := b.nn _
  have ha := D.lower w (abs_le.mp (hw.trans (by linarith [Real.pi_lt_four]))) _ hn hy
  have hq := (mul_le_mul_of_nonneg_right h.floor hn).trans ha
  unfold wob at hq;rw [b.prod] at hq
  have hz := norm_sub_norm_le (D.A.sum 0 w + wob b*D.A.steer D.p D.q w) (D.amplitude b K w)
  rw [norm_sub_rev] at hz
  have hc : b.w (-1198978) + b.w (-2000000) ≤ b.w (-1 + (-1198976)) :=
    b.add (by decide) (by decide)
  change _ ≤ ‖D.amplitude b K w‖
  unfold wob at ht hz
  linarith only [hq,hz,ht,hc]

lemma core (h : Sized D b K) {t : ℝ} (ht : |t| ≤ b.w (-599488)) :
    ‖D.amplitude b K t‖ ≤ b.w (-1198972) := by
  refine (norm_le_norm_sub_add _ _).trans (b.add_le (h.close t)
    (j := -1198973) ?_ (by decide) le_rfl)
  apply b.lift_add (i := -1198975) (j := -1198975) _ _ (by decide) (by decide)
  · refine (D.A.quadratic t).trans (b.mul_le (h.num (by norm_num)) ?_
      (sq_nonneg _) (by decide : (1:ℤ)+ -1198976 ≤ -1198975))
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (b.pow ..)
  have hw : ‖(wob b:ℂ)‖ ≤ b.w (-1198976) := by
    rw [norm_real,Real.norm_eq_abs]
    exact (abs_of_nonneg (b.nn (-1198976))).le
  exact b.lift_mul hw ((D.A.steer_norm D.p D.q t).trans h.cap) (by decide)
end Sized
end Twist
end
end PartDevice

section PartMean
noncomputable section
namespace Twist
open Complex Osc MeasureTheory Metric
open scoped ComplexConjugate

lemma mean (f : ℂ → ℂ) (hf : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z) :
    (∫ t, f (turn t) ∂unitLaw) = f 0 := by
  have h : DiffContOnCl ℂ f (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    constructor
    · intro z hz
      exact (hf z ((mem_ball_zero_iff.mp hz).le)).differentiableWithinAt
    intro z hz
    rw [closure_ball _ one_ne_zero] at hz
    exact (hf z (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt
  refine Eq.trans ?_ h.circleAverage
  rw [Real.circleAverage_def,unitLaw,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have he (t : ℝ) : turn t = circleMap 0 1 (2*Real.pi*t) := by simp [turn,circleMap]
  simp_rw [he]
  simpa only [mul_zero,mul_one] using intervalIntegral.integral_comp_mul_left
    (a := 0) (b := 1) (fun t => f (circleMap 0 1 t)) Real.two_pi_pos.ne'

lemma center_sq {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℂ} {m : ℂ} (hi : Integrable f μ) (hs : Integrable (fun t => ‖f t‖^2) μ)
    (he : (∫ t, f t ∂μ) = m) :
    ‖m‖^2 + (∫ t, ‖f t-m‖^2 ∂μ) = ∫ t, ‖f t‖^2 ∂μ := by
  have hh : Integrable (fun t => (f t * conj m).re) μ := (hi.mul_const _).re
  have hn : (∫ t, (f t * conj m).re ∂μ) = ‖m‖^2 := by
    refine (integral_re (hi.mul_const (conj m))).trans ?_
    rw [integral_mul_const,he,mul_conj,normSq_eq_norm_sq]
    exact ofReal_re _
  simp_rw [← normSq_eq_norm_sq (f _ - m),normSq_sub,normSq_eq_norm_sq]
  have hu : Integrable (fun t => ‖f t‖^2+‖m‖^2) μ := hs.add (integrable_const _)
  rw [integral_sub hu (hh.const_mul 2),
    integral_add hs (integrable_const _),integral_const_mul,hn]
  simp;ring
end Twist
end
end PartMean

section PartGeo
noncomputable section
namespace Twist
open Many Osc Complex Finset
variable {z : ℂ} {p : ℕ}

lemma decay_low (h : 2 ≤ p) : decay p ≤ 3/4 := by
  have ht : 4/3 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by
    have : (2:ℝ) ≤ p := by exact_mod_cast h
    linarith)
  rw [Many.decay,inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num;exact ht
lemma decay_mid : 1/2 ≤ decay 3 := by
  have he : Real.sqrt (3:ℕ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [Many.decay,le_inv_comm₀ (by norm_num) (by positivity)]
  norm_num at *;assumption

def polyG (K : ℕ) (z : ℂ) := ∑ i ∈ range (K+1), z^i

lemma geo_cap (K : ℕ) (h : ‖z‖ ≤ 3/4) : ‖polyG K z‖ ≤ 4 := by
  apply (norm_sum_le _ _).trans
  have hh := (hasSum_geometric_of_lt_one (norm_nonneg z) (show ‖z‖ < 1 by linarith))
  simp_rw [norm_pow]
  refine (hh.summable.sum_le_tsum _ (fun i _ => by positivity)).trans ?_
  rw [hh.tsum_eq,inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma geo_floor (K : ℕ) (h : ‖z‖ ≤ 3/4) : 1/8 ≤ ‖polyG K z‖ := by
  have he := norm_sub_norm_le (1:ℂ) (z^(K+1))
  rw [norm_one,norm_pow,norm_sub_rev,← geom_sum_mul,norm_mul] at he
  have hr := norm_sub_le z 1;rw [norm_one] at hr
  have ht := pow_le_of_le_one (norm_nonneg z) (by linarith : ‖z‖ ≤ 1) (Nat.succ_ne_zero K)
  change ‖z‖^(K+1) ≤ ‖z‖ at ht
  unfold polyG;nlinarith [norm_nonneg (∑ i ∈ range (K+1), z^i)]

lemma geo_ne (K : ℕ) (h : ‖z‖ ≤ 3/4) : polyG K z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/8).trans_le (geo_floor K h))
lemma geo_zero (K : ℕ) : polyG K 0 = 1 := by
  rw [polyG,sum_range_succ']; simp

lemma geo_gap {K : ℕ} (hk : 1 ≤ K) (hl : 1/2 ≤ ‖z‖) (hu : ‖z‖ ≤ 3/4) :
    1/64 ≤ ‖1/polyG K z - 1‖ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have he : polyG (k+1) z - 1 = z * polyG k z := by
    simp only [polyG,sum_range_succ' _ (k+1),pow_succ',pow_zero,mul_sum]
    abel
  rw [div_sub_one (geo_ne _ hu),norm_div,norm_sub_rev,he,norm_mul,le_div_iff₀
    (norm_pos_iff.mpr (geo_ne _ hu))]
  nlinarith [geo_cap (k+1) hu,geo_floor k hu]
end Twist
end
end PartGeo

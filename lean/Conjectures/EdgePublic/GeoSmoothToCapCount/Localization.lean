import Conjectures.EdgePublic.GeoSmoothToCapCount.Recurrences

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def bracket (r : ℝ) := 1 + r^2
def weightR (a t r : ℝ) := (bracket (r / t)) ^ (-a)
def W (a t : ℝ) (x y : S d) := weightR a t (dist x y)
lemma bracket_pos (r : ℝ) : 0 < bracket r := by unfold bracket; positivity
lemma bracket_ge (r : ℝ) : 1 ≤ bracket r := le_add_of_nonneg_right (sq_nonneg _)
lemma weightR_cont (a t : ℝ) : Continuous (weightR a t) := by
  unfold weightR bracket
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
lemma Wcont (a t : ℝ) : Continuous (Function.uncurry (W (d:=d) a t)) :=
  (weightR_cont a t).comp (continuous_fst.dist continuous_snd)
lemma Wpos (a t : ℝ) (x y : S d) : 0 < W a t x y :=
  Real.rpow_pos_of_pos (bracket_pos _) _
lemma Wle {a : ℝ} (ha : 0 ≤ a) (x y : S d) : W a t x y ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (bracket_ge _) (by linarith)
lemma Wcomm (a t : ℝ) (x y : S d) : W a t x y = W a t y x := by
  unfold W
  rw [dist_comm]
lemma Wtheta (ht : 0 < t) (a : ℝ) (x y : S d) : W a t x y = theta t (dist x y)^a := by
  unfold W weightR theta bracket
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  congr 1
  field_simp
lemma WpowK (ht : 0 < t) (a : ℝ) (x y : S d) :
    W a t x y = t^(2*a) * powK t a x y := by
  rw [Wtheta ht]
  unfold theta powK
  rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_mul ht.le, Real.rpow_two,div_eq_mul_inv]
lemma Wmul (a b t : ℝ) (x y : S d) : W a t x y * W b t x y = W (a+b) t x y := by
  unfold W weightR
  rw [← Real.rpow_add (bracket_pos _), neg_add]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def envelope (d : ℕ) (a r : ℝ) := bracket r ^ (-(2*a-d+1) / 2)
lemma envelopeInt {a : ℝ} (ha : (d:ℝ) < 2*a) : Integrable (envelope d a) := by
  have he : (Module.finrank ℝ ℝ:ℝ) < 2*a-d+1 := by simp; linarith
  have hi := integrable_rpow_neg_one_add_norm_sq (μ:=volume) he
  unfold envelope bracket
  simpa only [Real.norm_eq_abs,sq_abs] using hi
lemma envelopePos (d : ℕ) (a r : ℝ) : 0 < envelope d a r :=
  Real.rpow_pos_of_pos (bracket_pos _) _
lemma envelopeCont (d : ℕ) (a : ℝ) : Continuous (envelope d a) := by
  unfold envelope bracket
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))

lemma bracketMajor (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : r^n ≤ bracket r ^ ((n:ℝ) / 2) := by
  have he : r ≤ Real.sqrt (bracket r) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by norm_num))
  rw [show (n:ℝ) / 2 = 1 / 2 * n by ring, Real.rpow_mul (bracket_pos _).le, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
  exact pow_le_pow_left₀ hr he n

lemma adensMajor (hd : 2 ≤ d) (a : ℝ) (ht : 0 < t) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 2) :
    weightR a t r * Adens d r ≤ t^(d-1) * envelope d a (r / t) := by
  have h₁ : 0 ≤ r / t := div_nonneg hr.1 ht.le
  have h₂ : Adens d r ≤ t^(d-1) * bracket (r / t) ^ (((d-1:ℕ):ℝ) / 2) := by
    apply (Adens_le_pow hd hr.1 hr.2).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (bracketMajor (d-1) h₁) (pow_nonneg ht.le _))
    rw [← mul_pow, mul_div_cancel₀ _ ht.ne']
  unfold weightR envelope
  apply (mul_le_mul_of_nonneg_left h₂ (Real.rpow_pos_of_pos (bracket_pos _) _).le).trans
  rw [mul_left_comm, ← Real.rpow_add (bracket_pos _), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
    show -a+((d:ℝ)-1) / 2 = -(2*a-d+1) / 2 by ring]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def moment (d : ℕ) (a : ℝ) := 1 + (∫ r, envelope d a r) / Afunc d 2
lemma moment_pos (hd : 2 ≤ d) (a : ℝ) : 0 < moment d a := by
  have hi : 0 ≤ ∫ r, envelope d a r := integral_nonneg fun r => (envelopePos d a r).le
  have h := Afunc_pos hd (by norm_num : (0:ℝ)<2) le_rfl
  unfold moment
  positivity

lemma Wupper (hd : 2 ≤ d) {a : ℝ} (ha : (d:ℝ) < 2*a) (ht : 0 < t) (z : S d) :
    (∫ y, W a t y z ∂sigma d) ≤ moment d a * t^d := by
  have hg : Continuous (fun r => t^(d-1)*envelope d a (r / t)) :=
    continuous_const.mul ((envelopeCont d a).comp (continuous_id.div_const t))
  have hf : IntervalIntegrable (fun r => weightR a t r * Adens d r) volume 0 2 :=
    ((weightR_cont a t).mul (continuous_Adens hd)).intervalIntegrable _ _
  have hr : (0:ℝ) ≤ 2 := by norm_num
  have he := integral_dist_annulus_sphere hd z le_rfl hr le_rfl (weightR_cont a t).measurable
    (fun _ _ => (Real.rpow_pos_of_pos (bracket_pos _) _).le) hf
  rw [show {w : S d | 0 ≤ dist w.val z.val ∧ dist w.val z.val ≤ 2} = Set.univ from
    Set.eq_univ_of_forall fun w => ⟨dist_nonneg,sphere_dist_le_two w z⟩,setIntegral_univ] at he
  change (∫ y, weightR a t (dist y.val z.val) ∂sigma d) ≤ _
  rw [he]
  have hp := Afunc_pos hd (by norm_num : (0:ℝ) < 2) le_rfl
  apply le_trans (div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hr hf
    (hg.intervalIntegrable _ _) (fun _ h => adensMajor hd a ht h)) hp.le)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ ht.ne',
    zero_div, smul_eq_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d),
    intervalIntegral.integral_of_le (by positivity)]
  have hh := setIntegral_le_integral (s:=Set.Ioc 0 (2 / t)) (envelopeInt ha)
    (Eventually.of_forall fun r => (envelopePos d a r).le)
  unfold moment
  rw [mul_comm (t^d),mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [div_le_div_of_nonneg_right hh hp.le]) (by positivity)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


lemma Wint (μ : Measure (S d)) [IsFiniteMeasure μ] (a t : ℝ) (z : S d) :
    Integrable (fun y => W a t y z) μ :=
  (frozeRight (Wcont a t) z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma lowerBall {μ : Measure (S d)} [IsFiniteMeasure μ] {g : S d → ℝ} (hi : Integrable g μ)
    (hn : ∀ y, 0 ≤ g y) (z : S d) (r c : ℝ) (hc : ∀ y, dist y z < r → c ≤ g y) :
    μ.real (Metric.ball z r) * c ≤ ∫ y, g y ∂μ := by
  have hs : MeasurableSet (Metric.ball z r) := Metric.isOpen_ball.measurableSet
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  apply integral_mono ((integrable_const _).indicator hs) hi
  intro y
  by_cases h : y ∈ Metric.ball z r
  · rw [Set.indicator_of_mem h]
    exact hc y h
  rw [Set.indicator_of_notMem h]
  exact hn y

def lowMoment (d : ℕ) (a : ℝ) := cA d / Afunc d 2 * (2:ℝ)^(-a)
lemma lowMoment_pos (hd : 2 ≤ d) (a : ℝ) : 0 < lowMoment d a := by
  have := cA_pos hd
  have hp := Afunc_pos hd (by norm_num : (0:ℝ)<2) le_rfl
  unfold lowMoment
  positivity

lemma Wlarge {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {x y : S d} (hxy : dist x y ≤ t) :
    (2:ℝ)^(-a) ≤ W a t x y := by
  unfold W weightR
  apply Real.rpow_le_rpow_of_nonpos (bracket_pos _) _ (by linarith)
  unfold bracket
  have h := (div_le_one ht).mpr hxy
  nlinarith [show 0 ≤ dist x y / t by positivity]

lemma Wlow (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (ht' : t ≤ 2) (z : S d) :
    lowMoment d a * t^d ≤ (∫ y, W a t y z ∂sigma d) := by
  apply le_trans _ (lowerBall (Wint _ a t z) (fun y => (Wpos _ _ y z).le)
    z t (2^(-a)) (fun _ hy => Wlarge ha ht hy.le))
  rw [ballArea hd z ht ht']
  have hp := Afunc_pos hd (by norm_num : (0:ℝ)<2) le_rfl
  unfold lowMoment
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (cA_mul_pow_le_Afunc hd ht.le ht') hp.le) (by positivity : 0 ≤ (2:ℝ)^(-a)))
  exact le_of_eq (by ring)
end CapScale
end

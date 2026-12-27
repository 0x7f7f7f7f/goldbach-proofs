import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Zeros
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.ZeroBands.Ordinates

noncomputable section
namespace Annulus
namespace Counts

section
/- A positive fourth-power smoothing kernel. Only its mass and first
absolute moment are needed, so both can be left unnormalized. -/

open MeasureTheory AM110Seed AM110Proof

def k (x : ℝ) : ℝ := Real.sinc (x/2)^4 / 2

lemma k_cont : Continuous k := by
  unfold k
  exact ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 4).div_const _

lemma k_nonneg (x : ℝ) : 0 ≤ k x := by unfold k; positivity

lemma k_sinc (x : ℝ) : k x = sincSq (x/2)^2 / 2 := by
  unfold k sincSq Real.sinc
  split <;> ring

lemma k_lower {x : ℝ} (hx : |x| ≤ 1) : 1 / 32 ≤ k x := by
  have hb : |x/2| ≤ 1/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr
  rw [k_sinc]
  nlinarith [sincSq_lower hb]

lemma k_upper (x : ℝ) : k x ≤ 1 := by
  rw [k_sinc]
  nlinarith [sincSq_nonneg (x/2),sincSq_le_one (x/2)]

lemma k_decay (x : ℝ) : k x * x^4 ≤ 8 := by
  by_cases hx : x = 0
  · norm_num [hx]
  have hn : x/2 ≠ 0 := by positivity
  rw [k_sinc]
  calc
    _ ≤ ((x/2)^2)⁻¹ ^ 2 / 2 * x^4 := by
      gcongr
      · exact sincSq_nonneg _
      · exact sincSq_le_inv_sq hn
    _ = 8 := by field_simp; ring

lemma k_weight (x : ℝ) : k x * (1 + |x|) ≤ 64 * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc]
  have h : 1 + |x| ≤ 2+x^2 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have h' : (1+|x|)*(1+x^2) ≤ 4 + 4*x^4 :=
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+x^2)).trans
      (by nlinarith [sq_nonneg (x^2-1),sq_nonneg x])
  refine (mul_le_mul_of_nonneg_left h' (k_nonneg x)).trans ?_
  linarith only [k_decay x,k_upper x]

lemma moment_int : Integrable (fun x => k x * (1+|x|)) := by
  refine (integrable_inv_one_add_sq.const_mul 64).mono'
    (k_cont.mul (continuous_const.add continuous_id.abs)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (k_nonneg _) (by positivity))]
  exact k_weight x

lemma k_int : Integrable k := by
  refine moment_int.mono' k_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (k_nonneg x)]
  exact le_mul_of_one_le_right (k_nonneg _) (by simp)

def mass := ∫ x : ℝ, k x
def moment := ∫ x : ℝ, k x * (1+|x|)

lemma mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_ne_zero k_cont k_int k_nonneg
    (show k 0 ≠ 0 by norm_num [k])

lemma moment_nonneg : 0 ≤ moment :=
  integral_nonneg fun x => mul_nonneg (k_nonneg x) (by positivity)

lemma real_integral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, (f t).re) = (∫ t in a..b, f t).re :=
  Complex.reCLM.intervalIntegral_comp_comm hf

private lemma full_cos_ne {x : ℝ} (hx : x ≠ 0) :
    (∫ u in (-2:ℝ)..2, spline u * Real.cos (x*u)) = Real.sinc (x/2)^4 := by
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hi : IntervalIntegrable
      (fun u : ℝ => (spline u:ℂ)*Complex.exp (((x:ℂ)*Complex.I)*(u:ℂ))) volume (-2) 2 := by
    exact ((Complex.continuous_ofReal.comp spline_continuous).mul (by fun_prop)).intervalIntegrable _ _
  simp_rw [← cos_integrand_re spline]
  rw [real_integral hi,spline_exp (mul_ne_zero hx' Complex.I_ne_zero)]
  have he : ((x:ℂ)*Complex.I/2) = ((x/2:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [neg_div, he, show Complex.exp (((x/2:ℝ):ℂ)*Complex.I) -
    Complex.exp (-(((x/2:ℝ):ℂ)*Complex.I)) =
      2*Complex.sinh (((x/2:ℝ):ℂ)*Complex.I) by unfold Complex.sinh; ring,
    Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sinc_of_ne_zero (by positivity)]
  have he' : 2*((Real.sin (x/2):ℂ)*Complex.I) / ((x:ℂ)*Complex.I) =
      ((Real.sin (x/2)/(x/2) : ℝ):ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero]
  rw [he',← Complex.ofReal_pow,Complex.ofReal_re]

lemma k_cos (x : ℝ) : k x = ∫ u in (0:ℝ)..2, spline u * Real.cos (x*u) := by
  have hc : Continuous (fun t : ℝ => ∫ u in (-2:ℝ)..2, spline u * Real.cos (t*u)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t u : ℝ => spline u * Real.cos (t*u)) ?_ continuous_const
    exact (spline_continuous.comp continuous_snd).mul (by fun_prop)
  have hall := Continuous.ext_on (dense_compl_singleton (0:ℝ)) hc
    ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 4)
    (fun t ht => full_cos_ne (x := t) ht)
  have he : (∫ u in (-2:ℝ)..2, spline u * Real.cos (x*u)) = Real.sinc (x/2)^4 :=
    congrFun hall x
  have hf : Continuous (fun u => spline u * Real.cos (x*u)) :=
    spline_continuous.mul (by fun_prop)
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := 2)
    (fun u => spline u * Real.cos (x*u))
  simp only [spline_even, mul_neg, Real.cos_neg,neg_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-2) 0) (hf.intervalIntegrable 0 2),← hn] at he
  unfold k
  linarith

lemma k_phase (x : ℝ) : k x = ∫ u in (0:ℝ)..2, spline u * (e (x*u)).re := by
  rw [k_cos]
  have he (t : ℝ) : (e t).re = Real.cos t := by
    rw [e,mul_comm,Complex.exp_ofReal_mul_I]
    simp [-Complex.ofReal_cos]
  simp_rw [he]

end

section
/- Finite duality on the ordinates. Positivity of the spatial kernel
lets an arbitrary real sign pattern lose no more than the unsigned energy. -/

open MeasureTheory Finset ZeroWindows
open AM110Seed (spline spline_bounds spline_continuous)
open scoped ComplexConjugate

def wt (y : ℝ) := (mult y:ℝ)
lemma wt_nonneg (y : ℝ) : 0 ≤ wt y := by unfold wt; positivity

def pairs (G : Finset ℝ) (X : ℝ) (a b f : ℝ → ℝ) : ℝ :=
  ∑ y ∈ G, ∑ z ∈ G, a y * b z * f (X*(y-z))

def wave (G : Finset ℝ) (a : ℝ → ℝ) (v : ℝ) : ℂ :=
  ∑ y ∈ G, (a y:ℂ) * e (v*y)

def area (G : Finset ℝ) (X : ℝ) := ∫ u in (0:ℝ)..2, energy G (X*u)

def cost (G : Finset ℝ) (X : ℝ) (F : ℝ → ℂ) :=
  ∫ u in (0:ℝ)..2, energy G (X*u) * ‖F u‖^2

lemma area_nonneg (G : Finset ℝ) (X : ℝ) : 0 ≤ area G X :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => energy_nonneg _ _)

lemma pairs_mono (G : Finset ℝ) (X : ℝ) {f g : ℝ → ℝ} (h : ∀ d, f d ≤ g d) :
    pairs G X wt wt f ≤ pairs G X wt wt g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _) (mul_nonneg (wt_nonneg _) (wt_nonneg _))

lemma pairs_add (G : Finset ℝ) (X : ℝ) (a b f g : ℝ → ℝ) :
    pairs G X a b (fun d => f d + g d) = pairs G X a b f + pairs G X a b g := by
  simp only [pairs,mul_add,sum_add_distrib]

lemma pairs_sub (G : Finset ℝ) (X : ℝ) (a b f g : ℝ → ℝ) :
    pairs G X a b (fun d => f d - g d) = pairs G X a b f - pairs G X a b g := by
  simp only [pairs,mul_sub,sum_sub_distrib]

lemma pairs_mul (G : Finset ℝ) (X : ℝ) (a b : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    pairs G X a b (fun d => c * f d) = c * pairs G X a b f := by
  unfold pairs
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma wave_cont (G : Finset ℝ) (a : ℝ → ℝ) : Continuous (wave G a) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (e_cont.comp (continuous_id.mul continuous_const))

lemma wave_wt (G : Finset ℝ) (v : ℝ) : wave G wt v = signal G v := by
  simp only [wave,wt,Complex.ofReal_natCast]
  rfl

lemma signal_sq (G : Finset ℝ) (v : ℝ) : ‖wave G wt v‖^2 = energy G v := by
  rw [wave_wt,energy,Complex.normSq_eq_norm_sq]

lemma pair_expansion (G : Finset ℝ) (X : ℝ) (a b : ℝ → ℝ) (u : ℝ) (c : ℂ) :
    spline u * (wave G a (X*u) * conj (wave G b (X*u)) * c).re =
      ∑ y ∈ G, ∑ z ∈ G, a y * b z * (spline u * (e (X*(y-z)*u) * c).re) := by
  unfold wave
  rw [map_sum,sum_mul,sum_mul,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum,sum_mul,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have he : e (X*u*y) * conj (e (X*u*z)) = e (X*(y-z)*u) := by
    rw [← show e (-(X*u*z)) = conj (e (X*u*z)) from e_neg _,← e_add]
    congr 1
    ring
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm (a y:ℂ) _ (b z:ℂ) _,he,
    ← Complex.ofReal_mul,mul_assoc,Complex.re_ofReal_mul]
  ring

lemma transform (G : Finset ℝ) (X : ℝ) (a b : ℝ → ℝ)
    {F : ℝ → ℂ} (hf : Continuous F) :
    pairs G X a b (fun d => ∫ u in (0:ℝ)..2, spline u * (e (d*u) * F u).re) =
      ∫ u in (0:ℝ)..2, spline u * (wave G a (X*u) * conj (wave G b (X*u)) * F u).re := by
  let L := fun y z u : ℝ => a y * b z * (spline u * (e (X*(y-z)*u) * F u).re)
  have hc (y z : ℝ) : Continuous (L y z) :=
    continuous_const.mul (spline_continuous.mul
      (Complex.continuous_re.comp ((e_cont.comp (continuous_const.mul continuous_id)).mul hf)))
  simp_rw [pair_expansion]
  rw [intervalIntegral.integral_finsetSum (f := fun y u => ∑ z ∈ G, L y z u)
    (fun y _ => (continuous_finsetSum _ (fun z _ => hc y z)).intervalIntegrable _ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := L y)
    (fun z _ => (hc y z).intervalIntegrable _ _)]
  exact sum_congr rfl fun z _ => (intervalIntegral.integral_const_mul _ _).symm

lemma translate_le (G : Finset ℝ) (X p : ℝ) :
    pairs G X wt wt (fun d => k (d-p)) ≤ area G X := by
  let F := fun u : ℝ => e (-(p*u))
  have hf : Continuous F := e_cont.comp (continuous_const.mul continuous_id).neg
  have h (d : ℝ) : k (d-p) = ∫ u in (0:ℝ)..2, spline u * (e (d*u) * F u).re := by
    rw [k_phase]
    simp_rw [sub_mul,sub_eq_add_neg,e_add]
    rfl
  simp_rw [h]
  rw [transform G X wt wt hf]
  have hw := (wave_cont G wt).comp (continuous_const.mul continuous_id : Continuous fun u => X*u)
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((spline_continuous.mul (Complex.continuous_re.comp ((hw.mul hw.star).mul hf))).intervalIntegrable _ _)
    (((energy_continuous G).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _) ?_
  intro u _
  have hn : (wave G wt (X*u) * conj (wave G wt (X*u)) * F u).re ≤ energy G (X*u) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul,norm_mul,Complex.norm_conj,show ‖F u‖ = 1 from e_norm _,mul_one,
      ← sq,signal_sq]
  exact (mul_le_mul_of_nonneg_left hn (spline_bounds _).1).trans
    (mul_le_of_le_one_left (energy_nonneg _ _) (by linarith [(spline_bounds u).2]))

lemma signed_le (G : Finset ℝ) (X : ℝ) {a : ℝ → ℝ} (ha : ∀ y, |a y| ≤ wt y) :
    (∫ u in (0:ℝ)..2, spline u * ‖wave G a (X*u)‖^2) ≤ area G X := by
  have he : pairs G X a a k =
      ∫ u in (0:ℝ)..2, spline u * ‖wave G a (X*u)‖^2 := by
    have h := transform G X a a (F := fun _ => 1) continuous_const
    simp only [mul_one,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,← k_phase] at h
    exact h
  rw [← he]
  refine le_trans ?_ (translate_le G X 0)
  refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  simp only [sub_zero]
  refine mul_le_mul_of_nonneg_right ?_ (k_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (ha y) (ha z) (abs_nonneg _) (wt_nonneg _)

lemma dual_le (G : Finset ℝ) (X : ℝ) {a : ℝ → ℝ} (ha : ∀ y, |a y| ≤ wt y)
    {F : ℝ → ℂ} (hf : Continuous F) :
    pairs G X a wt (fun d => ∫ u in (0:ℝ)..2, spline u * (e (d*u) * F u).re) ≤
      area G X + cost G X F := by
  rw [transform G X a wt hf]
  have hm : Continuous (fun u : ℝ => X*u) := continuous_const.mul continuous_id
  have hw := (wave_cont G a).comp hm
  have hv := (wave_cont G wt).comp hm
  have hi : IntervalIntegrable (fun u => spline u * ‖wave G a (X*u)‖^2) volume 0 2 :=
    (spline_continuous.mul (hw.norm.pow 2)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u => energy G (X*u) * ‖F u‖^2) volume 0 2 :=
    (((energy_continuous G).comp hm).mul (hf.norm.pow 2)).intervalIntegrable _ _
  refine le_trans ?_ (add_le_add (signed_le G X ha) le_rfl)
  unfold cost
  rw [← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((spline_continuous.mul (Complex.continuous_re.comp ((hw.mul hv.star).mul hf))).intervalIntegrable _ _)
    (hi.add hj) ?_
  intro u _
  have h : (wave G a (X*u) * conj (wave G wt (X*u)) * F u).re ≤
      ‖wave G a (X*u)‖^2 + energy G (X*u) * ‖F u‖^2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj,← signal_sq]
    nlinarith only [sq_nonneg (‖wave G a (X*u)‖ - ‖wave G wt (X*u)‖ * ‖F u‖),
      sq_nonneg ‖wave G a (X*u)‖,sq_nonneg (‖wave G wt (X*u)‖ * ‖F u‖)]
  refine (mul_le_mul_of_nonneg_left h (spline_bounds u).1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left
    (mul_nonneg (energy_nonneg _ _) (sq_nonneg _)) (by linarith [(spline_bounds u).2]))

end

section
/- Compare boxes with equal total mass in the rescaled ordinate variable.
The first-order estimate at frequency zero also controls the exponentially
decaying term in the form factor estimate. -/

open MeasureTheory AM110Seed

def blur (p q d : ℝ) := ∫ t in p..q, k (d-t)
def rect (p q u : ℝ) : ℂ := ∫ t in p..q, e (-(t*u))
def delta (p q R w u : ℝ) : ℂ := rect p q u - (w:ℂ) * rect (-R) 0 u

lemma rect_cont (p q : ℝ) : Continuous (rect p q) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u t : ℝ => e (-(t*u))) ?_ p q
  exact e_cont.comp (continuous_snd.mul continuous_fst).neg

lemma delta_cont (p q R w : ℝ) : Continuous (delta p q R w) :=
  (rect_cont p q).sub (continuous_const.mul (rect_cont (-R) 0))

lemma blur_transform (p q d : ℝ) :
    blur p q d = ∫ u in (0:ℝ)..2, spline u * (e (d*u)*rect p q u).re := by
  let f := fun t u : ℝ => spline u * (e ((d-t)*u)).re
  have hc : Continuous (Function.uncurry f) := by
    exact (spline_continuous.comp continuous_snd).mul
      (Complex.continuous_re.comp (e_cont.comp
        ((continuous_const.sub continuous_fst).mul continuous_snd)))
  have hi : IntegrableOn (Function.uncurry f) (Set.uIoc p q ×ˢ Set.uIoc (0:ℝ) 2) :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  unfold blur
  simp_rw [k_phase]
  rw [intervalIntegral_intervalIntegral_swap (F := f) hi]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have he : Continuous (fun t => e (d*u) * e (-(t*u))) :=
    continuous_const.mul (e_cont.comp (continuous_id.mul continuous_const).neg)
  unfold f
  simp_rw [sub_mul,sub_eq_add_neg,e_add]
  rw [intervalIntegral.integral_const_mul,real_integral (he.intervalIntegrable p q),
    intervalIntegral.integral_const_mul]
  rfl

lemma blur_sub (p q R w d : ℝ) :
    blur p q d - w * blur (-R) 0 d =
      ∫ u in (0:ℝ)..2, spline u * (e (d*u)*delta p q R w u).re := by
  have hc (a b : ℝ) :
      Continuous (fun u => spline u * (e (d*u)*rect a b u).re) :=
    spline_continuous.mul (Complex.continuous_re.comp
      ((e_cont.comp (continuous_const.mul continuous_id)).mul (rect_cont a b)))
  rw [blur_transform,blur_transform,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hc p q).intervalIntegrable _ _)
      (((hc (-R) 0).intervalIntegrable _ _).const_mul w)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [delta,mul_sub (e _),mul_left_comm (e _),Complex.sub_re,Complex.re_ofReal_mul]
  ring

variable {p q R w u : ℝ}

lemma rect_length (hpq : p ≤ q) (u : ℝ) : ‖rect p q u‖ ≤ q-p := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => e (-(t*u))) (a := p) (b := q) (C := 1)
      (fun t _ => (e_norm _).le)).trans_eq ?_
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hpq)]

lemma rect_flat (hpq : p ≤ q) (hp : -R ≤ p) (hq : q ≤ R) (u : ℝ) :
    ‖rect p q u - ((q-p:ℝ):ℂ)‖ ≤ R * |u| * (q-p) := by
  have hi : Continuous (fun t : ℝ => e (-(t*u))) :=
    e_cont.comp (continuous_id.mul continuous_const).neg
  have he : ((q-p:ℝ):ℂ) = ∫ _t in p..q, (1:ℂ) := by
    rw [intervalIntegral.integral_const,Complex.real_smul,mul_one]
  rw [rect,he,← intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  rw [← abs_of_nonneg (sub_nonneg.mpr hpq)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [Set.uIoc_of_le hpq] at ht
  have ht' : |t| ≤ R := abs_le.mpr ⟨hp.trans ht.1.le,ht.2.trans hq⟩
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t*u))).trans ?_
  rw [Real.norm_eq_abs,abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)

lemma rect_osc (p q u : ℝ) : |u| * ‖rect p q u‖ ≤ 2 := by
  by_cases hu : u = 0
  · norm_num [hu]
  let c := -Complex.I * (u:ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hu)
  have hn : ‖c‖ = |u| := by simp [c]
  have he (t : ℝ) : e (-(t*u)) = Complex.exp (c * (t:ℂ)) := by
    unfold e c
    push_cast
    ring_nf
  unfold rect
  simp_rw [he]
  rw [integral_exp_mul_complex hc,norm_div,hn,mul_div_cancel₀ _ (abs_ne_zero.mpr hu),
    ← he,← he]
  exact (norm_sub_le _ _).trans (by rw [e_norm,e_norm]; norm_num)

structure Matched (p q R w : ℝ) : Prop where
  ordered : p ≤ q
  radius : 0 < R
  left : -R ≤ p
  right : q ≤ R
  nonneg : 0 ≤ w
  small : w ≤ 1
  balance : w * R = q-p

lemma delta_length (h : Matched p q R w) (u : ℝ) : ‖delta p q R w u‖ ≤ 2*(q-p) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg]
  have hr := rect_length (neg_nonpos.mpr h.radius.le) u
  rw [zero_sub,neg_neg] at hr
  linarith only [rect_length h.ordered u,mul_le_mul_of_nonneg_left hr h.nonneg,h.balance]

lemma delta_flat (h : Matched p q R w) (u : ℝ) :
    ‖delta p q R w u‖ ≤ 2*(q-p)*R*|u| := by
  have hb : ((q-p:ℝ):ℂ) = (w:ℂ)*R := by rw [← Complex.ofReal_mul,h.balance]
  have he : delta p q R w u =
      (rect p q u - ((q-p:ℝ):ℂ)) - (w:ℂ)*(rect (-R) 0 u - R) := by
    rw [hb,delta]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg]
  have hr := rect_flat (neg_nonpos.mpr h.radius.le) le_rfl h.radius.le u
  rw [zero_sub,neg_neg] at hr
  have hb' : w * (R * |u| * R) = (q-p)*R*|u| := by rw [← h.balance]; ring
  linarith only [rect_flat h.ordered h.left h.right u,
    mul_le_mul_of_nonneg_left hr h.nonneg,hb']

lemma delta_osc (h : Matched p q R w) (u : ℝ) : |u| * ‖delta p q R w u‖ ≤ 4 := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg u)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg,mul_add,
    mul_left_comm |u| w]
  linarith only [rect_osc p q u,mul_le_mul_of_nonneg_left (rect_osc (-R) 0 u) h.nonneg,h.small]

end

section
/- The two endpoints are arbitrary. The smoothing error is charged to
pairs in translated short intervals using positivity on the central lobe. -/

open MeasureTheory Finset ZeroWindows

variable {p q R X : ℝ}

structure Box (p q : ℝ) (f : ℝ → ℝ) : Prop where
  values : ∀ d, f d = 0 ∨ f d = 1
  inner : ∀ d, p < d → d < q → f d = 1
  outer : ∀ d, d < p ∨ q < d → f d = 0

def edge (d t : ℝ) := {x : ℝ | |d| ≤ |x|}.indicator k t
def loss (d : ℝ) := ∫ t : ℝ, edge d t

lemma edge_int (d : ℝ) : Integrable (edge d) :=
  k_int.indicator (measurableSet_le measurable_const measurable_id.abs)

lemma edge_nonneg (d t : ℝ) : 0 ≤ edge d t :=
  Set.indicator_nonneg (fun _ _ => k_nonneg _) _

private lemma point_error {f : ℝ → ℝ} (hf : Box p q f) (d t : ℝ) :
    |k t * f d - (Set.Ioc (d-q) (d-p)).indicator k t| ≤ edge (d-p) t + edge (d-q) t := by
  have hu : |k t * f d - (Set.Ioc (d-q) (d-p)).indicator k t| ≤ k t := by
    rcases hf.values d with h|h <;> rw [h,Set.indicator] <;> split <;>
      simp [abs_of_nonneg (k_nonneg t),k_nonneg t]
  by_cases hp : |d-p| ≤ |t|
  · refine hu.trans (le_add_of_le_of_nonneg ?_ (edge_nonneg _ _))
    exact (Set.indicator_of_mem hp k).ge
  by_cases hq : |d-q| ≤ |t|
  · refine hu.trans (le_add_of_nonneg_of_le (edge_nonneg _ _) ?_)
    exact (Set.indicator_of_mem hq k).ge
  have ha := lt_of_not_ge hp
  have hb := lt_of_not_ge hq
  have he : k t * f d = (Set.Ioc (d-q) (d-p)).indicator k t := by
    by_cases h : t ∈ Set.Ioc (d-q) (d-p)
    · rw [Set.indicator_of_mem h,hf.inner d,mul_one]
      · by_contra! hh
        rw [abs_of_nonpos (sub_nonpos.mpr hh)] at ha
        linarith [h.2,neg_le_abs t]
      · by_contra! hh
        rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hb
        linarith [h.1,le_abs_self t]
    · rw [Set.indicator_of_notMem h,hf.outer d,mul_zero]
      by_contra! hh
      rw [abs_of_nonneg (sub_nonneg.mpr hh.1)] at ha
      rw [abs_of_nonpos (sub_nonpos.mpr hh.2)] at hb
      exact h ⟨by linarith [neg_le_abs t],by linarith [le_abs_self t]⟩
  rw [he,sub_self,abs_zero]
  exact add_nonneg (edge_nonneg _ _) (edge_nonneg _ _)

lemma blur_error {f : ℝ → ℝ} (hf : Box p q f) (hpq : p ≤ q) (d : ℝ) :
    |mass * f d - blur p q d| ≤ loss (d-p) + loss (d-q) := by
  have hi := (k_int.mul_const (f d)).sub (k_int.indicator
    (measurableSet_Ioc (a := d-q) (b := d-p)))
  rw [blur,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_of_le (sub_le_sub_left hpq d),
    ← integral_indicator measurableSet_Ioc,mass,← integral_mul_const,
    ← integral_sub (k_int.mul_const (f d)) (k_int.indicator measurableSet_Ioc),
    loss,loss,← integral_add (edge_int _) (edge_int _)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hi.abs ((edge_int _).add (edge_int _)) (point_error hf d))

lemma area_contract (G : Finset ℝ) (X : ℝ) (hr : 1 ≤ R) :
    area G (X/R) ≤ R * area G X := by
  have hr' : 0 < R := by linarith
  have hc : Continuous (fun u => energy G (X*u)) :=
    (energy_continuous G).comp (continuous_const.mul continuous_id)
  unfold area
  simp_rw [show ∀ u, X/R*u = X*(u/R) from fun u => by ring]
  rw [intervalIntegral.integral_comp_div (fun u => energy G (X*u)) hr'.ne',
    zero_div,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hr'.le
  exact intervalIntegral.integral_mono_interval le_rfl (by positivity)
    (div_le_self (by norm_num) hr) (Filter.Eventually.of_forall fun _ => energy_nonneg _ _)
    (hc.intervalIntegrable _ _)

lemma near_pairs (G : Finset ℝ) (X p t : ℝ) :
    pairs G X wt wt (fun d => if |d-p| ≤ |t| then 1 else 0) ≤
      32 * ((1+|t|) * area G X) := by
  let r := 1 + |t|
  have hr : 1 ≤ r := le_add_of_nonneg_right (abs_nonneg _)
  have hr' : 0 < r := by linarith
  have he : pairs G X wt wt (fun d => k ((d-p)/r)) =
      pairs G (X/r) wt wt (fun d => k (d - p/r)) := by
    unfold pairs
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [show (X*(y-z)-p)/r = X/r*(y-z)-p/r by ring]
  calc
    _ ≤ pairs G X wt wt (fun d => 32 * k ((d-p)/r)) := by
      apply pairs_mono
      intro d
      split
      · rename_i hd
        have hb : |(d-p)/r| ≤ 1 := by
          rw [abs_div,abs_of_pos hr',div_le_iff₀ hr',one_mul]
          exact hd.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
        linarith [k_lower hb]
      · exact mul_nonneg (by norm_num) (k_nonneg _)
    _ = 32 * pairs G (X/r) wt wt (fun d => k (d - p/r)) := by
      rw [pairs_mul G X wt wt 32 (fun d => k ((d-p)/r)),he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((translate_le G (X/r) (p/r)).trans (area_contract G X hr)) (by norm_num)

lemma edge_sum (G : Finset ℝ) (X p : ℝ) :
    pairs G X wt wt (fun d => loss (d-p)) ≤ 32 * moment * area G X := by
  let f := fun y z t : ℝ => wt y * wt z * edge (X*(y-z)-p) t
  have hi (y z : ℝ) : Integrable (f y z) := (edge_int _).const_mul _
  have hj (y : ℝ) : Integrable (fun t => ∑ z ∈ G, f y z t) :=
    integrable_finsetSum _ fun z _ => hi y z
  have he : pairs G X wt wt (fun d => loss (d-p)) =
      ∫ t : ℝ, ∑ y ∈ G, ∑ z ∈ G, f y z t := by
    rw [integral_finsetSum _ (fun y _ => hj y)]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ (fun z _ => hi y z)]
    exact sum_congr rfl fun z _ => (integral_const_mul _ _).symm
  rw [he]
  calc
    _ ≤ ∫ t : ℝ, k t * (1+|t|) * (32 * area G X) := by
      refine integral_mono (integrable_finsetSum _ fun y _ => hj y)
        (moment_int.mul_const _) (fun t => ?_)
      have ht := mul_le_mul_of_nonneg_left (near_pairs G X p t) (k_nonneg t)
      refine le_trans (le_of_eq ?_) (ht.trans_eq (by ring))
      unfold pairs
      simp only [mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      simp only [f,edge,Set.indicator,Set.mem_ofPred_eq]
      split <;> ring
    _ = _ := by rw [integral_mul_const,moment]; ring

lemma sharp_error (G : Finset ℝ) (X : ℝ) {a : ℝ → ℝ} (ha : ∀ y, |a y| ≤ wt y)
    {f : ℝ → ℝ} (hf : Box p q f) (hpq : p ≤ q) :
    |mass * pairs G X a wt f - pairs G X a wt (blur p q)| ≤ 64 * moment * area G X := by
  rw [← pairs_mul,← pairs_sub]
  calc
    _ ≤ pairs G X wt wt (fun d => loss (d-p) + loss (d-q)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_))
      rw [abs_mul,abs_mul,abs_of_nonneg (wt_nonneg z)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (ha _) (wt_nonneg _)) (blur_error hf hpq _)
        (abs_nonneg _) (mul_nonneg (wt_nonneg _) (wt_nonneg _))
    _ ≤ _ := by
      rw [pairs_add G X wt wt (fun d => loss (d-p)) (fun d => loss (d-q))]
      linarith only [edge_sum G X p,edge_sum G X q]

end

section
/- A bound uniform over the signs converts the quadratic estimate into
the first absolute moment over the actual zero ordinates. -/

open MeasureTheory Finset

def wide (R d : ℝ) : ℝ := if -R ≤ d ∧ d < 0 then 1 else 0

def tally (G : Finset ℝ) (X : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ∑ z ∈ G, wt z * f (X*(y-z))

lemma wide_box (R : ℝ) : Box (-R) 0 (wide R) := by
  refine ⟨fun d => ?_,fun d hl hr => ?_,fun d hd => ?_⟩
  · unfold wide
    split <;> simp
  · exact ite_eq_left ⟨hl.le,hr⟩
  · exact ite_eq_right fun h => hd.elim (not_lt.mpr h.1) (not_lt.mpr h.2.le)

lemma pairs_tally (G : Finset ℝ) (X : ℝ) (a f : ℝ → ℝ) :
    pairs G X a wt f = ∑ y ∈ G, a y * tally G X f y := by
  simp only [pairs,tally,mul_sum,mul_assoc]

variable {p q R w : ℝ}

lemma signed_sharp (G : Finset ℝ) (X : ℝ) {a : ℝ → ℝ} (ha : ∀ y, |a y| ≤ wt y)
    (h : Matched p q R w) {f : ℝ → ℝ} (hf : Box p q f) :
    mass * (pairs G X a wt f - w * pairs G X a wt (wide R)) ≤
      (128*moment+1) * area G X + cost G X (delta p q R w) := by
  have h₁ := (abs_le.mp (sharp_error G X ha hf h.ordered)).2
  have h₂ := (abs_le.mp (sharp_error G X ha (wide_box R) (neg_nonpos.mpr h.radius.le))).1
  have h₃ := mul_le_mul_of_nonneg_left h₂ h.nonneg
  have h₄ := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) moment_nonneg) (area_nonneg G X)) h.small
  have hs : pairs G X a wt (blur p q) - w * pairs G X a wt (blur (-R) 0) ≤
      area G X + cost G X (delta p q R w) := by
    rw [← pairs_mul,← pairs_sub]
    simp_rw [blur_sub]
    exact dual_le G X ha (delta_cont p q R w)
  linarith only [h₁,h₃,h₄,hs]

lemma dual_sharp (G : Finset ℝ) (X : ℝ) (h : Matched p q R w)
    {f : ℝ → ℝ} (hf : Box p q f) :
    mass * (∑ y ∈ G, wt y * |tally G X f y - w * tally G X (wide R) y|) ≤
      (128*moment+1) * area G X + cost G X (delta p q R w) := by
  let r := fun y => tally G X f y - w * tally G X (wide R) y
  let a := fun y => if r y < 0 then -wt y else wt y
  have ha (y : ℝ) : |a y| ≤ wt y := by
    unfold a
    split <;> simp [abs_of_nonneg (wt_nonneg y)]
  have he (y : ℝ) : wt y * |r y| = a y * r y := by
    unfold a
    split
    · rename_i hn
      rw [abs_of_neg hn]; ring
    · rename_i hn
      rw [abs_of_nonneg (not_lt.mp hn)]
  refine le_trans (le_of_eq ?_) (signed_sharp G X ha h hf)
  rw [pairs_tally,pairs_tally,mul_sum _ _ w,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  exact (he y).trans (by unfold r; ring)

end

end Counts
end Annulus

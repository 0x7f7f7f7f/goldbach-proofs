import Conjectures.Goldbach.LiLiuRampFloor.Windows.Smoothing

section

/-! Width and imbalance of two adjacent logarithmic half intervals.
All estimates are valid for the widest window of the four-step sieve. -/

open Conjectures.Goldbach.GmUnsmoothPsiApAux
namespace CentralRamp.Edge
noncomputable section

theorem width_estimate {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.032) :
    2*t ≤ Real.exp t - Real.exp (-t) ∧
    Real.exp t - Real.exp (-t) ≤ 2.001*t := by
  have hp : 0 ≤ (Real.exp t - Real.exp (-t)) / (2*t) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)
  have hs := sinh_div_sq_le ht (by linarith)
  have hd := sinh_div_sq_ge_one ht
  have hl : 1 ≤ (Real.exp t - Real.exp (-t)) / (2*t) := by nlinarith only [hd,hp]
  have hh : (Real.exp t - Real.exp (-t)) / (2*t) ≤ 1.0005 := by nlinarith
  exact ⟨(one_le_div (by positivity)).mp hl, by
    linarith only [(div_le_iff₀ (by positivity)).mp hh]⟩

theorem exp_imbalance {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.032) :
    0 ≤ Real.exp t + Real.exp (-t) - 2 ∧
    Real.exp t + Real.exp (-t) - 2 ≤ 1.001*t^2 := by
  have he : Real.exp t + Real.exp (-t) - 2 =
      (Real.exp (t/2)-Real.exp (-(t/2)))^2 := by
    rw [sub_sq,sq,sq,← Real.exp_add,← Real.exp_add,mul_assoc,← Real.exp_add]
    rw [show t/2+t/2=t by ring,show -(t/2) + -(t/2) = -t by ring,add_neg_cancel,
      Real.exp_zero]
    ring
  have hh := sinh_div_sq_le (show 0 < t/2 by positivity) (by linarith)
  rw [show 2*(t/2)=t by ring,div_pow,div_le_iff₀ (by positivity)] at hh
  rw [he]
  refine ⟨sq_nonneg _,hh.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  nlinarith

def leftPoint (c t : ℝ) := c*Real.exp (-t)
def rightPoint (c t : ℝ) := c*Real.exp t

theorem bounds_pair {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : t ≤ 0.032) :
    2*c*t ≤ rightPoint c t - leftPoint c t ∧
    rightPoint c t - leftPoint c t ≤ 2.001*c*t ∧
    |rightPoint c t + leftPoint c t - 2*c| ≤ 1.001*c*t^2 := by
  obtain ⟨hw,hw'⟩ := width_estimate ht hu
  obtain ⟨hi,hi'⟩ := exp_imbalance ht hu
  unfold leftPoint rightPoint
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hw hc.le],
    by linarith only [mul_le_mul_of_nonneg_left hw' hc.le],?_⟩
  rw [abs_of_nonneg (by linarith only [mul_le_mul_of_nonneg_left hi hc.le])]
  linarith only [mul_le_mul_of_nonneg_left hi' hc.le]

theorem bounds_support {X : ℕ} {c t : ℝ} (hx : 300 ≤ X) (hl : (X:ℝ)/3 ≤ c)
    (hh : c ≤ 2*X/3) (ht : 0 < t) (hu : t ≤ 0.032) :
    74 < leftPoint c t ∧ leftPoint c t ≤ c ∧ c ≤ rightPoint c t ∧
    rightPoint c t ≤ (25:ℝ)*X/36 ∧ rightPoint c t ≤ (1.034:ℝ)*c := by
  have hx' : (300:ℝ) ≤ X := by exact_mod_cast hx
  have hc : 0 < c := by linarith
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  have h3 := Real.one_le_exp_iff.mpr ht.le
  have h4 : Real.exp t ≤ 1.034 := by
    nlinarith only [exp_sub_one_le_of_nonneg_le_half ht.le (by linarith),ht,hu]
  have h5 := mul_le_mul_of_nonneg_left h4 hc.le
  unfold leftPoint rightPoint
  have hm := mul_le_mul_of_nonneg_left (show (0.968:ℝ) ≤ Real.exp (-t) by linarith) hc.le
  exact ⟨by linarith, mul_le_of_le_one_right hc.le h2,
    le_mul_of_one_le_right hc.le h3,by linarith,by linarith⟩

theorem in_log_band {δ c p u : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hp : 0 < p) :
    dist δ c p ≤ u ↔ leftPoint c (u*δ) ≤ p ∧ p ≤ rightPoint c (u*δ) := by
  rw [dist,div_le_iff₀ hδ,abs_le,← Real.log_div hp.ne' hc.ne',
    ← Real.exp_le_exp,Real.exp_log (div_pos hp hc),
    Real.log_le_iff_le_exp (div_pos hp hc),le_div_iff₀ hc,div_le_iff₀ hc,
    leftPoint,rightPoint,mul_comm c,mul_comm c]

end
end CentralRamp.Edge

end

section

/-! Integrate an interval estimate against an affine weight.
Both slopes are needed to measure the difference between two dyadic
quadratic shoulders; the total variation of that difference is 1/3. -/

open Finset MeasureTheory

namespace CentralRamp.Edge
noncomputable section

def rampLine (asc : Bool) (t : ℝ) : ℝ := if asc then t else 1-t

def rampArea (asc : Bool) (t : ℝ) : ℝ := if asc then t^2/2 else t-t^2/2

def sector (asc : Bool) (a b r : ℝ) := rampArea asc (min 1 (max 0 ((a-r)/b)))

theorem integrate_line (asc : Bool) (v : ℝ) :
    (∫ t in (0:ℝ)..v, rampLine asc t) = rampArea asc v := by
  cases asc
  · simp only [rampLine, Bool.false_eq_true, ↓reduceIte, rampArea]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous (fun t : ℝ => t)).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp
    <;> ring
  · simp only [rampLine, ↓reduceIte, rampArea, integral_id]
    ring

theorem line_cont (asc : Bool) : Continuous (rampLine asc) := by
  cases asc
  · exact (by fun_prop : Continuous (fun t : ℝ => 1-t))
  · exact continuous_id

theorem integrate_ramp (asc : Bool) (a b B C : ℝ) :
    (∫ t in (0:ℝ)..1, rampLine asc t * (B*(a-b*t)+C)) =
      (B*a+C)/2 - B*b*(if asc then (1:ℝ)/3 else 1/6) := by
  have h1 : IntervalIntegrable (fun t : ℝ => B*(a-b*t)+C) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => B*(a-b*t)+C)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => t*(B*(a-b*t)+C)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => t*(B*(a-b*t)+C))).intervalIntegrable _ _
  have hi : (∫ t in (0:ℝ)..1, t*(B*(a-b*t)+C)) = (B*a+C)/2 - B*b/3 := by
    have he (t : ℝ) : t*(B*(a-b*t)+C) = t*(B*b*(1-t)+(B*a+C-B*b)) := by ring
    simp_rw [he]
    rw [affine_integral]
    ring
  cases asc
  · simp only [rampLine,Bool.false_eq_true,↓reduceIte,sub_mul,one_mul]
    rw [intervalIntegral.integral_sub h1 h2, hi]
    have he (t : ℝ) : B*(a-b*t)+C = (B*a+C) - (B*b)*t := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun t : ℝ => B*b*t)).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    simp
    <;> ring
  · simp only [rampLine,↓reduceIte,hi]
    ring

theorem sector_layers {ι : Type*} {S : Finset ι} (r f : ι → ℝ)
    (asc : Bool) {a b B C : ℝ} (hb : 0 < b)
    (h : ∀ u : ℝ, a-b < u → u < a → ∑ i ∈ S.filter (fun i => r i ≤ u), f i ≤ B*u+C) :
    ∑ i ∈ S, sector asc a b (r i) * f i ≤
      (B*a+C)/2 - B*b*(if asc then (1:ℝ)/3 else 1/6) := by
  let m (i : ι) := min 1 (max 0 ((a-r i)/b))
  let g (i : ι) := Set.indicator {t | t ≤ m i} (fun t : ℝ => rampLine asc t * f i)
  have gi (i : ι) (_hi : i ∈ S) : IntervalIntegrable (g i) volume 0 1 := by
    have ht : IntervalIntegrable (fun t : ℝ => rampLine asc t * f i) volume 0 1 :=
      ((line_cont asc).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at ht ⊢
    exact ht.indicator measurableSet_Iic
  have val (i : ι) (_hi : i ∈ S) :
      (∫ t in (0:ℝ)..1, g i t) = sector asc a b (r i) * f i := by
    have hm : m i ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    unfold g
    rw [intervalIntegral.integral_indicator hm, intervalIntegral.integral_mul_const, integrate_line]
    rfl
  rw [← Finset.sum_congr rfl val, ← intervalIntegral.integral_finsetSum gi,
    ← integrate_ramp asc a b B C]
  have hgi : IntervalIntegrable (fun t => ∑ i ∈ S, g i t) volume 0 1 := by
    have hg : (fun t => ∑ i ∈ S, g i t) = ∑ i ∈ S, g i := by
      funext t
      rw [Finset.sum_apply]
    rw [hg]
    exact IntervalIntegrable.sum S gi
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hgi
    (((line_cont asc).mul (by fun_prop :
      Continuous (fun t : ℝ => B*(a-b*t)+C))).intervalIntegrable _ _) ?_
  intro t ht
  have hp := ht.1
  have hu := ht.2
  have hn : 0 ≤ rampLine asc t := by unfold rampLine; split <;> linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (h (a-b*t) (by nlinarith) (by nlinarith)) hn)
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : t ∈ {s | s ≤ m i} ↔ r i ≤ a-b*t := by
    simp only [m,Set.mem_ofPred_eq,le_min_iff,hu.le,true_and,le_max_iff,
      or_iff_right hp.not_ge,le_div_iff₀ hb]
    constructor <;> intro h' <;> linarith
  simp only [g, Set.indicator, hc,mul_ite,mul_zero]

end
end CentralRamp.Edge

end

section

/-! Exact signed integration for the difference between a wide triangular
edge and the corresponding edge at half width. -/

open Finset
namespace CentralRamp.Edge
noncomputable section

def ripple (r : ℝ) := taper (r/2) - taper r

theorem ripple_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ripple r := by
  rw [ripple,sub_nonneg,taper,taper]
  have h : 1-r ≤ 1-r/2 := by linarith
  gcongr

theorem ripple_sector {r : ℝ} (hr : 0 ≤ r) :
    ripple r = sector true 2 1 r / 4 +
      sector false 1 (1/3) r / 12 - sector true (2/3) (2/3) r / 3 := by
  simp only [ripple, sector, taper, rampArea, Bool.false_eq_true, ↓reduceIte]
  rcases le_or_gt r (2/3) with h|h
  · rw [max_eq_right (by linarith : 0 ≤ 1-r/2),max_eq_right (by linarith : 0 ≤ 1-r),
      min_eq_left (le_max_of_le_right (by linarith : 1 ≤ (2-r)/1)),
      min_eq_left (le_max_of_le_right (by linarith : 1 ≤ (1-r)/(1/3))),
      max_eq_right (by linarith : 0 ≤ (2/3-r)/(2/3)),min_eq_right (by linarith)]
    ring
  rw [max_eq_left (by linarith : (2/3-r)/(2/3) ≤ 0),min_eq_right zero_le_one]
  rcases le_or_gt r 1 with h1|h1
  · rw [max_eq_right (by linarith : 0 ≤ 1-r/2),max_eq_right (by linarith : 0 ≤ 1-r),
      min_eq_left (le_max_of_le_right (by linarith : 1 ≤ (2-r)/1)),
      max_eq_right (by linarith : 0 ≤ (1-r)/(1/3)),min_eq_right (by linarith)]
    ring
  rw [max_eq_left (by linarith : 1-r ≤ 0),
    max_eq_left (by linarith : (1-r)/(1/3) ≤ 0),min_eq_right zero_le_one]
  rcases le_or_gt r 2 with h2|h2
  · rw [max_eq_right (by linarith : 0 ≤ 1-r/2),
      max_eq_right (by linarith : 0 ≤ (2-r)/1),min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith : 1-r/2 ≤ 0),
      max_eq_left (by linarith : (2-r)/1 ≤ 0),min_eq_right zero_le_one]
    ring

theorem ripple_layers {ι : Type*} {S : Finset ι} (r f : ι → ℝ)
    {B U C : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i)
    (h : ∀ u : ℝ, 0 < u → u < 2 →
      B*u-C ≤ ∑ i ∈ S.filter (fun i => r i ≤ u), f i ∧
      ∑ i ∈ S.filter (fun i => r i ≤ u), f i ≤ U*u+C) :
    ∑ i ∈ S, ripple (r i) * f i ≤ (11*U-2*B)/54+C/3 := by
  have h0 := sector_layers (S := S) r (fun i => -f i) true
    (a := 2/3) (b := 2/3) (B := -B) (C := C) (by norm_num) (by
      intro u h1 h2
      rw [sum_neg_distrib]
      linarith only [(h u (by linarith) (by linarith)).1])
  have h1 := sector_layers (S := S) r f false
    (a := 1) (b := 1/3) (B := U) (C := C) (by norm_num)
    (fun u h1 h2 => (h u (by linarith) (by linarith)).2)
  have h2 := sector_layers (S := S) r f true
    (a := 2) (b := 1) (B := U) (C := C) (by norm_num)
    (fun u h1 h2 => (h u (by linarith) h2).2)
  have val (i : ι) (hi : i ∈ S) :
      ripple (r i)*f i = sector true 2 1 (r i)*f i/4 +
        sector false 1 (1/3) (r i)*f i/12 + sector true (2/3) (2/3) (r i)*(-f i)/3 := by
    rw [ripple_sector (hr i hi)]
    ring
  rw [sum_congr rfl val, sum_add_distrib,sum_add_distrib,
    ← sum_div,← sum_div,← sum_div]
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1 h2
  linarith only [h0,h1,h2]

end
end CentralRamp.Edge

end

section

/-! A single interval estimate suffices for the narrow edge and for
each of the three changes of width. The prime term will be telescoped
separately, so that only the inner radius pays a full discrepancy. -/

open Finset
namespace CentralRamp.Edge
noncomputable section

def kernel (change : Bool) (r : ℝ) := if change then ripple r else taper r

def penalty (change : Bool) : ℝ := if change then 1/3 else 1/2

theorem kernel_nonneg {r : ℝ} (hr : 0 ≤ r) (change : Bool) : 0 ≤ kernel change r := by
  unfold kernel
  split
  · exact ripple_nonneg hr
  · exact taper_nonneg _

theorem kernel_signed {ι : Type*} {S : Finset ι} (r f : ι → ℝ) (change : Bool)
    {B C : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i) (hb : 0 ≤ B)
    (h : ∀ u : ℝ, 0 < u → u < 2 → |∑ i ∈ S.filter (fun i => r i ≤ u), f i| ≤ B*u+C) :
    |∑ i ∈ S, kernel change (r i) * f i| ≤ 13/54*B + penalty change*C := by
  have ha (w : ι → ℝ) (hw : ∀ u : ℝ, 0 < u → u < 2 →
      |∑ i ∈ S.filter (fun i => r i ≤ u), w i| ≤ B*u+C) :
      (∑ i ∈ S, kernel change (r i) * w i) ≤ 13/54*B + penalty change*C := by
    cases change
    · have hh := layers (S := S) r w hr (B := B) (C := C)
        (fun u hu hv => (abs_le.mp (hw u hu (by linarith))).2)
      simp only [kernel,penalty,Bool.false_eq_true,↓reduceIte]
      linarith only [hh,hb]
    · have hh := ripple_layers (S := S) r w (B := -B) (U := B) (C := C) hr (by
        intro u hu hv
        obtain ⟨hl,hu'⟩ := abs_le.mp (hw u hu hv)
        exact ⟨by linarith only [hl],hu'⟩)
      simp only [kernel,penalty,↓reduceIte]
      linarith only [hh]
  have hn := ha (fun i => -f i) (by
    intro u hu hv
    rw [sum_neg_distrib,abs_neg]
    exact h u hu hv)
  simp only [mul_neg,sum_neg_distrib] at hn
  exact abs_le.mpr ⟨by linarith only [hn],ha f h⟩

theorem kernel_estimate {ι : Type*} {S : Finset ι} (r f : ι → ℝ) (change : Bool)
    {B C M : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i) (hf : ∀ i ∈ S, 0 ≤ f i) (hb : 0 ≤ B)
    (hm : M ≤ B)
    (h : ∀ u : ℝ, 0 < u → u < 2 → ∃ w : ℝ, 2*u ≤ w ∧ w ≤ 2.001*u ∧
      |(∑ i ∈ S.filter (fun i => r i ≤ u), f i) - w*M| ≤ C) :
    ∑ i ∈ S, kernel change (r i) * f i ≤ 1.001 / 3 * B + penalty change*C := by
  let m := max 0 M
  have h0 : 0 ≤ m := le_max_left _ _
  have h1 : m ≤ B := max_le hb hm
  have hi (u : ℝ) (hu : 0 < u) (hv : u < 2) :
      2*m*u-C ≤ ∑ i ∈ S.filter (fun i => r i ≤ u), f i ∧
      ∑ i ∈ S.filter (fun i => r i ≤ u), f i ≤ 2.001*m*u+C := by
    obtain ⟨w,hw,hw',ha⟩ := h u hu hv
    have hpos : 0 ≤ w := by linarith
    constructor
    · rcases le_total M 0 with hl|hl
      · have hn := sum_nonneg (s := S.filter (fun i => r i ≤ u))
          (fun i hi => hf i (mem_filter.mp hi).1)
        rw [show m = 0 from max_eq_left hl]
        linarith only [hn,(abs_nonneg _).trans ha]
      · rw [show m = M from max_eq_right hl]
        linarith only [mul_le_mul_of_nonneg_right hw hl,(abs_le.mp ha).1]
    · have hh := mul_le_mul (show M ≤ m from le_max_right _ _) hw' hpos h0
      linarith only [hh,(abs_le.mp ha).2]
  cases change
  · have hh := layers (S := S) r f hr (B := 2.001*m) (C := C)
      (fun u hu hv => (hi u hu (by linarith)).2)
    simp only [kernel,penalty,Bool.false_eq_true,↓reduceIte]
    linarith only [hh,h0,h1]
  · have hh := ripple_layers (S := S) r f hr hi
    simp only [kernel,penalty,↓reduceIte]
    linarith only [hh,h0,h1]

theorem kernel_shift {δ p c : ℝ} (hδ : 0 < δ) :
    kernel true (dist δ c p) =
      taper (dist (2*δ) c p) - taper (dist δ c p) := by
  rw [kernel,if_pos rfl,ripple]
  have h : dist δ c p / 2 = dist (2*δ) c p := by unfold dist; field_simp
  rw [h]

end
end CentralRamp.Edge

end

section

/-! Scalar costs of the four dyadic changes of width. Each coefficient
in the prime term is nonnegative after summation by parts. -/

open CentralRamp.Edge
namespace CentralRamp.Wheel30
noncomputable section

def fee (change : Bool) (z δ α V W : ℝ) :=
  α/2*(15/4)^2 * (1.001*δ*(4/15) + 2*penalty change*(28/15)*z) +
  (1.001*δ*V + 2*penalty change*(28/15*W^2)*z) / (2*α) +
  15/4*(0.6*δ^2 + 5.6*W*z)

def bill (z v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : ℝ) :=
  fee false z (1/250) 0.37 v₀ w₀ +
  fee true z (1/250) 0.21 v₁ w₁ +
  fee true z (1/125) 0.15 v₂ w₂ +
  fee true z (2/125) 0.09 v₃ w₃

def sizeBound (u l a : ℝ) := 4/9*(u-a) + l

def columnCost (a u l v₁ v₂ v₃ : ℝ) :=
  bill (3/a^3) (1577/4000*l) v₁ v₂ v₃ (sizeBound u l 1)
    (sizeBound u l 100) (sizeBound u l 250) (sizeBound u l 600)

def primeCost (a r l : ℝ) :=
  (3*l-7.8)/2 * (0.00496496 + 0.37*(0.18*(3*l)^2/(a*r) + 3/a^3))

def zerosCost (a r l : ℝ) :=
  3/r * (0.253*(1.59650*(l-1.59)+0.44257) + (544+1.95944*l)/a)

def fits (a u r l v₁ v₂ v₃ : ℝ) : Prop :=
  0.00384 + zerosCost a r l + primeCost a r l + columnCost a u l v₁ v₂ v₃ ≤ 0.32

theorem fee_mono (b : Bool) {z z' δ α V W : ℝ} (ha : 0 < α) (hz : z ≤ z') (hw : 0 ≤ W) :
    fee b z δ α V W ≤ fee b z' δ α V W := by
  have hn : 0 ≤ penalty b := by cases b <;> norm_num [penalty]
  unfold fee
  gcongr

theorem bill_mono {z z' : ℝ} (hz : z ≤ z') (v₀ v₁ v₂ v₃ : ℝ) {w₀ w₁ w₂ w₃ : ℝ}
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) :
    bill z v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ ≤ bill z' v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ := by
  unfold bill
  exact add_le_add (add_le_add (add_le_add (fee_mono _ (by norm_num) hz h₀)
    (fee_mono _ (by norm_num) hz h₁)) (fee_mono _ (by norm_num) hz h₂))
      (fee_mono _ (by norm_num) hz h₃)

end
end CentralRamp.Wheel30

end

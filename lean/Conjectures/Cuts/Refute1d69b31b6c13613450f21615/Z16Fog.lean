import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z15Multiplicity

section PartFog
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def fog (s : ℝ) (z : Trio) := pdf s z.1 * (pdf s z.2.1 * pdf s z.2.2)
lemma fog_ct (s : ℝ) : Continuous (fog s) := by unfold fog pdf;fun_prop
lemma fog_even (s : ℝ) (z : Trio) : fog s (-z) = fog s z := by
  simp only [fog,Prod.fst_neg,Prod.snd_neg,pdf_even]
lemma fog_le {s : ℝ} (h : 0 < s) (z : Trio) : ‖fog s z‖ ≤ s⁻¹^3 := by
  rw [fog,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pdf_nn h _) (mul_nonneg (pdf_nn h _) (pdf_nn h _))),
    show s⁻¹^3 = s⁻¹*(s⁻¹*s⁻¹) by ring]
  exact mul_le_mul (pdf_le h _) (mul_le_mul (pdf_le h _) (pdf_le h _) (pdf_nn h _) (by positivity))
    (mul_nonneg (pdf_nn h _) (pdf_nn h _)) (by positivity)

def probe (s : ℝ) (g : Trio) := (2*s)⁻¹ • g

lemma fog_char (s : ℝ) (z : Trio) :
    (fog s z:ℂ) = ((kG/s)^3:ℂ) * ∫ g, cis (pairing (probe s g) z) ∂noise := by
  have he (g : Trio) : pairing (probe s g) z = pairing (probe s z) g := by
    simp only [pairing,probe,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  simp_rw [he]
  rw [noise_char]
  change _ = ((kG:ℂ)/s)^3 * _
  simp only [fog,pdf,probe,eu,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    neg_add,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,
    mul_comm ((2*s)⁻¹)]
  ring

lemma signal_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : Ω → ℝ} (hh : Measurable h) : Integrable (fun x => cis (h x)) μ :=
  Integrable.of_bound (cis_cont.measurable.comp hh).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => (cis_norm _).le)
end Twist
end
end PartFog

section PartModel
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def sA := Real.sqrt (1/2)
def sB := Real.sqrt (1/6)
def sC := Real.sqrt (2/45)
lemma sA_pos : 0 < sA := by unfold sA;positivity
lemma sB_pos : 0 < sB := by unfold sB;positivity
lemma sC_pos : 0 < sC := by unfold sC;positivity
lemma sA_sq : sA^2 = 1/2 := Real.sq_sqrt (by norm_num)
lemma sB_sq : sB^2 = 1/6 := Real.sq_sqrt (by norm_num)
lemma sC_sq : sC^2 = 2/45 := Real.sq_sqrt (by norm_num)
lemma sA_inv : sA⁻¹ ≤ 10 := (inv_le_comm₀ sA_pos (by norm_num)).2
  (Real.le_sqrt_of_sq_le (by norm_num))
lemma sB_inv : sB⁻¹ ≤ 10 := (inv_le_comm₀ sB_pos (by norm_num)).2
  (Real.le_sqrt_of_sq_le (by norm_num))
lemma sC_inv : sC⁻¹ ≤ 10 := (inv_le_comm₀ sC_pos (by norm_num)).2
  (Real.le_sqrt_of_sq_le (by norm_num))

def corr (a A : ℝ) := -(A-a)/3
def model (a : ℝ) := triMap sA sB sC a 0 (corr a)
def dens (a : ℝ) := triD sA sB sC a 0 (corr a)
lemma model_ct : Continuous (Function.uncurry model) := by
  unfold Function.uncurry model triMap corr;fun_prop
lemma dens_ct : Continuous (Function.uncurry dens) := by
  unfold Function.uncurry dens triD corr pdf;fun_prop
lemma dens_meas (a : ℝ) : Measurable (dens a) :=
  by unfold dens triD pdf corr;fun_prop
lemma dens_nn (a : ℝ) (z : Trio) : 0 ≤ dens a z := by
  unfold dens triD
  exact mul_nonneg (pdf_nn sA_pos _) (mul_nonneg (pdf_nn sB_pos _) (pdf_nn sC_pos _))
lemma dens_le (a : ℝ) (z : Trio) : ‖dens a z‖ ≤ 1000 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (dens_nn a z)]
  unfold dens triD
  apply (mul_le_mul ((pdf_le sA_pos _).trans sA_inv)
    (mul_le_mul ((pdf_le sB_pos _).trans sB_inv) ((pdf_le sC_pos _).trans sC_inv)
      (pdf_nn sC_pos _) (by norm_num)) (mul_nonneg (pdf_nn sB_pos _) (pdf_nn sC_pos _))
      (by norm_num)).trans
  norm_num
end Twist
end
end PartModel

section PartDensLip
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

lemma pdf10 {s : ℝ} (hs : 0 < s) (hi : s⁻¹ ≤ 10) (x : ℝ) : |pdf s x| ≤ 10 := by
  rw [abs_of_nonneg (pdf_nn hs _)]
  exact (pdf_le hs _).trans hi
lemma pdf10_lip {s : ℝ} (hs : 0 < s) (hi : s⁻¹ ≤ 10) (x y : ℝ) :
    |pdf s x - pdf s y| ≤ 100*|x-y| :=
  (pdf_lip hs x y).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hi 2).trans (by norm_num)) (abs_nonneg _))

lemma dens_lip (a : ℝ) (z v : Trio) : |dens a z - dens a v| ≤ 40000*‖z-v‖ := by
  have h1 : |z.1-v.1| ≤ ‖z-v‖ := norm_fst_le (z-v)
  have h2 : |z.2.1-v.2.1| ≤ ‖z-v‖ := (norm_fst_le (z-v).2).trans (norm_snd_le (z-v))
  have h3 : |z.2.2-v.2.2| ≤ ‖z-v‖ := (norm_snd_le (z-v).2).trans (norm_snd_le (z-v))
  let A (r : Trio) := pdf sA (r.1-a)
  let B (r : Trio) := pdf sB (r.2.1-0)
  let C (r : Trio) := pdf sC (r.2.2-corr a r.1)
  have ha : |A z-A v| ≤ 100*‖z-v‖ := by
    refine (pdf10_lip sA_pos sA_inv _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hb : |B z-B v| ≤ 100*‖z-v‖ := by
    refine (pdf10_lip sB_pos sB_inv _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hc : |C z-C v| ≤ 200*‖z-v‖ := by
    refine (pdf10_lip sC_pos sC_inv _ _).trans ?_
    rw [show z.2.2-corr a z.1-(v.2.2-corr a v.1) = z.2.2-v.2.2+(z.1-v.1)/3 by unfold corr;ring]
    have ht := abs_add_le (z.2.2-v.2.2) ((z.1-v.1)/3)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)] at ht
    linarith [norm_nonneg (z-v)]
  change |A z*(B z*C z)-A v*(B v*C v)| ≤ _
  rw [show A z*(B z*C z)-A v*(B v*C v) = (A z-A v)*B z*C z +
    A v*(B z-B v)*C z + A v*B v*(C z-C v) by ring]
  refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  simp only [abs_mul]
  have a1 : |A v| ≤ 10 := pdf10 sA_pos sA_inv _
  have b1 (r) : |B r| ≤ 10 := pdf10 sB_pos sB_inv _
  have c1 : |C z| ≤ 10 := pdf10 sC_pos sC_inv _
  calc
    _ ≤ 100*‖z-v‖*10*10 + 10*(100*‖z-v‖)*10 + 10*10*(200*‖z-v‖) := by
      exact add_le_add (add_le_add
        (mul_le_mul (mul_le_mul ha (b1 z) (abs_nonneg _) (by positivity)) c1 (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul a1 hb (abs_nonneg _) (by positivity)) c1 (abs_nonneg _) (by positivity)))
        (mul_le_mul (mul_le_mul a1 (b1 v) (abs_nonneg _) (by norm_num)) hc (abs_nonneg _) (by norm_num))
    _ = _ := by ring
end Twist
end
end PartDensLip

section PartWeather
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def growth4 (g : Trio) := (1+‖g‖)^4
lemma growth4_int : Integrable growth4 noise := norm_mom _ zero_le_one 4 (noise_mom 4)
lemma growth4_nn (g : Trio) : 0 ≤ growth4 g := by unfold growth4;positivity
lemma growth4_le (g : Trio) : ‖g‖ ≤ growth4 g :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by simp) (by decide : 4 ≠ 0))

structure Weather (b : Base) : Prop where
  rich : Rich b
  fee : (∫ g, growth4 g ∂noise) ≤ b.w 1
  tail : (∫ g, ‖g‖^64 ∂noise) ≤ b.w 1
  khcost : ∀ p : ℕ, p ≤ 4096 → kh p ≤ b.w 1

variable {b : Base}
structure Blur (b : Base) (s : ℝ) : Prop where
  pos : 0 < s
  eq : s = b.w (-220000)
lemma Blur.small {s : ℝ} (h : Blur b s) : s ≤ 1 := h.eq.trans_le (b.small (by decide))
lemma probe_cost {s : ℝ} (h : Blur b s) (g : Trio) :
    growth4 (probe s g) ≤ b.w 880000*growth4 g := by
  have hl : ‖probe s g‖ ≤ b.w 220000*‖g‖ := by
    rw [probe,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (mul_pos (by norm_num : (0:ℝ) < 2) h.pos))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← one_div]
    refine (one_div_le_one_div_of_le h.pos
      (show s ≤ 2*s by linarith [h.pos])).trans ?_
    rw [one_div,h.eq,b.inv];exact b.le (by decide)
  have he := add_le_add (b.ge (by decide : (0:ℤ) ≤ 220000)) hl
  rw [← mul_one (b.w 220000),mul_assoc,one_mul,← mul_add] at he
  refine (pow_le_pow_left₀ (by positivity) he 4).trans ?_
  rw [mul_pow,b.pow]
  exact mul_le_mul_of_nonneg_right (b.le (by decide)) (by positivity)
end Twist
end
end PartWeather

section PartExchange
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

lemma fog_change {s B : ℝ} (hs : 0 < s) (v : Trio) {f : Trio → ℝ} (hf : Measurable f)
    (hb : ∀ g, ‖f g‖ ≤ B) :
    (∫ g, f (v+s • g) ∂noise) = byRows fun z => fog s (z-v)*f z := by
  exact change3 hs hs hs v.1 v.2.1 (d := fun _ => v.2.2) continuous_const hf hb

lemma exchange {s : ℝ} (hs : 0 < s) (a : ℝ) (z : Trio) :
    (∫ g, fog s (model a g - z) ∂noise) = ∫ g, dens a (z+s • g) ∂noise := by
  rw [fog_change hs z (dens_meas a) (dens_le a)]
  have he := change3 sA_pos sB_pos sC_pos a 0 (d := corr a) (by unfold corr;fun_prop)
    (f := fun v => fog s (v-z)) ((fog_ct s).comp (continuous_id'.sub continuous_const)).measurable
    (fun v => fog_le hs _)
  refine he.trans ?_
  simp only [dens,mul_comm (fog s _)]

lemma exchange_price {s : ℝ} {b : Base} (h : Weather b) (hs : Blur b s)
    (a : ℝ) (z : Trio) :
    |(∫ g, fog s (model a g - z) ∂noise)-dens a z| ≤ b.w (-219998) := by
  have hi : Integrable (fun g : Trio => dens a (z+s • g)) noise :=
    Integrable.of_bound (by unfold dens triD pdf corr;fun_prop) 1000
        (Filter.Eventually.of_forall fun g => dens_le a (z+s • g))
  have he := integral_sub hi (integrable_const (dens a z))
  simp only [integral_const,probReal_univ,one_smul] at he
  rw [exchange hs.pos,← he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (growth4_int.const_mul (40000*s))
    (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    refine (dens_lip a _ _).trans ?_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs.pos,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (growth4_le _) (mul_nonneg (by norm_num) hs.pos.le)
  rw [integral_const_mul,hs.eq]
  exact b.mul_le (i := -219999) (b.mul_le (h.rich.num (by norm_num : (40000:ℝ) ≤ 10^80))
    le_rfl (b.nn _) (by decide)) h.fee (integral_nonneg growth4_nn) (by decide)
end Twist
end
end PartExchange

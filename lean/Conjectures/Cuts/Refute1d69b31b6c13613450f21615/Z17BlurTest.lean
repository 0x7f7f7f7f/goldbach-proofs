import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z16Fog
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z15Multiplicity

section PartBlurTest
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {s : ℝ} {f : Trio → ℝ}

lemma Test.fog (hf : Test f) (hs : 0 < s) (u : Trio) :
    (∫ g, f (u+s • g) ∂noise) = ∫ z, Twist.fog s (u-z)*f z := by
  obtain ⟨B,hb⟩ := hf.bdd
  rw [fog_change hs u hf.meas hb,rows_eq]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← fog_even s (z-u),neg_sub]
  exact hf.weight (by unfold Twist.fog pdf;fun_prop) (fun z => fog_le hs _)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → Trio}
lemma Test.smear_int (hf : Test f) (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Measurable F)
    (s : ℝ) : Integrable (fun p : Ω × Trio => f (F p.1+s • p.2)) (μ.prod noise) := by
  obtain ⟨B,hb⟩ := hf.bdd
  apply Integrable.of_bound _ B (Filter.Eventually.of_forall fun _ => hb _)
  exact (hf.meas.comp ((h.comp measurable_fst).add ((measurable_const (a := s)).smul measurable_snd))).aestronglyMeasurable

lemma Test.smear (hf : Test f) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Measurable F) (hs : 0 < s) :
    (∫ p, f (F p.1+s • p.2) ∂μ.prod noise) = ∫ x, ∫ z, Twist.fog s (F x-z)*f z ∂volume ∂μ := by
  rw [integral_prod _ (hf.smear_int μ h s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => hf.fog hs (F x))
end Twist
end
end PartBlurTest

section PartSignals
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → Trio} {s : ℝ}
def wave (μ : Measure Ω) (F : Ω → Trio) (u : Trio) :=
  ∫ x, cis (pairing u (F x)) ∂μ
def sliced (μ : Measure Ω) (F : Ω → Trio) (s : ℝ) (z g : Trio) :=
  wave μ F (probe s g) * cis (-(pairing (probe s g) z))

lemma probe_fubini (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable F) (s : ℝ) (z : Trio) :
    Integrable (Function.uncurry fun x g => cis (pairing (probe s g) (F x-z))) (μ.prod noise) := by
  apply signal_int (h := fun p : Ω × Trio => pairing (probe s p.2) (F p.1-z))
  unfold pairing probe
  fun_prop

lemma sliced_def (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → Trio) (s : ℝ) (z g : Trio) :
    sliced μ F s z g = ∫ x, cis (pairing (probe s g) (F x-z)) ∂μ := by
  rw [sliced,wave,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← cis_add]
  congr 1
  simp only [pairing,Prod.fst_sub,Prod.snd_sub];ring

lemma sliced_int (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable F) (s : ℝ) (z : Trio) :
    Integrable (sliced μ F s z) noise := by
  simp_rw [funext (sliced_def μ F s z)]
  exact (probe_fubini μ h s z).integral_prod_right

lemma fog_wave (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable F) (s : ℝ) (z : Trio) :
    Complex.ofReal (∫ x, fog s (F x-z) ∂μ) = ((kG/s)^3:ℂ)*(∫ g, sliced μ F s z g ∂noise) := by
  rw [← integral_complex_ofReal]
  simp_rw [fog_char,funext (sliced_def μ F s z)]
  rw [integral_const_mul,integral_integral_swap (probe_fubini μ h s z)]
end Twist
end
end PartSignals

section PartFogPrice
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ω'} [IsFiniteMeasure ν]
  {F : Ω → Trio} {G : Ω' → Trio} {b : Base} {s : ℝ}

structure CostLaw (b : Base) (μ : Measure Ω) (F : Ω → Trio) (ν : Measure Ω') (G : Ω' → Trio) : Prop where
  left : Measurable F
  right : Measurable G
  price : ∀ u, ‖wave μ F u-wave ν G u‖ ≤ b.w (-2399000)*growth4 u

namespace CostLaw
lemma through (c : CostLaw b μ F ν G) (h : Weather b) (hs : Blur b s) (z : Trio) :
    ‖(∫ g, sliced μ F s z g ∂noise)-(∫ g, sliced ν G s z g ∂noise)‖ ≤
      b.w (-1518999) := by
  rw [← integral_sub (sliced_int μ c.left _ _) (sliced_int ν c.right _ _)]
  refine (norm_integral_le_of_norm_le
    (growth4_int.const_mul (b.w (-2399000)*b.w 880000))
    (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · rw [sliced,sliced,← sub_mul,norm_mul,cis_norm,mul_one,mul_assoc]
    exact (c.price _).trans (mul_le_mul_of_nonneg_left (probe_cost hs _) (b.nn _))
  rw [integral_const_mul,b.prod]
  exact b.mul_le le_rfl h.fee (integral_nonneg growth4_nn) (by decide)

lemma density (c : CostLaw b μ F ν G) (h : Weather b) (hs : Blur b s) (z : Trio) :
    |(∫ x, fog s (F x-z) ∂μ)-(∫ y, fog s (G y-z) ∂ν)| ≤ b.w (-858999) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,fog_wave μ c.left,fog_wave ν c.right,
    ← mul_sub,norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos kG_pos,abs_of_pos hs.pos]
  have hm : kG/s ≤ b.w 220000 := by
    refine (div_le_div_of_nonneg_right kG_le hs.pos.le).trans ?_
    rw [one_div,hs.eq,b.inv];exact b.le (by decide)
  exact b.mul_le ((pow_le_pow_left₀ (div_nonneg kG_pos.le hs.pos.le) hm 3).trans_eq (b.pow _ _))
    (c.through h hs z) (norm_nonneg _) (by decide)
end CostLaw
end Twist
end
end PartFogPrice

section PartDust
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → Trio} {a : Ω → ℝ} {b : Base} {s : ℝ}
def replica (a : Ω → ℝ) (p : Ω × Trio) := model (a p.1) p.2
def dust (s : ℝ) (F : Ω → Trio) (p : Ω × Trio) := F p.1 + s • p.2

lemma rep_meas (h : Measurable a) : Measurable (replica a) := by
  unfold replica model triMap corr;fun_prop
lemma dust_meas (h : Measurable F) (s : ℝ) : Measurable (dust s F) := by
  unfold dust;fun_prop

structure CloseLaw (b : Base) (μ : Measure Ω) (F : Ω → Trio) (a : Ω → ℝ)
    : Prop extends CostLaw b μ F (μ.prod noise) (replica a) where
  am : Measurable a

lemma CloseLaw.delta (c : CloseLaw b μ F a) (h : Weather b) (hs : Blur b s) (z : Trio) :
    |(∫ x, fog s (F x-z) ∂μ)-(∫ x, dens (a x) z ∂μ)| ≤ b.w (-219997) := by
  have ha := c.am
  have hi : Integrable (fun p => fog s (replica a p-z)) (μ.prod noise) :=
    Integrable.of_bound ((fog_ct s).measurable.comp (c.right.sub measurable_const)).aestronglyMeasurable
      _ (Filter.Eventually.of_forall fun p => fog_le hs.pos (replica a p-z))
  have hd : Integrable (fun x => dens (a x) z) μ :=
    Integrable.of_bound (by unfold dens triD corr pdf;fun_prop)
      _ (Filter.Eventually.of_forall fun x => dens_le (a x) z)
  refine (abs_sub_le _ _ _).trans (b.add_le (c.density h hs z) (j := -219998) ?_
    (by decide) (by decide))
  rw [integral_prod _ hi,← integral_sub hi.integral_prod_left hd,← Real.norm_eq_abs]
  apply prob_bound
  intro x
  rw [Real.norm_eq_abs]
  exact exchange_price h hs (a x) z
end Twist
end
end PartDust

section PartPriceTest
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → Trio} {a : Ω → ℝ} {b : Base} {s : ℝ} {f : Trio → ℝ}

def billAt (f : Trio → ℝ) (a : ℝ) := ∫ z, dens a z*f z
lemma Test.bill_int (hf : Test f) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Measurable a) : Integrable (fun x => billAt f (a x)) μ :=
  hf.out μ (D := fun x z => dens (a x) z)
    (by unfold Function.uncurry dens triD pdf corr;fun_prop) (fun _ _ => dens_le ..)
lemma Test.bill_le (hf : Test f) (a : ℝ) :
    ‖billAt f a‖ ≤ 1000*∫ z, |f z| := by
  apply (norm_integral_le_of_norm_le (hf.int.abs.const_mul 1000)
      (Filter.Eventually.of_forall ?_)).trans_eq (integral_const_mul _ _)
  intro z
  rw [norm_mul,Real.norm_eq_abs (f z)]
  exact mul_le_mul_of_nonneg_right (dens_le a z) (abs_nonneg _)

lemma CloseLaw.price_test (c : CloseLaw b μ F a) (h : Weather b) (hs : Blur b s)
    (hf : Test f) :
    |(∫ p, f (dust s F p) ∂μ.prod noise) - (∫ x, billAt f (a x) ∂μ)| ≤
      b.w (-219997)*∫ z, |f z| := by
  have ha := c.am
  have hm := c.left
  unfold dust
  rw [hf.smear μ hm hs.pos]
  exact hf.error (D := fun x z => fog s (F x-z)) (H := fun x z => dens (a x) z)
    (by unfold Function.uncurry fog pdf;fun_prop) (fun _ _ => fog_le hs.pos _)
    (by unfold Function.uncurry dens triD pdf corr;fun_prop) (fun _ _ => dens_le ..)
    (c.delta h hs)

lemma CloseLaw.upper (c : CloseLaw b μ F a) (h : Weather b) (hs : Blur b s)
    (hf : Test f) : |∫ p, f (dust s F p) ∂μ.prod noise| ≤ 1001*∫ z, |f z| := by
  have he := c.price_test h hs hf
  have hb := prob_bound (μ := μ) (fun x => hf.bill_le (a x))
  rw [Real.norm_eq_abs] at hb
  have hd := mul_le_mul_of_nonneg_right (b.small (by decide : (-219997:ℤ) ≤ 0))
    (integral_nonneg (μ := volume) (fun z => abs_nonneg (f z)))
  exact (abs_sub_le _ (∫ x, billAt f (a x) ∂μ) 0 |>.trans
    (by rw [sub_zero];linarith) |>.trans' (by rw [sub_zero]))
end Twist
end
end PartPriceTest

section PartQuadPort
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def compass (u : Trio) (t : ℝ) : ℂ :=
  2*((u.1-u.2.2*t^2:ℝ)+(u.2.1*t:ℝ)*Complex.I)
def arrow (u : Trio) (t : ℝ) : Vec := (compass u t,0,0)
def cap (u : Trio) := 8*(1+‖u‖)

lemma trio_parts (u : Trio) : |u.1| ≤ ‖u‖ ∧ |u.2.1| ≤ ‖u‖ ∧ |u.2.2| ≤ ‖u‖ :=
  ⟨norm_fst_le u,(norm_fst_le u.2).trans (norm_snd_le u),(norm_snd_le u.2).trans (norm_snd_le u)⟩

lemma cap_nn (u : Trio) : 0 ≤ cap u := by unfold cap;positivity
lemma compass_cost (A B : ℝ) :
    ‖2*((A:ℂ)+B*Complex.I)‖ ≤ 2*(|A|+|B|) := by
  rw [norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq
    (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real];rfl)) zero_le_two

lemma compass_le (u : Trio) {t : ℝ} (h : t ∈ Osc.interval) :
    ‖compass u t‖ ≤ cap u := by
  obtain ⟨ha,hb,hc⟩ := trio_parts u
  obtain ⟨hl,hu⟩ := h
  refine (compass_cost _ _).trans ?_
  have hh := abs_sub u.1 (u.2.2*t^2)
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at hh
  have he := mul_le_of_le_one_right (abs_nonneg u.2.2) (pow_le_one₀ hl hu (n := 2))
  rw [abs_mul,abs_of_nonneg hl]
  unfold cap
  linarith [mul_le_of_le_one_right (abs_nonneg u.2.1) hu,norm_nonneg u]

lemma compass_lip (u : Trio) {t v : ℝ} (h : t ∈ Osc.interval) (g : v ∈ Osc.interval) :
    ‖compass u t-compass u v‖ ≤ cap u * |t-v| := by
  obtain ⟨ha,hb,hc⟩ := trio_parts u
  rw [show compass u t-compass u v =
      2*((((-u.2.2)*(t+v)*(t-v):ℝ):ℂ)+((u.2.1*(t-v):ℝ):ℂ)*Complex.I) by
    unfold compass;push_cast;ring]
  refine (compass_cost _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (add_nonneg h.1 g.1),abs_mul,← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  unfold cap
  linarith [mul_le_mul_of_nonneg_left (show t+v ≤ 2 by linarith [h.2,g.2]) (abs_nonneg u.2.2),
    norm_nonneg u]

lemma arrow_tame (u : Trio) : Tame 1 (cap u) (arrow u) := by
  refine ⟨cap_nn _,by unfold arrow compass; fun_prop,fun t ht => ?_,fun t ht v hv => ?_⟩
  · simp only [arrow,Prod.norm_def,norm_zero,max_self,max_le_iff]
    exact ⟨compass_le u ht,cap_nn _⟩
  simp only [arrow,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_self,max_le_iff,one_mul]
  exact ⟨compass_lip u ht hv,mul_nonneg (cap_nn _) (abs_nonneg _)⟩
end Twist
end
end PartQuadPort

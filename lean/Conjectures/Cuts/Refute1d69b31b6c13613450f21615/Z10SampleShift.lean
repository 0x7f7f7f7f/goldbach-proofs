import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z09Outside
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z06Profile

section PartSampleShift
noncomputable section
namespace Twist
open Osc Many MeasureTheory Set
open PrimeRows (X coord)
variable {b : Base} {u w l d h T j k : ℝ} {a : ℤ} {F H : ℝ → ℂ}

lemma unit_bound (hs : ∀ x ∉ Icc (1:ℝ) 2, F x = 0)
    (hc : ∀ x ∈ Icc (1:ℝ) 2, ‖F x‖ ≤ u) : ‖∫ x, F x‖ ≤ u := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) hc).trans_eq
  norm_num [Measure.real,Real.volume_Icc]

lemma feel_off (x : ℝ) (hx : x ∉ Icc (1:ℝ) 2) (hh : 0 ≤ h) (hu : h ≤ 1/4) :
    feel (x+h) = 0 := by
  by_contra he
  obtain ⟨hp,hq⟩ := feel_on he
  exact hx ⟨by linarith,by linarith⟩

lemma sample_le (hc : ∀ x ∈ Icc (1:ℝ) 2, ‖F x‖ ≤ u) : ‖sample F‖ ≤ u := by
  refine unit_bound (fun x hx => ?_) fun x hx => ?_
  · simp [show feel x = 0 by simpa using feel_off x hx (h := 0) le_rfl (by norm_num)]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (feel_le _)).trans (hc x hx)

lemma sample_int_on (hf : ContinuousOn F (Icc 1 2)) : Integrable (fun v => feel v * F v) := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    ((feel_ct.continuousOn.mul hf).integrableOn_compact isCompact_Icc)
  exact fun v hv => by_contra fun hn => hv (by
    simp [show feel v = 0 by simpa using feel_off v hn (h := 0) le_rfl (by norm_num)])

lemma sample_shift (hf : ContinuousOn F (Icc 1 2)) (hh : 0 ≤ h) (hu : h ≤ 1/4)
    (hc : ∀ x ∈ Icc (1:ℝ) 2, ‖feel x * F x + feel (x+h) * F (x+h)‖ ≤ u) :
    ‖sample F‖ ≤ u := by
  have hn : 0 ≤ u := (norm_nonneg _).trans (hc 1 ⟨le_rfl,by norm_num⟩)
  have he : ‖∫ x, feel x * F x + feel (x+h)*F (x+h)‖ ≤ u := by
    refine unit_bound (fun x hx => ?_) hc
    rw [feel_off x hx hh hu,show feel x = 0 by
      simpa using feel_off x hx (h := 0) le_rfl (by norm_num)]
    ring
  rw [integral_add (sample_int_on hf) ((sample_int_on hf).comp_add_right h),
    integral_add_right_eq_self (fun x => feel x*F x) h,← two_mul,norm_mul,Complex.norm_ofNat] at he
  unfold sample;linarith
end Twist
end
end PartSampleShift

section PartPulse
noncomputable section
namespace Twist.Pulse
open Osc Many MeasureTheory Set
open PrimeRows (X coord)
variable {b : Base} {u w l d h T j k : ℝ} {a : ℤ} {F H : ℝ → ℂ}

variable {L : ℝ}
lemma high (p : Pulse b L) (hv : u ∈ Icc (1:ℝ) 2) : 2 ≤ L*u :=
  p.big.trans (le_mul_of_one_le_right p.pos.le hv.1)
lemma low (p : Pulse b L) (hv : u ∈ Icc (1:ℝ) 2) : L*u ≤ b.w 3000000 :=
  b.mul_le p.rate.le (hv.2.trans b.w2) (zero_le_one.trans hv.1) (by decide)

lemma half_cancel (p : Pulse b L) (hf : ContinuousOn F (Icc 1 2)) (hd : 0 < d)
    (hu : d ≤ 1/2) (hc : ∀ v ∈ Icc (1:ℝ) 2, ‖F v‖ ≤ b.w a)
    (he : ∀ v ∈ Icc (1:ℝ) 2, ‖F (v+d/L)+F v‖ ≤ d*b.w a) :
    ‖sample F‖ ≤ d*b.w (a+1) := by
  have hh := div_nonneg hd.le p.pos.le
  have hl : d/L ≤ 1/4 := (div_le_iff₀ p.pos).mpr (by linarith [p.big])
  apply sample_shift hf hh hl
  intro v hv
  rw [show feel v * F v + feel (v+d/L)*F (v+d/L) =
      (feel v - feel (v+d/L))*F v + feel (v+d/L)*(F (v+d/L)+F v) by ring]
  have ht : ‖feel v-feel (v+d/L)‖ ≤ d := by
    apply (p.lip ..).trans_eq
    rw [sub_add_cancel_left,abs_neg,abs_of_nonneg hh,mul_div_cancel₀ _ p.pos.ne']
  apply (Jet.bound_add (Jet.bound_mul ht (hc v hv)) (Jet.bound_mul (feel_le _) (he v hv))).trans
  rw [one_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (b.add le_rfl le_rfl) hd.le
end Twist.Pulse
end
end PartPulse

section PartWindowSum
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped ComplexConjugate
def localPair (S : Many.Spec K) (T L : ℝ) (j k : ℤ) (x : X K) :=
  sample (fun v => S.cellWave T (L*v) j x * conj (S.cellWave T (L*v) k x))
def localDiag (S : Many.Spec K) (T L : ℝ) (j : ℤ) (x : X K) :=
  sample (fun v => S.cellDiag T (L*v) j x)
def wall (S : Many.Spec K) (j : ℤ) (x : X K) := ‖S.reader j (cover j) x‖

lemma wall_price (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T) :
    Mom (law K) 2 (fun x => wall S j x * wall S k x) (b.w 4) :=
  (((h.bench hj).count.to_norm.mul (h.bench hk).count.to_norm)).weak (b.prod _ _).le

lemma bound_wave (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L)
    (v : ℝ) (hv : v ∈ Set.Icc (1:ℝ) 2) (x : X K) :
    ‖S.cellWave T (L*v) j x‖ ≤ 10^12 * wall S j x :=
  (h.bench hj).cell.table.dominated (by positivity)
    (fun z _ => (weigh_piece j h.large (p.high hv)).dom z) x

lemma bound_diag (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L)
    (v : ℝ) (hv : v ∈ Set.Icc (1:ℝ) 2) (x : X K) :
    ‖S.cellDiag T (L*v) j x‖ ≤ 10^12 * wall S j x :=
  (h.bench hj).cell.table.dominated (by positivity)
    (fun z _ => (weigh_diag j h.large (p.high hv)).dom z) x
end Twist
end
end PartWindowSum

section PartRates
noncomputable section
namespace Twist
open Many Osc MeasureTheory Finset
open PrimeRows (X coord)
open scoped Classical

def rates := Icc (1:ℤ) 599489
lemma rates_mem {a : ℤ} : a ∈ rates ↔ 1 ≤ a ∧ a ≤ 599489 := mem_Icc
lemma rate_count {b : Base} (hr : Rich b) : (rates.card:ℝ) ≤ b.w 1 := by
  rw [rates,Int.card_Icc];apply hr.num;norm_num

namespace Frame
variable {K : ℕ} (V : Frame K) {a : ℤ} {j k : ℤ}

def options (j : ℤ) := rates.filter fun a => V.b.w (-2*a) ≤ V.amp j
lemma ready (j : ℤ) : (V.options j).Nonempty :=
  ⟨599489,mem_filter.mpr ⟨rates_mem.mpr ⟨by decide,le_rfl⟩,V.low_amp _⟩⟩

lemma pick (j : ℤ) : ∃ u ∈ V.options j, ∀ v ∈ V.options j, u ≤ v :=
  ⟨_,min'_mem _ (V.ready j),fun v h => (V.options j).min'_le v h⟩
def rank (j : ℤ) := (V.pick j).choose
lemma mem (j : ℤ) : V.rank j ∈ V.options j := (V.pick j).choose_spec.1
lemma rate (j : ℤ) : V.rank j ∈ rates := (mem_filter.mp (V.mem j)).1
lemma lower (j : ℤ) : V.b.w (-2*V.rank j) ≤ V.amp j := (mem_filter.mp (V.mem j)).2
lemma upper (j : ℤ) : V.amp j ≤ V.b.w (3-2*V.rank j) := by
  have hlo := (rates_mem.mp (V.rate j)).1
  have hhi := (rates_mem.mp (V.rate j)).2
  by_cases he : V.rank j=1
  · rw [he];exact (V.high_amp j).trans (V.rich.num (by norm_num))
  apply le_of_not_gt;intro hn
  have hh : V.rank j-1 ∈ V.options j :=
    mem_filter.mpr ⟨rates_mem.mpr (by omega),(V.b.le (by omega)).trans hn.le⟩
  have ht : V.rank j ≤ V.rank j-1 := (V.pick j).choose_spec.2 _ hh
  omega

lemma floorF (j : ℤ) (y : X K) :
    V.b.w (-(2*V.rank j+1)) ≤ (V.F y).amp j :=
  (V.b.le (by omega)).trans ((V.lower j).trans_eq (V.ampF _ _).symm)
lemma floorG (j : ℤ) (y : X K) :
    V.b.w (-(2*V.rank j+1)) ≤ (V.G y).amp j := by
  refine le_trans ?_ (V.ampG y j).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  exact (V.b.mul_le le_rfl (V.rich.num (by norm_num)) (by norm_num) (by omega)).trans (V.lower j)
end Frame
end Twist
end
end PartRates

section PartBins
noncomputable section
namespace Twist.Frame
open Many Osc Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (V : Frame K) {a j : ℤ} {s : Finset ℤ}

lemma small_count (ha : a ≤ 599489) (hs : s ⊆ indices V.T)
    (hh : ∀ j ∈ s, a ≤ V.rank j) : (s.card : ℝ) ≤ V.b.w (2400004-a) := by
  let r := V.b.w (2-a)
  let d := lifted V.x V.S.d
  have hr : 0 < r := V.b.p _
  have hk := V.S.g.logpos
  have hv : 1 ≤ r*Real.log K := by
    unfold r;rw [V.log,V.b.prod];exact V.b.ge (by omega)
  have hp (j) (hj : j ∈ s) :
      Many.rare K d r (clock (Real.log K) V.S.c 0 j * Real.log 2) := by
    rw [Many.rare,u_as,clock,add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hr.le)
    unfold r
    rw [V.b.prod]
    exact V.b.mul_le (V.rich.num (by norm_num)) (V.upper j) (norm_nonneg _) (by have := hh _ hj;omega)
  have he := box_count (s := s) (P := Many.rare K d r) (c := V.S.c) (t := 0) hk hr
    log2_lo (by linarith [log2_hi]) (fun _ _ _ hx hy hz => rare_triple hx hy hz hr)
    (fun _ hj => V.left.size (hs hj)) hp
  have ht : (s.card:ℝ) ≤ 10^18*(r*Real.log K) := by linarith only [he,hv]
  unfold r at ht
  rw [V.log,V.b.prod] at ht
  exact ht.trans (V.b.mul_le (V.rich.num (by norm_num)) le_rfl (V.b.nn _) (by omega))

def bin (a : ℤ) := (indices V.T).filter fun j => V.rank j=a
lemma bin_card (ha : a ∈ rates) : ((V.bin a).card : ℝ) ≤ V.b.w (2400004-a) :=
  V.small_count (rates_mem.mp ha).2 (filter_subset _ _) fun _ hj => (mem_filter.mp hj).2.ge

lemma aggregate {M : Type} [AddCommMonoid M] (f : ℤ → M) :
    ∑ a ∈ rates, ∑ j ∈ V.bin a, f j = ∑ j ∈ indices V.T, f j :=
  sum_fiberwise_of_maps_to (g := V.rank) (fun j _ => V.rate j) f

def belt := (indices V.T).filter fun j => 555000 < V.rank j
lemma belt_card : (V.belt.card:ℝ) ≤ V.b.w 1845003 :=
  V.small_count (a := 555001) (by decide) (filter_subset _ _) fun _ hj => (mem_filter.mp hj).2
end Twist.Frame
end
end PartBins

section PartCore
noncomputable section
namespace Twist.Frame
open Osc Many Finset Real
open PrimeRows (X coord)
variable {K : ℕ} (V : Frame K)

lemma phase_center : ∃ p : ℝ, |p| ≤ 23/5*Real.log K ∧
    ∀ j : ℝ, cis (offset V.D (coord V.x 2) (V.S.c+j/Real.log K)) =
      cis ((j-p)/Real.log K * Real.log 2) := by
  let u := offset V.D (coord V.x 2) V.S.c
  obtain ⟨w,hw,he⟩ := Angles.wrap u
  have hl : 0 < Real.log 2 := by linarith [log2_lo]
  have hk := V.S.g.logpos
  let p := -(w/Real.log 2)*Real.log K
  refine ⟨p,?_,fun j => ?_⟩
  · rw [show p = -(w/Real.log 2)*Real.log K from rfl,abs_mul,abs_neg,abs_div,
      abs_of_pos hl,abs_of_pos hk]
    apply mul_le_mul_of_nonneg_right _ hk.le
    rw [div_le_iff₀ hl]
    linarith [Real.pi_lt_d2,Real.log_two_gt_d9]
  have h₁ : offset V.D (coord V.x 2) (V.S.c+j/Real.log K) = u + j/Real.log K*Real.log 2 := by
    unfold u offset;ring
  rw [h₁,cis_add,he,← cis_add]
  congr 1;unfold p;field_simp;ring

lemma core_phase (hs : V.S.d = V.D.swing V.b) (p : ℝ)
    (he : ∀ j : ℝ, cis (offset V.D (coord V.x 2) (V.S.c+j/Real.log K)) =
      cis ((j-p)/Real.log K * Real.log 2)) (j : ℤ)
    (hj : j ∈ cluster p (V.b.w 1800511)) : V.amp j ≤ V.b.w (-1198972) := by
  rw [amp,profile,hs,u_jolt,Device.amplitude,V.D.A.jolted_congr (he j)]
  refine V.big.core ?_
  rw [abs_mul,abs_div,abs_of_pos V.S.g.logpos,abs_of_pos (by linarith [log2_lo] : 0 < Real.log 2)]
  refine (mul_le_of_le_one_right (by positivity) log2_hi).trans ?_
  rw [V.log,div_le_iff₀ (V.b.p _),V.b.prod]
  exact (cluster_mem hj).trans (V.b.le (by decide))

lemma core (hs : V.S.d = V.D.swing V.b) :
    ∃ s ⊆ V.belt, V.b.w 1800510 ≤ (s.card:ℝ) ∧
      ∀ j ∈ s, V.amp j ≤ V.b.w (-1198972) ∧ 1/625 ≤ bell (j/V.T) := by
  obtain ⟨p,hp,he⟩ := V.phase_center
  let s := cluster p (V.b.w 1800511)
  have hv : V.b.w 1800511 ≤ Real.log K/5 := by
    rw [V.log,le_div_iff₀ (by norm_num : (0:ℝ)<5)]
    exact V.b.mul_le le_rfl (V.rich.num (by norm_num)) (by norm_num) (by decide)
  have hh j (hj : j ∈ s) := unit_box V.S.g.logpos V.low hp hv (cluster_mem hj)
  refine ⟨s,fun j hj => mem_filter.mpr ⟨(hh _ hj).1,?_⟩,?_,
    fun j hj => ⟨V.core_phase hs p he j hj,(hh _ hj).2⟩⟩
  · by_contra! hn
    have ht := (V.b.le (show -1110000 ≤ -2*V.rank j by omega)).trans
      ((V.lower j).trans (V.core_phase hs p he j hj))
    have hx := V.b.add (i := -1198972) (j := -1198972) (k := -1110000) (by decide) (by decide)
    linarith only [ht,hx,V.b.p (-1198972)]
  refine le_trans ?_ (cluster_size _ _)
  rw [le_sub_iff_add_le]
  exact V.b.add_le le_rfl V.b.w0.ge le_rfl (by decide)
end Twist.Frame
end
end PartCore

section PartInterest
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (V : Frame K) {j : ℤ}

def interest (j : ℤ) :=
  bell (j/V.T)^2 * (avgEnergy V.U V.b V.x j - avgEnergy V.S V.b V.x j)

lemma income (hs : V.S.d = V.D.swing V.b) (j : ℤ) :
    1/(1000000*Real.log K*V.amp j^2) ≤
    avgEnergy V.U V.b V.x j - avgEnergy V.S V.b V.x j := by
  rw [amp,hs]
  exact strict V.matchGrid V.big V.center hs (V.twist.symm.trans hs) V.x j

lemma earn (hs : V.S.d = V.D.swing V.b) (hj : V.amp j ≤ V.b.w (-1198972))
    (hb : 1/625 ≤ bell (j/V.T)) :
    V.b.w (-2060) ≤ V.interest j := by
  have hp := V.S.g.logpos
  have ha := V.pos j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (V.income hs j) (sq_nonneg _))
  have hu : 1 ≤ V.b.w 2 * bell (j/V.T)^2 := by
    have hh := (mul_le_mul_of_nonneg_right (V.rich.num (show (625:ℝ) ≤ 10^80 by norm_num))
      (bell_nonneg (j/V.T)))
    have hv := one_le_pow₀ (n := 2) (show 1 ≤ V.b.w 1*bell (j/V.T) by linarith)
    rw [mul_pow,V.b.pow] at hv;exact hv
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have he := V.b.mul_le (V.rich.num (show (1000000:ℝ) ≤ 10^80 by norm_num)) V.log.le hp.le
    (k := 2400001) le_rfl
  have hw : 1000000*Real.log K*V.amp j^2 ≤ V.b.w 2057 :=
    V.b.mul_le he ((pow_le_pow_left₀ ha.le hj 2).trans_eq (V.b.pow ..)) (sq_nonneg _) (by decide)
  have hz : V.b.w (-2) ≤ bell (j/V.T)^2 := by
    rw [← V.b.inv,inv_le_iff_one_le_mul₀ (V.b.p _)]
    exact hu.trans_eq (mul_comm _ _)
  exact (V.b.mul_le le_rfl hw (by positivity) (by decide : (-2060:ℤ)+2057 ≤ -2)).trans hz

lemma earnings (hs : V.S.d = V.D.swing V.b) :
    V.b.w 1798450 ≤ ∑ j ∈ V.belt, V.interest j := by
  obtain ⟨s,hsub,hc,hh⟩ := V.core hs
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine le_trans ?_ (sum_le_sum (s := s) fun i hi => V.earn hs (hh i hi).1 (hh i hi).2)
    rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (V.b.nn (-2060)))
    rw [V.b.prod];exact V.b.le (by decide)
  intro j _ _
  exact mul_nonneg (sq_nonneg _) (le_trans (by have := V.S.g.logpos;positivity) (V.income hs j))

lemma no_belt (hs : V.S.d = 0) : V.belt = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  have he := (mem_filter.mp hj).2
  have hh := V.upper j
  rw [amp,hs,profile] at hh
  have hu := (base_plain ..).trans (hh.trans (V.b.le (show 3-2*V.rank j ≤ -1 by omega)))
  rw [← V.b.inv,le_inv_comm₀ (by norm_num) (V.b.p _)] at hu
  linarith [V.rich.num (show (1000:ℝ) ≤ 10^80 by norm_num)]
end Twist.Frame
end
end PartInterest

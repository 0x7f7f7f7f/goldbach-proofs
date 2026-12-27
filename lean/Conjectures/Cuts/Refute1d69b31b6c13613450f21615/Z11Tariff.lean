import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z10SampleShift
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z09Outside

section PartTariff
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {K : ℕ} {s : Finset ℤ} {T l : ℝ} {b : Base} {S : Many.Spec K}
  {j k : ℤ}

def tariff (j k : ℤ) := (1+distAt j k)⁻¹
lemma dist_nn (j k : ℤ) : 0 ≤ distAt j k := abs_nonneg _
lemma tariff_pos (j k : ℤ) : 0 < tariff j k := inv_pos.mpr (by linarith [dist_nn j k])

lemma tariff_half (h : Many.Hall S b T l) (hj : j ∈ indices T) (hs : s ⊆ indices T)
    (he : (∀ k ∈ s, j ≤ k) ∨ (∀ k ∈ s, k ≤ j)) :
    ∑ k ∈ s, tariff j k ≤ b.w 4 := by
  let g (k : ℤ) := (k-j).natAbs+1
  have hv (k : ℤ) : (g k:ℝ) = 1+distAt j k := by
    simp [g,distAt,add_comm]
  have hi : Set.InjOn g s := by
    intro x hx y hy hu
    change x ∈ s at hx
    change y ∈ s at hy
    unfold g at hu
    rcases he with he|he <;> have := he x hx <;> have := he y hy <;> omega
  let N := ⌈1+40*Real.log K⌉₊
  have hm : s.image g ⊆ Icc 1 N := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    refine mem_Icc.mpr ⟨by unfold g;omega,?_⟩
    have hh := (hv k).trans_le ((add_le_add_right (h.diff hj (hs hk)) 1).trans (Nat.le_ceil _))
    exact_mod_cast hh
  have hn : (N:ℝ) ≤ b.w 2400002 := by
    have hl := S.g.logpos
    have he := (Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 1+40*Real.log K)).le
    have hh := b.mul_le (h.fund.num (show (40:ℝ) ≤ 10^80 by norm_num)) h.armed.log.le hl.le
      (k := 2400001) le_rfl
    exact he.trans ((by linarith : 1+40*Real.log K+1 ≤ 40*Real.log K+2).trans
      (b.add_le hh b.w2 le_rfl (by decide)))
  have hl : (0:ℝ) < N := lt_of_lt_of_le (by linarith [S.g.logpos]) (Nat.le_ceil _)
  have hc : (N:ℝ) ≤ 1+horizon b := hn.trans
    (le_add_of_nonneg_of_le zero_le_one (b.le (by decide)))
  rw [show ∑ k ∈ s, tariff j k = ∑ m ∈ s.image g, (m:ℝ)⁻¹ by
    rw [sum_image hi];simp only [hv,tariff]]
  exact (sum_le_sum_of_subset_of_nonneg hm (fun m _ _ => by positivity)).trans
    ((harmonic_upper _).trans (b.add_le b.w0.ge ((Real.log_le_log hl hc).trans
      ((le_add_of_nonneg_left zero_le_one).trans h.fund.log)) (by decide) (by decide)))
end Twist
end
end PartTariff

section PartBounce
noncomputable section
namespace Twist.Outside
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

variable {d T : ℝ}

lemma bounce (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Bench S b k) (ht : Many.Bench U b k)
    (hk : Many.Level S b k 2280000) (hk' : Many.Level U b k 2280000)
    (hw : |k-j| ≤ b.w 280000) (hT : 1 ≤ T) (hl : 2 ≤ l) (hl' : l ≤ b.w 3000000)
    (hd : 0 < d) (hu : d ≤ 1/2) (he : d⁻¹ ≤ l^5)
    (hp : d*|k-j| = Real.pi) :
    ‖spreadValue S U j k T (l+d)+spreadValue S U j k T l‖ ≤ d*b.w (toll a+4643) := by
  let P := piece j T l
  let Q := piece k T l
  let Y := delta j T l d
  let Z := delta k T l d
  let B (f g : ℂ → ℂ) := link U j k f g-link S j k f g
  have hb {f g} (hf : Weigh j l f) (hg : Weigh k l g) :
      ‖B f g‖ ≤ b.w (toll a+4640) :=
    u.two h ht hs hk' hk hw hf hg hl'
  have hx := hb (delta_weigh j hT hl hd hu he) (weigh_piece k hT hl)
  have hy := hb (weigh_piece j hT hl) (delta_weigh k hT hl hd hu he)
  have hz : ‖(d:ℂ)*B Y Z‖ ≤ b.w (toll a+4640) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      (hb (delta_weigh j hT hl hd hu he) (delta_weigh k hT hl hd hu he))
  rw [show spreadValue S U j k T (l+d)+spreadValue S U j k T l =
      (d:ℂ)*(B Y Q + B P Z + d*B Y Z) by
    unfold spreadValue B P Q Y Z
    rw [link_shift h.bench hs hT hl hd hu he hp,link_shift u.bench ht hT hl hd hu he hp]
    ring]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (b.lift_add
    (b.lift_add hx hy (k := toll a+4641) (by omega) (by omega)) hz (by omega) (by omega)) hd.le
end Twist.Outside
end
end PartBounce

section PartOscCost
noncomputable section
namespace Twist.Outside
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

open Set Real
variable {L T : ℝ}
lemma swing (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Bench S b k) (ht : Many.Bench U b k)
    (hk : Many.Level S b k 2280000) (hk' : Many.Level U b k 2280000)
    (hw : |k-j| ≤ b.w 280000) (hT : 1 ≤ T) (p : Pulse b L) (hd : 8 ≤ |k-j|) :
    ‖sample (fun v => spreadValue S U j k T (L*v))‖ ≤
       (π/|k-j|)*b.w (toll a+4643+1) := by
  have hc := (duet_ct h.bench hs hT p.big).sub (duet_ct u.bench ht hT p.big)
  let d := π/|k-j|
  have hn : 0 < |k-j| := by linarith
  have hd' : 0 < d := div_pos Real.pi_pos hn
  have hu : d ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith [Real.pi_lt_four])
  apply p.half_cancel hc hd' hu
  · intro v hv
    exact (h.two u hs ht hk hk' hw (weigh_piece _ hT (p.high hv))
      (weigh_piece _ hT (p.high hv)) (p.low hv)).trans (b.le (by omega))
  intro v hv
  have he : d⁻¹ ≤ (L*v)^5 := by
    have hx : d⁻¹ ≤ b.w 280000 := by
      unfold d;rw [inv_div]
      exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hw
    have hh := pow_le_pow_left₀ p.pos.le (le_mul_of_one_le_right p.pos.le hv.1) 5
    refine hx.trans (le_trans ?_ hh)
    rw [p.rate,b.pow];exact b.le (by decide)
  change ‖spreadValue S U j k T (L*(v+d/L)) + spreadValue S U j k T (L*v)‖ ≤ _
  rw [mul_add,mul_div_cancel₀ _ p.pos.ne']
  exact h.bounce u hs ht hk hk' hw hT (p.high hv) (p.low hv) hd' hu he (div_mul_cancel₀ _ hn.ne')
end Twist.Outside
end
end PartOscCost

section PartTariffPay
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

lemma tariff_total (h : Many.Hall S b T l) (hj : j ∈ indices T) :
    ∑ k ∈ indices T, tariff j k ≤ b.w 5 := by
  rw [← sum_filter_add_sum_filter_not (indices T) (fun k => j ≤ k)]
  exact b.add_le (tariff_half h hj (filter_subset ..) (.inl fun _ hk => (mem_filter.mp hk).2))
    (tariff_half h hj (filter_subset ..) (.inr fun _ hk => (not_le.mp (mem_filter.mp hk).2).le))
    le_rfl le_rfl

lemma tariff_sum {s : Finset ℤ} {M : Type} [NormedAddCommGroup M] {f : ℤ → M}
    (h : Many.Hall S b T l) (hj : j ∈ indices T)
    (hs : s ⊆ indices T) (hf : ∀ k ∈ s, ‖f k‖ ≤ tariff j k * b.w a) :
    ‖∑ k ∈ s, f k‖ ≤ b.w (a+5) := by
  apply (norm_sum_le ..).trans
  refine (sum_le_sum hf).trans ?_
  rw [← sum_mul]
  have hh := sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => (tariff_pos j k).le)
  exact b.mul_le (hh.trans (tariff_total h hj)) le_rfl (b.nn a) (by omega)

def meanPair (S : Many.Spec K) (T L : ℝ) (j k : ℤ) :=
  sample (fun v => duetValue S j k T (L*v))
def meanDiag (S : Many.Spec K) (T L : ℝ) (j : ℤ) :=
  sample (fun v => ev (S.cellDiag T (L*v) j))
def scoreAt (S : Many.Spec K) (T L : ℝ) (j : ℤ) :=
  ((∑ k ∈ indices T, meanPair S T L j k) - meanDiag S T L j).re

lemma pair_spread (h : Many.Bench S b j) (u : Many.Bench U b j) (hs : Many.Bench S b k)
    (ht : Many.Bench U b k) (hT : 1 ≤ T) (p : Pulse b L) :
    meanPair S T L j k - meanPair U T L j k =
    sample (fun v => spreadValue S U j k T (L*v)) := by
  unfold meanPair spreadValue sample
  simp_rw [mul_sub]
  exact (integral_sub (sample_int_on (duet_ct h hs hT p.big))
    (sample_int_on (duet_ct u ht hT p.big))).symm
end Twist
end
end PartTariffPay

section PartOuterRows
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

lemma diag_cont (h : Many.Bench S b j) (hT : 1 ≤ T) (p : Pulse b L) :
    ContinuousOn (fun v => ev (S.cellDiag T (L*v) j)) (Set.Icc 1 2) := by
  apply continuousOn_of_dominated (F := fun v => S.cellDiag T (L*v) j)
    (fun v hv => (h.reader (weigh_diag _ hT (p.high hv))).meas) _
    (h.count.to_norm.int.const_mul ((10:ℝ)^12))
  · exact Filter.Eventually.of_forall fun x => (read_ct h (diag_ct j T L) x).continuousOn
  intro v hv
  exact Filter.Eventually.of_forall fun x =>
    h.cell.table.dominated (by positivity) (fun z _ => (weigh_diag j hT (p.high hv)).dom z) x

lemma Outer_diag (h : Outside S b j a) (u : Outside U b j a)
    (hT : 1 ≤ T) (p : Pulse b L) :
    ‖meanDiag S T L j-meanDiag U T L j‖ ≤ b.w (toll a+4640) := by
  unfold meanDiag sample
  rw [← integral_sub (sample_int_on (diag_cont h.bench hT p)) (sample_int_on (diag_cont u.bench hT p))]
  simp_rw [← mul_sub]
  exact sample_le fun v hv => h.one u (weigh_diag _ hT (p.high hv)) (p.low hv)

lemma Outer_pair (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Bench S b k) (ht : Many.Bench U b k)
    (hk : Many.Level S b k 2280000) (hk' : Many.Level U b k 2280000)
    (hw : distAt j k ≤ b.w 280000) (hT : 1 ≤ T) (p : Pulse b L) :
    ‖meanPair S T L j k - meanPair U T L j k‖ ≤ tariff j k * b.w (toll a+4650) := by
  rw [pair_spread h.bench u.bench hs ht hT p]
  have he := h.bench.fund.num (show (10:ℝ) ≤ 10^80 by norm_num)
  have hd := dist_nn j k
  rw [tariff,le_inv_mul_iff₀ (by linarith)]
  rcases le_total (distAt j k) 8 with hl|hl
  · have hc : ‖sample (fun v => spreadValue S U j k T (L*v))‖ ≤ b.w (toll a+4640) :=
      sample_le fun v hv => h.two u hs ht hk hk' hw (weigh_piece _ hT (p.high hv))
        (weigh_piece _ hT (p.high hv)) (p.low hv)
    exact b.mul_le (le_trans (by linarith : 1+distAt j k ≤ 10) he) hc (norm_nonneg _) (by omega)
  apply (mul_le_mul_of_nonneg_left (h.swing u hs ht hk hk' hw hT p hl) (by linarith : 0 ≤ 1+distAt j k)).trans
  rw [← mul_assoc]
  refine b.mul_le (le_trans ?_ he) le_rfl (b.nn _) (by omega)
  change (1+distAt j k)*(Real.pi/distAt j k) ≤ 10
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_lt_four]
end Twist
end
end PartOuterRows

section PartWindowAverage
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped ComplexConjugate

lemma avg_pair (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) :
    meanPair S T L j k = ev (localPair S T L j k) ∧ Integrable (localPair S T L j k) (law K) := by
  have hc (x : X K) : Continuous (fun v => S.cellWave T (L*v) j x * conj (S.cellWave T (L*v) k x)) :=
    (read_ct (h.bench hj) (piece_ct j T L) x).mul
      (continuous_star.comp (read_ct (h.bench hk) (piece_ct k T L) x))
  refine feel_swap (H := fun v x => S.cellWave T (L*v) j x * conj (S.cellWave T (L*v) k x))
    hc (fun v hv => ?_) ((wall_price h hj hk).int.const_mul ((10:ℝ)^12*10^12)) (fun v hv x => ?_)
  · exact (link_int (h.bench hj) (h.bench hk) (weigh_piece _ h.large (p.high hv))
      (weigh_piece _ h.large (p.high hv))).aestronglyMeasurable
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (bound_wave h hj p v hv x) (bound_wave h hk p v hv x)
    (norm_nonneg _) ((norm_nonneg _).trans (bound_wave h hj p v hv x))).trans_eq (mul_mul_mul_comm ..)

lemma avg_diag (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    meanDiag S T L j = ev (localDiag S T L j) ∧ Integrable (localDiag S T L j) (law K) :=
  feel_swap (H := fun v => S.cellDiag T (L*v) j)
    (read_ct (h.bench hj) (diag_ct j T L))
    (fun v hv => ((h.bench hj).reader (weigh_diag _ h.large (p.high hv))).meas)
    ((h.bench hj).count.to_norm.int.const_mul ((10:ℝ)^12)) (bound_diag h hj p)
end Twist
end
end PartWindowAverage

section PartFrequency
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

def transform (F : ℝ → ℂ) (a w : ℝ) := ∫ t in a..2, F t * cis (w*t)

lemma phase_der (t w : ℝ) :
    HasDerivAt (fun x => cis (w*x)) (cis (w*t)*(w*I)) t := by
  simpa [Function.comp_def,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
    (cis_der (w*t)).scomp t ((hasDerivAt_id' t).const_mul w)

lemma partials (h : ContDiff ℝ ∞ F) (a w : ℝ) :
    transform F a w * (w*I) = F 2 * cis (w*2) - F a * cis (w*a) - transform (deriv F) a w := by
  have hv : Continuous (fun t => cis (w*t)*(w*I)) :=
    (cis_cont.comp (continuous_const.mul continuous_id')).mul continuous_const
  have hu : Continuous (deriv F) := h.continuous_deriv (by simp)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := F) (v := fun t => cis (w*t))
    (fun t _ => (h.differentiable (by simp) t).hasDerivAt) (fun t _ => phase_der t w)
    (hu.intervalIntegrable a 2) (hv.intervalIntegrable a 2)
  simp_rw [← mul_assoc _ _ ((w:ℂ)*I)] at hh
  rw [intervalIntegral.integral_mul_const] at hh
  exact hh

lemma basic_drop (h : ContDiff ℝ ∞ F) (ha : F a = 0) (hb : F 2 = 0) (w : ℝ) :
    ‖transform F a w‖ * |w| = ‖transform (deriv F) a w‖ := by
  have he := congrArg norm (partials h a w)
  simpa [ha,hb,norm_mul,Real.norm_eq_abs] using he

lemma transform_le (ha : a ∈ Icc (1:ℝ) 2) (hh : ∀ t ∈ Icc (1:ℝ) 2, ‖F t‖ ≤ C)
    (w : ℝ) : ‖transform F a w‖ ≤ C := by
  have hc := (norm_nonneg _).trans (hh a ha)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun t ht => ?_)).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr ha.2)]
    exact mul_le_of_le_one_right hc (by linarith [ha.1])
  rw [norm_mul,cis_norm,mul_one]
  rw [uIoc_of_le ha.2] at ht
  exact hh t ⟨ha.1.trans ht.1.le,ht.2⟩
end Twist
end
end PartFrequency

section PartHighPass
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

lemma smooth_next (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (deriv F) :=
  ContDiff.deriv' (hf.of_le (by simp))

def Inside (F : ℝ → ℂ) : Prop := tsupport F ⊆ Icc (5/4) (7/4)

lemma Inside.endpoints (h : Inside F) : F 1 = 0 ∧ F 2 = 0 := by
  constructor
  · exact image_eq_zero_of_notMem_tsupport fun he => by have := (h he).1;norm_num at this
  exact image_eq_zero_of_notMem_tsupport fun he => by have := (h he).2;norm_num at this

lemma Inside.next (h : Inside F) : Inside (deriv F) := tsupport_deriv_subset.trans h

lemma Inside.restrict (h : Inside F) (w : ℝ) :
    (∫ t, F t * cis (w*t)) = transform F 1 w := by
  rw [transform,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  have ht : x ∉ tsupport F := fun he => hx ⟨by linarith [(h he).1],by linarith [(h he).2]⟩
  rw [image_eq_zero_of_notMem_tsupport ht,zero_mul]

lemma rapid (n : ℕ) (hf : ContDiff ℝ ∞ F) (hs : Inside F) :
    ∃ C : ℝ, ∀ w, ‖transform F 1 w‖ * |w|^n ≤ C := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hc⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    exact ⟨C,fun w => by simpa using transform_le ⟨le_rfl,by norm_num⟩ hc w⟩
  | succ n ih =>
    obtain ⟨C,hc⟩ := ih (smooth_next hf) hs.next
    refine ⟨C,fun w => ?_⟩
    rw [pow_succ',← mul_assoc,basic_drop hf hs.endpoints.1 hs.endpoints.2]
    exact hc w

lemma feel_smooth : ContDiff ℝ ∞ feel := by
  unfold feel
  exact Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma speed_bound (n : ℕ) : ∃ C : ℝ, ∀ w, ‖sample (fun t => cis (w*t))‖ * |w|^n ≤ C := by
  obtain ⟨C,hc⟩ := rapid n feel_smooth feel_sup
  refine ⟨C,fun w => ?_⟩
  rw [sample,Inside.restrict feel_sup]
  exact hc w
end Twist
end
end PartHighPass

section PartThird
noncomputable section
namespace Twist
open Osc MeasureTheory Set Complex
open PrimeRows (X coord)
open scoped ContDiff Topology
variable {a w u v C : ℝ} {F : ℝ → ℂ}

lemma third_drop (hf : ContDiff ℝ ∞ F) (hs : Inside F)
    (ha : a ∈ Icc (1:ℝ) 2) (h₀ : F a = 0) (h₁ : deriv F a = 0)
    (h₂ : ‖deriv (deriv F) a‖ ≤ u) (h₃ : ∀ t ∈ Icc (1:ℝ) 2, ‖deriv (deriv (deriv F)) t‖ ≤ v)
    (w : ℝ) : ‖transform F a w‖ * |w|^3 ≤ u+v := by
  have h := smooth_next hf
  rw [pow_succ,pow_succ,pow_one,← mul_assoc,← mul_assoc,basic_drop hf h₀ hs.endpoints.2,
    basic_drop h h₁ hs.next.endpoints.2]
  have ht : ‖(w:ℂ)*I‖ = |w| := by simp [Real.norm_eq_abs]
  rw [← ht,← norm_mul,partials (smooth_next h),hs.next.next.endpoints.2,zero_mul,zero_sub]
  apply (norm_sub_le ..).trans
  rw [norm_neg,norm_mul,cis_norm,mul_one]
  exact add_le_add h₂ (transform_le ha h₃ w)

abbrev Param := ℝ × ℝ × ℝ
def parBox := Icc ((-4,-4,-4):Param) (4,4,4)
def scheme (G : Param → ℝ → ℂ) := ContDiff ℝ ∞ (Function.uncurry G)
variable {G : Param → ℝ → ℂ}

lemma scheme.atP (h : scheme G) (p : Param) : ContDiff ℝ ∞ (G p) :=
  (show ContDiff ℝ ∞ (Function.uncurry G) from h).comp (contDiff_const.prodMk contDiff_id)

lemma scheme.next (h : scheme G) : scheme (fun p => deriv (G p)) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry G) := h
  have hd : Function.uncurry (fun p => deriv (G p)) =
      fun y => fderiv ℝ (Function.uncurry G) y ((0:Param),(1:ℝ)) := by
    ext1 y
    exact ((hf.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt y.2
      ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2))).deriv
  unfold scheme
  rw [hd]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
end Twist
end
end PartThird

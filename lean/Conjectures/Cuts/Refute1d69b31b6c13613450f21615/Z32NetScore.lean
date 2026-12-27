import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z26GaussianSquare
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z31Crowd
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z10SampleShift

section PartNetScore
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable {R : Ruler b} {x : X K} {y : X K × Trio}

def sticker (S : Many.Spec K) (T : ℝ) (j : ℤ) (R : Ruler b) :=
  bell (j/T)^2 * (R.grip * (R.fee*(4/45+energy S b j/15)))

lemma score_net (h : Many.Hall S b T l) (hj : j ∈ indices T) (hs : Spot S b j a)
    (R : Ruler b) (hr : Ruler.Stocks b) :
    |scoreAt S T R.L j - sticker S T j R| ≤ b.w (-174080) + b.w (8*a-4920000+35) := by
  apply (abs_sub_le ..).trans
  apply (add_le_add (score_pred h hj hs R) le_rfl).trans
  let F (n : ℤ) (p : X K × Trio) := R.pred (train S R j p n)
  let c (n : ℤ) := Ruler.frozen j T (R.point j n)
  have hi (n : ℤ) : Integrable (F n) (skyLaw K) :=
    localJet_int R.test S b j (R.point j n) R.s
  let m := R.fee*(4/45+energy S b j/15)
  have hh : sticker S T j R = ∑ n ∈ R.nodes, c n * m := by
    unfold c Ruler.frozen Ruler.point sticker Ruler.grip m
    simp only [add_sub_cancel_left,← sum_mul,← mul_sum,mul_assoc]
  change b.w (-174084) + |(∫ p, ∑ n ∈ R.nodes, c n*F n p ∂skyLaw K) - _| ≤ _
  rw [hh,integral_finsetSum _ (fun n _ => (hi n).const_mul (c n)),← sum_sub_distrib]
  refine le_trans (add_le_add_right (abs_sum_le_sum_abs ..) _) ?_
  have hq (n : ℤ) (hn : n ∈ R.nodes) :
      |(∫ p, c n*F n p ∂skyLaw K)-c n*m| ≤ b.w (-235196)+b.w (8*a-4800000-179000+31) := by
    rw [integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ c n from Ruler.frozen_nn ..)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Ruler.frozen_le ..)).trans (R.model_mean hr hs _)
  refine le_trans (add_le_add_right (sum_le_sum hq) _) ?_
  rw [sum_const,nsmul_eq_mul,mul_add,← add_assoc]
  exact add_le_add (b.add_le le_rfl (b.mul_le R.nodes_num le_rfl (b.nn _) (k := -176195)
    (by decide)) (by decide) (by decide)) (b.mul_le R.nodes_num le_rfl (b.nn _) (by omega))
end Twist
end
end PartNetScore

section PartOutsideSum
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

def outCost (a : ℤ) := max (toll a+4660) (-739980)

lemma Outside.pair (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Hall S b T l) (ht : Many.Hall U b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (h₁ : Many.Level S b k 2280000) (h₂ : Many.Level U b k 2280000)
    (p : Pulse b L) (d : Decay b) :
    ‖meanPair S T L j k-meanPair U T L j k‖ ≤ tariff j k * b.w (outCost a-6) := by
  rcases le_total (distAt j k) (b.w 280000) with hd|hd
  · exact (Outer_pair h u (hs.bench hk) (ht.bench hk) h₁ h₂ hd hs.large p).trans
      (mul_le_mul_of_nonneg_left (b.le (by unfold outCost;omega)) (tariff_pos ..).le)
  apply (norm_sub_le ..).trans
  refine (add_le_add (remote hs hj hk p d hd) (remote ht hj hk p d hd)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (b.add (by unfold outCost;omega) (by unfold outCost;omega))
    (tariff_pos ..).le

lemma Outside.row (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Hall S b T l) (ht : Many.Hall U b T l) (hj : j ∈ indices T)
    (h₁ : ∀ k ∈ indices T, Many.Level S b k 2280000)
    (h₂ : ∀ k ∈ indices T, Many.Level U b k 2280000) (p : Pulse b L) (d : Decay b) :
    |scoreAt S T L j-scoreAt U T L j| ≤ b.w (outCost a) := by
  rw [scoreAt,scoreAt,← Complex.sub_re,sub_sub_sub_comm,← sum_sub_distrib]
  apply (Complex.abs_re_le_norm _).trans
  exact b.lift_sub (tariff_sum hs hj (Subset.refl _) fun k hk =>
    h.pair u hs ht hj hk (h₁ k hk) (h₂ k hk) p d) (Outer_diag h u hs.large p)
    (by omega) (by unfold outCost;omega)
end Twist
end
end PartOutsideSum

section PartOuterFrame
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable (V : Frame K)

lemma hallF (y : X K) : Many.Hall (V.F y) V.b V.T 2 := V.left.rehold _
lemma hallG (y : X K) : Many.Hall (V.G y) V.b V.T 2 := V.right.rehold _

lemma fullF (y : X K) (k : ℤ) : Many.Level (V.F y) V.b k 2280000 :=
  Many.Level.full (V.hallF y).armed.toReady
    ((V.b.le (by have := (rates_mem.mp (V.rate k)).2;omega)).trans (V.floorF k y))

lemma fullG (y : X K) (k : ℤ) : Many.Level (V.G y) V.b k 2280000 :=
  Many.Level.full (V.hallG y).armed.toReady
    ((V.b.le (by have := (rates_mem.mp (V.rate k)).2;omega)).trans (V.floorG k y))

def changeAt (L : ℝ) (y : X K) (j : ℤ) := scoreAt (V.G y) V.T L j - scoreAt (V.F y) V.T L j

lemma erase_row (p : Pulse V.b L) (d : Decay V.b) (y : X K)
    (hj : j ∈ indices V.T) (he : V.rank j ≤ 555000) :
    |V.changeAt L y j| ≤ V.b.w (outCost (2*V.rank j+1)) := by
  have ha := (rates_mem.mp (V.rate j)).1
  exact Outside.row ⟨(V.hallG y).bench hj,by omega,by omega,V.floorG j y⟩
    ⟨(V.hallF y).bench hj,by omega,by omega,V.floorF j y⟩ (V.hallG y) (V.hallF y) hj
    (fun k _ => V.fullG y k) (fun k _ => V.fullF y k) p d
end Twist.Frame
end
end PartOuterFrame

section PartErase
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable (V : Frame K)

lemma erase_bin (p : Pulse V.b L) (d : Decay V.b) (y : X K) (ha : a ∈ rates) :
    ‖∑ j ∈ V.bin a, (if j ∈ V.belt then 0 else V.changeAt L y j)‖ ≤ V.b.w 1669700 := by
  by_cases hh : a ≤ 555000
  · apply V.b.sum_norm (V.bin_card ha) (j := outCost (2*a+1)) _ (by
      have := (rates_mem.mp ha).1
      unfold outCost toll
      omega)
    intro j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hj
    rw [ite_eq_right (show j ∉ V.belt from fun h => by
      have := (mem_filter.mp h).2;omega),Real.norm_eq_abs,← he]
    exact V.erase_row p d y hi (by omega)
  have he (j) (hj : j ∈ V.bin a) :
      (if j ∈ V.belt then 0 else V.changeAt L y j) = 0 := by
    obtain ⟨hi,hk⟩ := mem_filter.mp hj
    exact ite_eq_left (mem_filter.mpr ⟨hi,by omega⟩)
  rw [sum_eq_zero he,norm_zero]
  exact V.b.nn _

lemma erase (p : Pulse V.b L) (d : Decay V.b) (y : X K) :
    |(∑ j ∈ indices V.T, V.changeAt L y j)-(∑ j ∈ V.belt, V.changeAt L y j)| ≤
      V.b.w 1669701 := by
  have he := V.b.sum_norm (rate_count V.rich) (fun a ha => V.erase_bin p d y ha) (k := 1669701) le_rfl
  rw [V.aggregate,Real.norm_eq_abs] at he
  rw [belt,sum_filter,← sum_sub_distrib]
  simpa only [belt,mem_filter] using
    (show |∑ j ∈ indices V.T, (V.changeAt L y j -
      (if 555000 < V.rank j then V.changeAt L y j else 0))| ≤ V.b.w 1669701 by
      refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun j hj => ?_))) he
      simp only [belt,mem_filter,hj,true_and];split <;> simp)
end Twist.Frame
end
end PartErase

section PartDelta
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable (V : Frame K) (R : Ruler V.b)

def fresh (y : X K) (j : ℤ) :=
  bell (j/V.T)^2 * (energy (V.G y) V.b j - energy (V.F y) V.b j)

lemma delta_row (hr : Ruler.Stocks V.b) (y : X K) (hj : j ∈ indices V.T) :
    |V.changeAt R.L y j - R.price*V.fresh y j| ≤
      V.b.w (-174078)+V.b.w (8*V.rank j-4920000+37) := by
  have hf := score_net (V.hallF y) hj ⟨(V.hallF y).armed,V.rate j,V.floorF j y⟩ R hr
  have hg := score_net (V.hallG y) hj ⟨(V.hallG y).armed,V.rate j,V.floorG j y⟩ R hr
  rw [show R.price*V.fresh y j =
      sticker (V.G y) V.T j R - sticker (V.F y) V.T j R by unfold sticker fresh Ruler.price;ring]
  unfold changeAt
  rw [sub_sub_sub_comm]
  apply (abs_sub ..).trans
  apply (add_le_add hg hf).trans
  rw [add_add_add_comm]
  exact add_le_add (V.b.add (by decide) (by decide)) (V.b.add (by omega) (by omega))

lemma delta_cost :
    ∑ j ∈ V.belt, V.b.w (8*V.rank j-4920000+37) ≤ V.b.w 1676600 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show V.belt ⊆ indices V.T from
    filter_subset _ _) fun _ _ _ => V.b.nn _) ?_
  rw [← V.aggregate]
  refine V.b.sum_bound (rate_count V.rich) (j := 1676599) ?_ le_rfl
  intro a ha
  apply V.b.sum_bound (V.bin_card ha) (j := 8*a-4920000+37) _ (by
    have := (rates_mem.mp ha).2;omega)
  intro i hi
  rw [(mem_filter.mp hi).2]
end Twist.Frame
end
end PartDelta

section PartHarvest
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable (V : Frame K) (R : Ruler V.b)

def harvest (S : Many.Spec K) (T L : ℝ) := ∑ j ∈ indices T, scoreAt S T L j

lemma kept_cost (hr : Ruler.Stocks V.b) (y : X K) :
    |(∑ j ∈ V.belt, V.changeAt R.L y j) - R.price*(∑ j ∈ V.belt, V.fresh y j)| ≤
      V.b.w 1676650 := by
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum (fun j hj => V.delta_row R hr y (mem_filter.mp hj).1)) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact V.b.add_le (V.b.mul_le V.belt_card le_rfl (V.b.nn _) (k := 1671000)
    (by decide)) V.delta_cost (by decide) (by decide)

lemma harvested (hr : Ruler.Stocks V.b) (y : X K) :
    |harvest (V.G y) V.T R.L - harvest (V.F y) V.T R.L -
      R.price*(∑ j ∈ V.belt, V.fresh y j)| ≤ V.b.w 1676700 := by
  rw [harvest,harvest,← sum_sub_distrib]
  exact (abs_sub_le ..).trans (V.b.add_le (V.erase R.pulse R.decay y)
    (V.kept_cost R hr y) (by decide) (by decide))

lemma fresh_int (j : ℤ) :
    Integrable (fun y => V.fresh y j) (law K) ∧
    (∫ y, V.fresh y j ∂law K) = V.interest j := by
  have hk : 3 ≤ K := by have := V.big.big;omega
  have hf : Integrable (fun y => energy (V.F y) V.b j) (law K) := by
    have he (y : X K) := bias_two (b := V.b) V.matchGrid.two (renew {3} V.x y)
      ((V.fullF y j).amp)
    unfold F
    simp_rw [he,replace2 V.x _ hk]
    exact integrable_const _
  have hg : Integrable (fun y => energy (V.G y) V.b j) (law K) := by
    have he (y : X K) := bias_three (b := V.b) V.matchGrid.three
      (three_zero _ _ (by rw [← V.twist];exact V.mode)) (renew {3} V.x y) ((V.fullG y j).amp)
    unfold G
    simp_rw [he,replace2 V.x _ hk,replace3]
    have hc := sampled_ct V.U.g (pairU V.U.d (coord V.x 2) (V.U.arg j)) (V.U.arg j*Real.log 3)
    exact (cube_int (hc.comp (continuous_apply (ix K 3)))).const_mul _ |>.const_mul _
  refine ⟨(hg.sub hf).const_mul _,?_⟩
  unfold fresh
  rw [integral_const_mul,integral_sub hg hf]
  rfl
end Twist.Frame
end
end PartHarvest

section PartBilled
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable {v : ℝ}
lemma retune (h : Many.Hall S b T l) (p : Pulse b L) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    Many.Hall S b T (L*v) := {h with freq := p.high hv, cap := p.low hv}

def slice (S : Many.Spec K) (T L : ℝ) (j : ℤ) (v : ℝ) :=
  (∑ k ∈ indices T, duetValue S j k T (L*v)) - ev (S.cellDiag T (L*v) j)
def billSum (S : Many.Spec K) (T L v : ℝ) := ∑ j ∈ indices T, slice S T L j v

lemma slice_ct (h : Many.Hall S b T l) (p : Pulse b L) (hj : j ∈ indices T) :
    ContinuousOn (slice S T L j) (Set.Icc 1 2) :=
  (continuousOn_finsetSum _ (fun _ hk => duet_ct (h.bench hj) (h.bench hk) h.large p.big)).sub
    (diag_cont (h.bench hj) h.large p)

lemma billSum_ct (h : Many.Hall S b T l) (p : Pulse b L) :
    ContinuousOn (billSum S T L) (Set.Icc 1 2) :=
  continuousOn_finsetSum _ (fun _ hj => slice_ct h p hj)

lemma billSum_re (h : Many.Hall S b T l) (p : Pulse b L) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    (billSum S T L v).re = ∫ x, S.bill T (L*v) x ∂law K := by
  have hh := retune h p hv
  have hw := avgSq_sum (s := indices T) (fun _ hj => hh.wave hj)
  rw [Many.Spec.bill,score_ev hh.full_wave (hh.diags (Subset.refl _)),hh.diag_ev]
  unfold Many.Spec.waveTotal
  rw [hw]
  unfold billSum slice
  rw [sum_sub_distrib]
  rfl

lemma slice_sample (h : Many.Hall S b T l) (p : Pulse b L) (hj : j ∈ indices T) :
    sample (slice S T L j) = (∑ k ∈ indices T, meanPair S T L j k)-meanDiag S T L j := by
  let f := fun k : ℤ => fun v => duetValue S j k T (L*v)
  have hm (k : ℤ) (hk : k ∈ indices T) : ContinuousOn (f k) (Set.Icc 1 2) :=
    duet_ct (h.bench hj) (h.bench hk) h.large p.big
  rw [← show sample (fun v => ∑ k ∈ indices T, f k v) = ∑ k ∈ indices T, meanPair S T L j k from
    sample_sum (indices T) f hm]
  unfold sample slice meanDiag
  simp_rw [mul_sub]
  exact integral_sub (sample_int_on (continuousOn_finsetSum _ hm))
    (sample_int_on (diag_cont (h.bench hj) h.large p))

lemma harvest_sample (h : Many.Hall S b T l) (p : Pulse b L) :
    Frame.harvest S T L = (sample (billSum S T L)).re := by
  unfold billSum
  rw [sample_sum _ (slice S T L) (fun _ hj => slice_ct h p hj),Complex.re_sum]
  exact sum_congr rfl fun j hj => congrArg Complex.re (slice_sample h p hj).symm
end Twist
end
end PartBilled

section PartMarket
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable (V : Frame K) (R : Ruler V.b)

def shift (S : Many.Spec K) (T L : ℝ) (x : X K) := harvest (S.rehold x) T L

def gain (L : ℝ) :=
  (∫ y, shift V.U V.T L (renew {3} V.x y) ∂law K) -
  ∫ y, shift V.S V.T L (renew {3} V.x y) ∂law K

lemma gain_close (hr : Ruler.Stocks V.b)
    (hf : Integrable (fun y => shift V.S V.T R.L (renew {3} V.x y)) (law K))
    (hg : Integrable (fun y => shift V.U V.T R.L (renew {3} V.x y)) (law K)) :
    |V.gain R.L - R.price * (∑ j ∈ V.belt, V.interest j)| ≤ V.b.w 1676700 := by
  have hi (j : ℤ) (_ : j ∈ V.belt) := (V.fresh_int j).1
  have he : (∑ j ∈ V.belt, V.interest j) = ∫ y, ∑ j ∈ V.belt, V.fresh y j ∂law K := by
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl fun j _ => (V.fresh_int j).2.symm
  rw [gain,he,← integral_sub hg hf,← integral_const_mul,
    ← integral_sub (hg.sub' hf) ((integrable_finsetSum _ hi).const_mul _),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := V.b.w 1676700)
    (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (V.harvested R hr y))).trans
  simp

lemma gain_good (hr : Ruler.Stocks V.b)
    (hf : Integrable (fun y => shift V.S V.T R.L (renew {3} V.x y)) (law K))
    (hg : Integrable (fun y => shift V.U V.T R.L (renew {3} V.x y)) (law K))
    (hs : V.S.d = V.D.swing V.b) : V.b.w 1678400 ≤ V.gain R.L := by
  have he := V.gain_close R hr hf hg
  have h₁ := mul_le_mul (R.price_floor hr) (V.earnings hs) (V.b.nn _) ((V.b.nn _).trans (R.price_floor hr))
  rw [V.b.prod] at h₁
  have h₂ := (V.b.add (i := 1678400) (j := 1676700) (by decide) (by decide)).trans h₁
  linarith only [h₂,(abs_le.mp he).1]

lemma gain_flat (hr : Ruler.Stocks V.b)
    (hf : Integrable (fun y => shift V.S V.T R.L (renew {3} V.x y)) (law K))
    (hg : Integrable (fun y => shift V.U V.T R.L (renew {3} V.x y)) (law K))
    (hs : V.S.d = 0) : V.gain R.L ≤ V.b.w 1676700 := by
  have he := V.gain_close R hr hf hg
  rw [V.no_belt hs,sum_empty,mul_zero,sub_zero] at he
  exact (le_abs_self _).trans he
end Twist.Frame
end
end PartMarket

section PartRevenue
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable {v : ℝ}
def pin (v : ℝ) := max 1 (min 2 v)
lemma pin_ct : Continuous pin := by unfold pin;fun_prop
lemma pin_in (v : ℝ) : pin v ∈ Set.Icc (1:ℝ) 2 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

lemma pin_eq (hv : v ∈ Set.Icc (1:ℝ) 2) : pin v = v := by
  rw [pin,min_eq_right hv.2,max_eq_right hv.1]

def revenue (S : Many.Spec K) (T L v : ℝ) := (billSum S T L (pin v)).re

lemma revenue_ct (h : Many.Hall S b T l) (p : Pulse b L) :
    Continuous (revenue S T L) :=
  Complex.continuous_re.comp ((billSum_ct h p).comp_continuous pin_ct pin_in)

lemma revenue_eq (h : Many.Hall S b T l) (p : Pulse b L) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    revenue S T L v = ∫ x, S.bill T (L*v) x ∂law K := by
  rw [revenue,pin_eq hv]
  exact billSum_re h p hv

lemma harvest_eq (h : Many.Hall S b T l) (p : Pulse b L) :
    Frame.harvest S T L = ∫ v, bump v * revenue S T L v := by
  rw [harvest_sample h p,sample]
  refine (integral_re (sample_int_on (billSum_ct h p))).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  change (feel v * billSum S T L v).re = _
  simp only [feel,Complex.re_ofReal_mul]
  by_cases hv : v ∈ Set.Icc (1:ℝ) 2
  · rw [revenue,pin_eq hv]
  have hh : feel v = 0 := by simpa using feel_off v hv (h := 0) le_rfl (by norm_num)
  have he : bump v = 0 := Complex.ofReal_eq_zero.mp hh
  simp [he]
end Twist
end
end PartRevenue

section PartProcess
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable {H : ℝ → X K → ℝ} {u : ℝ}
lemma channel (hc : ∀ x, Continuous (fun v => H v x))
    (hm : ∀ v, Integrable (H v) (law K))
    (hh : ∀ v x, |H v x| ≤ u) :
    Integrable (fun x => ∫ v, bump v * H v x) (law K) ∧
    Integrable (fun v => bump v * ∫ x, H v x ∂law K) ∧
    (∫ x, ∫ v, bump v * H v x ∂volume ∂law K) = ∫ v, bump v * ∫ x, H v x ∂law K := by
  have ha := ae_param (H := fun v x => ((bump v * H v x:ℝ):ℂ))
    (fun x => Complex.continuous_ofReal.comp (bump.continuous.mul (hc x)))
    (fun v => Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hm v).const_mul _).aestronglyMeasurable)
  have hi : Integrable (Function.uncurry (fun v x => bump v * H v x)) (volume.prod (law K)) := by
    refine ((bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport).mul_prod
      (integrable_const u)).mono' (Complex.continuous_re.comp_aestronglyMeasurable ha) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (show 0 ≤ bump p.1 from bump.nonneg)]
    exact mul_le_mul_of_nonneg_left (hh ..) bump.nonneg
  have hj : Integrable (fun v => ∫ x, bump v * H v x ∂law K) := hi.integral_prod_left
  have he := integral_integral_swap (f := fun v x => bump v * H v x) hi
  simp only [integral_const_mul (μ := law K)] at hj he
  exact ⟨hi.integral_prod_right,hj,he.symm⟩
end Twist
end
end PartProcess

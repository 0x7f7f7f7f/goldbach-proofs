import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z29WallMove
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z30RimCost
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z26GaussianSquare
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z23MidError
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z05Gap
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z13RosterRead
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z11Tariff

section PartCrowd
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable {R : Ruler b} {x : X K} {y : X K × Trio}

lemma neighbor_card (h : Rich b) (T : ℝ) (j : ℤ) :
    ((neighbors T j).card:ℝ) ≤ b.w 1 := by
  apply (card_diam (M := 8) (by norm_num) ?_).trans (h.num (by norm_num))
  intro k hk r hr
  have he : |(k:ℝ)-j| < 4 := (way hk).2
  have hh : |(r:ℝ)-j| < 4 := (way hr).2
  linarith [abs_sub_le (k:ℝ) j r,abs_sub_comm (r:ℝ) j]

lemma crowd_mom (h : Many.Hall S b T l) (hj : j ∈ indices T) :
    Mom (law K) 4 (crowd S T j) (b.w 3) :=
  (mom_set (F := wall S) (s := neighbors T j) (by decide : 1 ≤ 4)
    (fun _ hk => (h.bench (way hk).1).count.to_norm)).weak
      (b.mul_le (neighbor_card h.fund.toRich T j) le_rfl (b.nn _) le_rfl)
lemma crowd_often (h : Many.Hall S b T l) (hj : j ∈ indices T) :
    Nearly (law K) b (-990000) (fun x => crowd S T j x ≤ b.w 10) := by
  have hc := neighbor_card h.fund.toRich T j
  have ht := Nearly.all (F := fun k x => wall S k x ≤ b.w 6) hc (j := -1000000)
    (k := -990000) (fun _ hk => wall_often (h.bench (way hk).1)) (by decide)
  exact ht.imply fun x hx => b.sum_bound hc hx (by decide)

lemma present_mom (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) :
    Mom (law K) 2 (present S T R.L j) (b.w 7) := by
  have hc := crowd_mom h hj
  have hh := (hc.mul_one hc).const_mul (81:ℝ)
  rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 81),b.prod] at hh
  apply (hh.weak (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (by decide))).via
  · exact (Finset.aestronglyMeasurable_fun_sum (neighbors T j) fun k hk =>
      Complex.continuous_re.comp_aestronglyMeasurable
        (avg_pair h hj (way hk).1 R.pulse).2.aestronglyMeasurable).sub
      (Complex.continuous_re.comp_aestronglyMeasurable (avg_diag h hj R.pulse).2.aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,present_eq h hj R x]
  refine (Ruler.actual_le hj R _).trans ?_
  apply (mul_le_mul_of_nonneg_right (cash h hj x) (by norm_num : (0:ℝ) ≤ 81)).trans
  rw [sq,mul_comm _ (81:ℝ)]
  exact Real.le_norm_self _
end Twist
end
end PartCrowd

section PartModelMean
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

lemma lead_int (S : Many.Spec K) (b : Base) (j : ℝ) :
    (∫ x, leadW (S.bias b j x) ∂law K) = 4/45+energy S b j/15 := by
  have hi : Integrable (fun x => S.bias b j x ^ 2) (law K) := cube_int ((S.bias_ct b j).pow 2)
  unfold leadW
  rw [integral_add (integrable_const _) (hi.div_const _),
    integral_const,probReal_univ,one_smul,integral_div];rfl

variable {a : ℤ}
lemma bill_mean (h : Stocks b) (p : Spot S b j a) :
    |(∫ x, billAt R.pred (S.bias b j x) ∂law K) - R.fee*(4/45+energy S b j/15)| ≤
      b.w (-235197)+b.w (8*a-4800000-179000+31) := by
  have hc := S.bias_ct b j
  have hi := R.test.bill_int (law K) hc.measurable
  have hj : Integrable (fun x => R.fee*leadW (S.bias b j x)) (law K) :=
    cube_int (by unfold leadW;fun_prop)
  have hk : Integrable (fun x => b.w (-235197)+b.w (-178997)*(S.bias b j x)^4) (law K) :=
    cube_int (by fun_prop)
  rw [← lead_int,← integral_const_mul,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hk (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact R.bill_lead h _
  have h4 : Integrable (fun x => S.bias b j x ^ 4) (law K) := cube_int (hc.pow 4)
  rw [integral_add (integrable_const _) (h4.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  exact add_le_add_right (b.mul_le le_rfl p.fourth
    (integral_nonneg fun x => by positivity) (by omega)) _

lemma model_mean (h : Stocks b) (p : Spot S b j a) (c : ℝ) :
    |(∫ y, R.pred (localJet S b j c R.s y) ∂skyLaw K) - R.fee*(4/45+energy S b j/15)| ≤
      b.w (-235196)+b.w (8*a-4800000-179000+31) := by
  apply (abs_sub_le ..).trans
  apply (add_le_add (R.local_bill p.ready p.pos c) (R.bill_mean h p)).trans
  rw [← add_assoc]
  exact add_le_add_left (b.add (by decide) (by decide)) _
end Twist.Ruler
end
end PartModelMean

section PartNearMean
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable {R : Ruler b} {x : X K} {y : X K × Trio}

def samplePred (S : Many.Spec K) (T : ℝ) (j : ℤ) (R : Ruler b) (p : X K × Trio) :=
  R.prospect j T (train S R j p)
def sampleLoss (S : Many.Spec K) (j : ℤ) (R : Ruler b) (p : X K × Trio) :=
  b.w (-179975) + R.hazard (train S R j p) + R.hazard (train S R j p)

lemma good_loss (h : Many.Hall S b T l) (hj : j ∈ indices T) (hs : Spot S b j a) (R : Ruler b) :
    Nearly (skyLaw K) b (-500000)
      (fun p => |present S T R.L j p.1 - samplePred S T j R p| ≤ sampleLoss S j R p) := by
  have hu := (crowd_often h hj).pull (measurePreserving_fst (μ := law K) (ν := noise))
  have he := sound_many (h.bench hj) hs R
  apply (hu.both he (k := -500000) (by decide) (by decide)).imply
  rintro p ⟨hc,ht⟩
  have hw := (cash h hj p.1).trans (pow_le_pow_left₀ (crowd_nn ..) hc 2)
  rw [b.pow] at hw
  rw [present_eq h hj R]
  exact (tune_scope (h.bench hj) hs p.1).deterministic ht hj
    ((b.le (by decide)).trans h.low) hw

lemma gather_mom (S : Many.Spec K) (T : ℝ) (j : ℤ) (R : Ruler b) :
    Mom (skyLaw K) 2 (samplePred S T j R) (b.w 59002) := by
  refine Mom.from_const (by decide) (b.nn _) ?_ (Filter.Eventually.of_forall fun p => ?_)
  · unfold samplePred Ruler.prospect
    apply Finset.aestronglyMeasurable_fun_sum
    intro n _
    exact ((localJet_int R.test S b j (R.point j n) R.s).const_mul
      (Ruler.frozen j T (R.point j n))).aestronglyMeasurable
  rw [Real.norm_eq_abs]
  exact R.prospect_le ..
end Twist
end
end PartNearMean

section PartThinMean
noncomputable section
namespace Twist.Nearly
open Osc MeasureTheory Finset
open PrimeRows (X coord)
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] {b : Base} {i j k : ℤ} {m : ℕ} {P Q : Ω → Prop} {f : Ω → E}

def stain (μ : Measure Ω) (P : Ω → Prop) :=
  (toMeasurable μ {x | ¬P x}).indicator (fun _ => (1:ℝ))
lemma stain_cost (hp : Nearly μ b (-500000) P) :
    Mom μ 2 (stain μ P) (b.w (-250000)) := by
  have hs := measurableSet_toMeasurable μ {x | ¬P x}
  have hi : Integrable (stain μ P) μ := (integrable_const 1).indicator hs
  refine Mom.from_mono (by decide) (b.nn _) hi.aestronglyMeasurable hi ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    unfold stain
    by_cases hx : x ∈ toMeasurable μ {x | ¬ P x} <;> simp [hx]
  rw [stain,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
    measure_toMeasurable,b.pow]
  exact hp
lemma extract {F H : Ω → ℝ} (hp : Nearly μ b (-500000) P)
    (hf : Mom μ 2 F (b.w 59003)) (hh : Integrable H μ) (hn : ∀ x, 0 ≤ H x)
    (he : ∀ x, P x → |F x| ≤ H x) :
    |∫ x, F x ∂μ| ≤ (∫ x, H x ∂μ)+b.w (-190997) := by
  have h : Mom μ 1 (fun x => F x * stain μ P x) (b.w (-190997)) :=
    (hf.mul hp.stain_cost).weak (b.mul_le le_rfl le_rfl (b.nn _) (by decide))
  rw [← Real.norm_eq_abs]
  apply le_trans _ (add_le_add le_rfl h.integral_norm)
  rw [← integral_add hh h.to_norm.int]
  apply norm_integral_le_of_norm_le (hh.add h.to_norm.int)
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖F x‖ ≤ H x + ‖F x * stain μ P x‖
  rw [Real.norm_eq_abs (F x)]
  by_cases hx : P x
  · exact (he x hx).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hu : stain μ P x = 1 := Set.indicator_of_mem
    (subset_toMeasurable μ {x | ¬P x} (show x ∈ {x | ¬P x} from hx)) _
  simp only [hu,mul_one,Real.norm_eq_abs]
  exact le_add_of_nonneg_left (hn x)
end Twist.Nearly
end
end PartThinMean

section PartLossMean
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable {R : Ruler b} {x : X K} {y : X K × Trio}

lemma loss_nn (S : Many.Spec K) (j : ℤ) (R : Ruler b) (p : X K × Trio) :
    0 ≤ sampleLoss S j R p := add_nonneg (add_nonneg (b.nn _) (R.hazard_nn _)) (R.hazard_nn _)

lemma loss_mean (hs : Spot S b j a) (R : Ruler b) :
    Integrable (sampleLoss S j R) (skyLaw K) ∧
    (∫ p, sampleLoss S j R p ∂skyLaw K) ≤ b.w (-174086) := by
  let F (n : ℤ) (p : X K × Trio) := R.peril (train S R j p n)
  have hi (n : ℤ) : Integrable (F n) (skyLaw K) :=
    localJet_int R.peril_low.toTest S b j (R.point j n) R.s
  have hh : Integrable (fun p => R.hazard (train S R j p)) (skyLaw K) :=
    integrable_finsetSum _ (fun n _ => hi n)
  have hd : (∫ p, R.hazard (train S R j p) ∂skyLaw K) ≤ b.w (-174088) := by
    change (∫ p, ∑ n ∈ R.nodes, F n p ∂skyLaw K) ≤ _
    rw [integral_finsetSum _ (fun n _ => hi n)]
    exact b.sum_bound R.nodes_num (j := -233089)
      (fun n _ => by
        have hx := R.peril_low.expected R hs (R.point j n)
        rw [show (-233090:ℤ)+1 = -233089 by decide] at hx
        exact hx) (by decide)
  have hj : Integrable (fun p => b.w (-179975)+R.hazard (train S R j p)) (skyLaw K) :=
    (integrable_const (b.w (-179975))).add hh
  refine ⟨hj.add hh,?_⟩
  unfold sampleLoss
  rw [integral_add hj hh,integral_add (integrable_const (b.w (-179975))) hh,
    integral_const,probReal_univ,one_smul]
  exact b.add_le (b.add_le le_rfl hd (k := -174087) (by decide) (by decide)) hd (by decide) (by decide)
end Twist
end
end PartLossMean

section PartPairExpand
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped ComplexConjugate

def entry (S : Many.Spec K) (x : X K) (T L : ℝ) (j k : ℤ) (z y : ℂ) :=
  ((mult S x z:ℂ)*(mult S x y:ℂ))*(side j T z*side k T y)*kernel L z y

lemma sample_entry (S : Many.Spec K) (x : X K) (T L : ℝ) (j k : ℤ) (z y : ℂ) :
    sample (fun v => ((mult S x z:ℂ)*piece j T (L*v) z) *
      conj ((mult S x y:ℂ)*piece k T (L*v) y)) = entry S x T L j k z y := by
  unfold entry kernel
  rw [← sample_const]
  refine sample_same fun v _ => ?_
  rw [map_mul,Complex.conj_natCast,mul_mul_mul_comm,split_piece];ring

lemma expand_pair (S : Many.Spec K) (x : X K) {s t : Finset ℂ}
    (hs : ∀ v ∈ Set.Icc (1:ℝ) 2, S.cellWave T (L*v) j x =
      ∑ z ∈ s, (mult S x z:ℂ)*piece j T (L*v) z)
    (ht : ∀ v ∈ Set.Icc (1:ℝ) 2, S.cellWave T (L*v) k x =
      ∑ y ∈ t, (mult S x y:ℂ)*piece k T (L*v) y) :
    localPair S T L j k x = ∑ z ∈ s, ∑ y ∈ t, entry S x T L j k z y := by
  let f (z y : ℂ) (v : ℝ) := ((mult S x z:ℂ)*piece j T (L*v) z) *
      conj ((mult S x y:ℂ)*piece k T (L*v) y)
  have hc (z y) : Continuous (f z y) :=
    (continuous_const.mul (piece_ct j T L z)).mul
      (continuous_star.comp (continuous_const.mul (piece_ct k T L y)))
  apply Eq.trans (b := sample (fun v => ∑ z ∈ s, ∑ y ∈ t, f z y v))
  · refine sample_same fun v hv => ?_
    rw [hs v hv,ht v hv,map_sum,sum_mul]
    exact sum_congr rfl fun z _ => mul_sum ..
  rw [sample_sum s (fun z v => ∑ y ∈ t, f z y v)
    (fun z _ => (continuous_finsetSum _ fun y _ => hc z y).continuousOn)]
  refine sum_congr rfl fun z _ => ?_
  rw [sample_sum t (f z) fun y _ => (hc z y).continuousOn]
  exact sum_congr rfl fun y _ => sample_entry ..
end Twist
end
end PartPairExpand

section PartTail
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

lemma entry_price (h : Many.Hall S b T l) (p : Pulse b L) (d : Decay b) (x : X K)
    (hd : 4 ≤ distAt j k) {z y : ℂ} (hz : z ∈ tile j 1) (hy : y ∈ tile k 1) :
    ‖entry S x T L j k z y‖ ≤ (mult S x z:ℝ)*(mult S x y:ℝ) *
      (tariff j k ^ 3 * b.w (-179998)) := by
  have he := apart_price d p h.fund.toRich hd hz hy
  have hk : ‖kernel L z y‖ ≤ tariff j k ^ 3 * b.w (-179998) := by
    rw [tariff,inv_pow,le_inv_mul_iff₀ (by have := dist_nn j k;positivity),mul_comm]
    exact he
  simp only [entry,norm_mul,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (side_le ..)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (side_le ..)).trans hk)

lemma tail_pair (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) (d : Decay b) (x : X K) (hd : 4 ≤ distAt j k) :
    ‖localPair S T L j k x‖ ≤ wall S j x * wall S k x *
      (tariff j k ^ 3 * b.w (-179998)) := by
  let r := roster S j 1 x
  let s := roster S k 1 x
  let C := tariff j k ^ 3 * b.w (-179998)
  have hp : 0 ≤ C := mul_nonneg (pow_nonneg (tariff_pos ..).le _) (b.nn _)
  rw [expand_pair S x (s := r) (t := s)
    (fun v hv => wave_read (h.bench hj) x h.large (p.high hv))
    (fun v hv => wave_read (h.bench hk) x h.large (p.high hv))]
  have hm : ‖∑ z ∈ r, ∑ y ∈ s, entry S x T L j k z y‖ ≤
      ∑ z ∈ r, ∑ y ∈ s, (mult S x z:ℝ)*(mult S x y:ℝ) * C := by
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun z hz => (norm_sum_le ..).trans (sum_le_sum fun y hy => ?_)
    exact entry_price h p d x hd ((roster_mem (h.bench hj) x (by norm_num)).mp hz).1
      ((roster_mem (h.bench hk) x (by norm_num)).mp hy).1
  apply hm.trans
  simp_rw [← sum_mul,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (roster_mass (h.bench hj) x) (roster_mass (h.bench hk) x)
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) (norm_nonneg _)) hp
end Twist
end
end PartTail

section PartMeanTail
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

lemma far_decay (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) (d : Decay b) (hd : 4 ≤ distAt j k) :
    ‖meanPair S T L j k‖ ≤ tariff j k * (tariff j k ^ 2 * b.w (-179994)) := by
  rw [(avg_pair h hj hk p).1,ev]
  have hw := wall_price h hj hk
  have ht := tariff_pos j k
  apply (norm_integral_le_of_norm_le
    (hw.int.mul_const (tariff j k ^ 3 * b.w (-179998)))
    (Filter.Eventually.of_forall fun x => tail_pair h hj hk p d x hd)).trans
  rw [integral_mul_const]
  apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hw.mean)
    (mul_nonneg (pow_nonneg ht.le 3) (b.nn (-179998)))).trans_eq
  rw [mul_left_comm (b.w 4),b.prod,show (4:ℤ)+ -179998 = -179994 by decide,
    show (3:ℕ) = 2+1 by decide,pow_succ',mul_assoc]

lemma far_tail (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) (d : Decay b) (hd : 4 ≤ distAt j k) :
    ‖meanPair S T L j k‖ ≤ tariff j k * b.w (-179994) := by
  have hu : tariff j k ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (far_decay h hj hk p d hd).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (b.nn _) (pow_le_one₀ (tariff_pos ..).le hu)) (tariff_pos ..).le)

lemma remote (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) (d : Decay b) (hd : b.w 280000 ≤ distAt j k) :
    ‖meanPair S T L j k‖ ≤ tariff j k * b.w (-739994) := by
  have he : 4 ≤ distAt j k := (h.fund.num (by norm_num)).trans ((b.le (by decide)).trans hd)
  have ht : tariff j k ≤ b.w (-280000) := by
    rw [tariff,← b.inv]
    exact (inv_le_inv₀ (by linarith) (b.p _)).mpr (by linarith)
  have hu := pow_le_pow_left₀ (tariff_pos ..).le ht 2
  rw [b.pow] at hu
  exact (far_decay h hj hk p d he).trans (mul_le_mul_of_nonneg_left
    (b.mul_le hu le_rfl (b.nn _) (by decide)) (tariff_pos ..).le)
end Twist
end
end PartMeanTail

section PartMeanScore
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable {R : Ruler b} {x : X K} {y : X K × Trio}

lemma present_average (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    (∫ x, present S T L j x ∂law K) =
      (∑ k ∈ neighbors T j, (meanPair S T L j k).re) - (meanDiag S T L j).re := by
  have hi (k) (hk : k ∈ neighbors T j) :
      Integrable (fun x => (localPair S T L j k x).re) (law K) :=
    (avg_pair h hj (way hk).1 p).2.re
  have hd : Integrable (fun x => (localDiag S T L j x).re) (law K) := (avg_diag h hj p).2.re
  unfold present
  rw [integral_sub (integrable_finsetSum _ hi) hd,integral_finsetSum _ hi]
  congr 1
  · exact sum_congr rfl fun k hk => by
      rw [(avg_pair h hj (way hk).1 p).1,ev]
      exact integral_re (avg_pair h hj (way hk).1 p).2
  rw [(avg_diag h hj p).1,ev]
  exact integral_re (avg_diag h hj p).2

lemma score_local (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) :
    |scoreAt S T R.L j - (∫ x, present S T R.L j x ∂law K)| ≤ b.w (-179989) := by
  let s := (indices T).filter fun k => ¬ distAt j k < 4
  have ht : ‖∑ k ∈ s, meanPair S T R.L j k‖ ≤ b.w ((-179994:ℤ)+5) :=
    tariff_sum (f := fun k => meanPair S T R.L j k) (s := s) h hj (filter_subset _ _) (a := -179994) (fun k hk =>
      far_tail h hj (mem_filter.mp hk).1 R.pulse R.decay (le_of_not_gt (mem_filter.mp hk).2))
  have he : (∑ k ∈ neighbors T j, meanPair S T R.L j k) +
      (∑ k ∈ s, meanPair S T R.L j k) = ∑ k ∈ indices T, meanPair S T R.L j k :=
    sum_filter_add_sum_filter_not .. 
  rw [scoreAt,present_average h hj R.pulse,← he,Complex.sub_re,Complex.add_re,
    Complex.re_sum (neighbors T j),sub_sub_sub_cancel_right,add_sub_cancel_left]
  norm_num only [show (-179994:ℤ)+5 = -179989 by decide] at ht
  exact (Complex.abs_re_le_norm _).trans ht
end Twist
end
end PartMeanScore

section PartYield
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable {R : Ruler b} {x : X K} {y : X K × Trio}

lemma score_pred (h : Many.Hall S b T l) (hj : j ∈ indices T) (hs : Spot S b j a)
    (R : Ruler b) :
    |scoreAt S T R.L j - (∫ p, samplePred S T j R p ∂skyLaw K)| ≤ b.w (-174084) := by
  have hm := (present_mom h hj R).pull (measurePreserving_fst (μ := law K) (ν := noise))
  have hu := gather_mom S T j R
  have hd := (hm.sub hu).weak (b.add (k := 59003) (by decide) (by decide))
  have hh := loss_mean hs R
  have hx := (good_loss h hj hs R).extract hd hh.1 (loss_nn S j R) (fun _ hx => hx)
  have hi : Integrable (fun p : X K × Trio => present S T R.L j p.1) (skyLaw K) := hm.int
  simp only [Function.comp_apply] at hx
  rw [integral_sub hi hu.int,skyLaw,integral_fun_fst,probReal_univ,one_smul] at hx
  exact (abs_sub_le ..).trans (b.add_le (score_local h hj R)
    (hx.trans (b.add_le hh.2 le_rfl (k := -174085) (by decide) (by decide))) (by decide) (by decide))
end Twist
end
end PartYield

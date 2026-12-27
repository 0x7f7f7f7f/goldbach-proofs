import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z15Multiplicity
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z24ShapeErr
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z21Predict

section PartTransitSample
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped ComplexConjugate
lemma side_cast (j : ℤ) (T : ℝ) (z : ℂ) :
    side j T z = (spotSide j T z:ℂ) := by simp [side,localBell,wideBell,spotSide,wide]

lemma relay (T L : ℝ) (j k : ℤ) (z y : ℂ) :
    (sample (fun v => piece j T (L*v) z * conj (piece k T (L*v) y))).re =
      spotSide j T z * spotSide k T y * (kernel L z y).re := by
  simp_rw [split_piece]
  rw [sample_const,side_cast,side_cast,← Complex.ofReal_mul,Complex.re_ofReal_mul,kernel]

lemma pair_read (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ neighbors T j)
    (p : Pulse b L) (x : X K) :
    (localPair S T L j k x).re = ∑ i ∈ tickets S j x, ∑ d ∈ tickets S j x,
      spotSide j T i.1 * spotSide k T d.1 * (kernel L i.1 d.1).re := by
  let O := tickets S j x
  let H (i d : Occ) (v : ℝ) := piece j T (L*v) i.1 * conj (piece k T (L*v) d.1)
  have hc (i d) : Continuous (H i d) := (piece_ct j T L i.1).mul
    (continuous_star.comp (piece_ct k T L d.1))
  have he : localPair S T L j k x = sample (fun v => ∑ i ∈ O, ∑ d ∈ O, H i d v) := by
    refine sample_same fun v hv => ?_
    rw [Many.Spec.cellWave,Many.Spec.cellWave,
      transit h hj (home hj) x ((weigh_piece _ h.large (p.high hv)).support.trans Set.inter_subset_left),
      transit h hj hk x ((weigh_piece _ h.large (p.high hv)).support.trans Set.inter_subset_left),
      map_sum,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum ..
  rw [he,sample_sum O (fun i v => ∑ d ∈ O, H i d v)
    (fun i _ => (continuous_finsetSum _ fun d _ => hc i d).continuousOn),Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sample_sum O (H i) fun d _ => (hc i d).continuousOn,Complex.re_sum]
  exact sum_congr rfl fun d _ => relay ..
end Twist
end
end PartTransitSample

section PartTransitDiag
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped ComplexConjugate

lemma same_spot (hT : 1 ≤ T) (j : ℤ) (z : ℂ) :
    spotSide j T z*mixed j T z = spotSide j T z*wide T z := by
  by_cases hh : spotSide j T z=0
  · rw [hh,zero_mul,zero_mul]
  rw [mixed_wide hT ((spot_on hh).le.trans (by norm_num))]

lemma diag_split (j : ℤ) (T L : ℝ) (z : ℂ) (v : ℝ) :
    diag j T (L*v) z = ((spotSide j T z*wide T z:ℝ):ℂ) *
      sky (L*z.im) (L*z.im) (L*(z.re-z.re)) v := by
  rw [Osc.diag,sky,spotSide,wide,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc _ (tone _ _) _,phase_split,
    mul_right_comm L v z.im]
  ring

lemma diag_read (h : Many.Hall S b T l) (hj : j ∈ indices T) {R : Ruler b} (x : X K) :
    (localDiag S T R.L j x).re = ∑ i ∈ tickets S j x, R.item j T i.1 i.1 := by
  let H (i : Occ) (v : ℝ) := diag j T (R.L*v) i.1
  have he : localDiag S T R.L j x = sample (fun v => ∑ i ∈ tickets S j x, H i v) :=
    sample_same fun v hv => transit h hj (home hj) x
      ((weigh_diag j h.large (R.pulse.high hv)).support.trans Set.inter_subset_left)
  rw [he,sample_sum (tickets S j x) H (fun i _ => (diag_ct j T R.L i.1).continuousOn),Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [H,diag_split]
  rw [sample_const,Complex.re_ofReal_mul,Ruler.item,same_spot h.large,kernel]
end Twist
end
end PartTransitDiag

section PartPresent
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped Classical
def present (S : Many.Spec K) (T L : ℝ) (j : ℤ) (x : X K) :=
  (∑ k ∈ neighbors T j, (localPair S T L j k x).re) - (localDiag S T L j x).re

lemma pair_all (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) (x : X K) :
    (∑ k ∈ neighbors T j, (localPair S T R.L j k x).re) =
      ∑ p ∈ tickets S j x ×ˢ tickets S j x, R.entryAt j T p := by
  rw [sum_congr rfl (fun k hk => pair_read h hj hk R.pulse x),sum_product,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Ruler.entryAt,Ruler.item,mixed]
  simp [mul_sum,sum_mul]

lemma present_eq (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) (x : X K) :
    present S T R.L j x = R.actual j T (tickets S j x) := by
  rw [present,pair_all h hj R x,diag_read h hj x,
    ← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
  exact add_sub_cancel_left _ _

lemma cash (h : Many.Hall S b T l) (hj : j ∈ indices T) (x : X K) :
    Ruler.funds j T (tickets S j x) ≤ crowd S T j x ^ 2 :=
  (Ruler.funds_le ..).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => purse_nn ..)
    (crowd_bound h hj x) _)
end Twist
end
end PartPresent

section PartNodes
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

variable {n : ℤ} {r : ℝ}
def nodes (R : Ruler b) := indices (2/R.q)
def point (R : Ruler b) (j n : ℤ) : ℝ := j+R.q*n
lemma nodes_bound (hn : n ∈ R.nodes) : |(n:ℝ)| ≤ 2/R.q + 4 := indices_bound hn
lemma point_bound (hn : n ∈ R.nodes) (j : ℤ) : |R.point j n-j| ≤ 21/10 := by
  rw [point,add_sub_cancel_left,abs_mul,abs_of_pos R.qp]
  apply (mul_le_mul_of_nonneg_left (nodes_bound hn) R.qp.le).trans
  rw [mul_add,mul_div_cancel₀ _ R.qp.ne']
  linarith [R.step_to (show (40:ℝ) ≤ 10^80 by norm_num)]

lemma nodes_num (R : Ruler b) : (R.nodes.card:ℝ) ≤ b.w 59001 := by
  have hp := R.qp
  have he := card_diam (s := R.nodes) (M := 2*(2/R.q+4)) (by positivity)
    (fun i hi j hj => by linarith [abs_sub (i:ℝ) j,nodes_bound hi,nodes_bound hj])
  apply he.trans
  have hu := b.ge (show (0:ℤ) ≤ 59000 by decide)
  rw [div_eq_mul_inv,R.step,b.inv,neg_neg]
  apply le_trans (b := 13*b.w 59000)
  · linarith
  exact b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)

lemma point_sum (R : Ruler b) (h : |w-j| ≤ 2) :
    (∑ n ∈ R.nodes, bell ((w-R.point j n)/R.q)) = 1 := by
  have he : |(w-j)/R.q| ≤ 2/R.q+2 := by
    rw [abs_div,abs_of_pos R.qp]
    linarith [div_le_div_of_nonneg_right h R.qp.le]
  rw [← partition he]
  exact sum_congr rfl fun n _ => congrArg _ (by
    unfold point;field_simp [R.qp.ne'];ring)

lemma point_exists (R : Ruler b) (h : |w-j| ≤ 2) :
    ∃ n ∈ R.nodes, |w-R.point j n| ≤ R.q := by
  by_contra! hn
  have he := R.point_sum h
  rw [sum_eq_zero (fun n h' => bell_off (by
    rw [abs_div,abs_of_pos R.qp,le_div_iff₀ R.qp,one_mul]
    exact (hn n h').le))] at he
  exact zero_ne_one he
end Twist.Ruler
end
end PartNodes

section PartBellMass
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma bell_mass : (∫ t, bell t) = 1 := by
  have he : (∫ t, bell t) = ∫ t in Icc (-1:ℝ) 1, bell t := by
    apply Eq.symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => bell_off ?_
    exact le_of_not_ge (fun h => ht (abs_le.mp h))
  have hi (a b : ℝ) := bell_smooth.continuous.intervalIntegrable (μ := volume) a b
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _)]
  have hh : (∫ t in (-1:ℝ)..0, bell t) = ∫ t in (0:ℝ)..1, bell (t-1) := by
    rw [intervalIntegral.integral_comp_sub_right];norm_num
  rw [hh,add_comm,← intervalIntegral.integral_add (hi ..)
    ((show Continuous (fun t : ℝ => bell (t-1)) from
      bell_smooth.continuous.comp (continuous_id'.sub continuous_const)).intervalIntegrable _ _)]
  have hf : (∫ t in (0:ℝ)..1, (1:ℝ)) = 1 := by norm_num
  refine Eq.trans ?_ hf
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact bell_shift ht.1 ht.2

lemma affine_int (f : ℝ → ℝ) (a d : ℝ) :
    (∫ x, f (a+d*x)) = |d⁻¹| * ∫ x, f x := by
  rw [Measure.integral_comp_mul_left (fun x => f (a+x)) d,integral_add_left_eq_self,smul_eq_mul]
end Twist
end
end PartBellMass

section PartBandIntegral
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

lemma band_int :
    (∫ t, R.band t) = (R.L^2)⁻¹ * totalSign (R.L*R.q) := by
  let f := (Set.Icc (-((R.L*R.q)^2)) ((R.L*R.q)^2)).indicator signAt
  have he : R.band = fun t => f (R.L^2*t) := by
    funext t
    have h : R.L^2*t ∈ Set.Icc (-((R.L*R.q)^2)) ((R.L*R.q)^2) ↔
        t ∈ Set.Icc (-(R.q^2)) (R.q^2) := by
      rw [Set.mem_Icc,Set.mem_Icc,mul_pow,← mul_neg,
        mul_le_mul_iff_right₀ (pow_pos R.Lp 2),mul_le_mul_iff_right₀ (pow_pos R.Lp 2)]
    unfold band f
    simp only [Set.indicator,h]
  rw [he,Measure.integral_comp_mul_left f,abs_of_pos (inv_pos.mpr (pow_pos R.Lp 2)),smul_eq_mul]
  unfold f
  rw [integral_indicator measurableSet_Icc];rfl

lemma discr_int (B C : ℝ) :
    (∫ A, R.band (discr (A,B,C))) = (|C|/2) * ((R.L^2)⁻¹ * totalSign (R.L*R.q)) := by
  have he (A : ℝ) : discr (A,B,C) = (-B/C)^2+(-2/C)*A := by
    simp only [discr,axis];ring
  simp_rw [he]
  rw [affine_int,R.band_int,inv_div,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma axis_int (C : ℝ) :
    (∫ B, bell (axis (0,B,C)/R.q)) = |C| * R.q := by
  have he (B : ℝ) : axis (0,B,C)/R.q = 0+(-1/C/R.q)*B := by simp only [axis];ring
  simp_rw [he]
  rw [affine_int,bell_mass,mul_one,inv_div,div_div_eq_mul_div,div_neg,div_one,abs_neg,abs_mul,
    abs_of_pos R.qp,mul_comm]
end Twist.Ruler
end
end PartBandIntegral

section PartPredictMass
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

lemma test : Test R.pred :=
  bounded_test R.pred_meas zero_le_two R.pred_le (fun _ h => (R.active h).box)
lemma mass : (∫ z, |R.pred z|) ≤ b.w (-176399) := by
  refine (bounded_mass (mul_nonneg (sq_nonneg _) R.Mp.le) (mul_nonneg R.qp.le R.Mp.le)
    R.Mp.le zero_le_two R.pred_le (fun _ h => (R.active h).box)).trans ?_
  rw [show 2*(8*(R.q^2*R.M)*(R.q*R.M)*R.M) = 16*(R.q^3*R.M^3) by ring,
    R.step,R.bound,b.pow,b.pow,b.prod]
  exact b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)

def ridge (a C : ℝ) := dens a (0,0,C)

lemma ridge_le (a C : ℝ) : ‖ridge a C‖ ≤ 1000 := dens_le _ _
lemma ridge_ct (a : ℝ) : Continuous (ridge a) := by unfold ridge dens triD pdf corr;fun_prop
lemma ridge_weight (a : ℝ) : Integrable (fun z => ridge a z.2.2 * R.pred z) :=
  R.test.weight (by have h := ridge_ct a;fun_prop) (fun z => ridge_le ..)

lemma ridge_close (h : R.pred z ≠ 0) (a : ℝ) :
    |dens a z-ridge a z.2.2| ≤ b.w (-58799) := by
  have he := parcel_mem.mp (R.active h).box
  have hh : ‖z-(0,0,z.2.2)‖ ≤ R.q*R.M := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,Real.norm_eq_abs,
      max_le_iff]
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one R.qp.le R.q1
      (by decide : (2:ℕ) ≠ 0)) R.Mp.le),he.2.1,mul_nonneg R.qp.le R.Mp.le⟩
  refine (dens_lip a z (0,0,z.2.2)).trans ?_
  rw [R.step,R.bound,b.prod] at hh
  exact b.mul_le (R.rich.num (by norm_num)) hh (norm_nonneg _) (by decide)
end Twist.Ruler
end
end PartPredictMass

section PartRidgeClose
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def ridgeBill (a : ℝ) := ∫ z, ridge a z.2.2 * R.pred z

lemma ridge_bill (a : ℝ) :
    |billAt R.pred a - R.ridgeBill a| ≤ b.w (-235198) := by
  rw [billAt,ridgeBill,← integral_sub (R.test.weight (dens_meas a) (dens_le _))
    (R.ridge_weight a),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (R.test.int.abs.const_mul (b.w (-58799)))
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases h : R.pred z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (R.ridge_close h a) (abs_nonneg _)
  rw [integral_const_mul]
  exact b.mul_le le_rfl R.mass (integral_nonneg fun _ => abs_nonneg _) (by decide)

lemma local_bill (hr : Many.Ready S.g b) (hp : 0 < S.amp j) (c : ℝ) :
    |(∫ p, R.pred (localJet S b j c R.s p) ∂skyLaw K) -
      (∫ x, billAt R.pred (S.bias b j x) ∂law K)| ≤ b.w (-396396) := by
  refine (localJet_price hr hp R.weather R.blur c R.test).trans ?_
  exact b.mul_le le_rfl R.mass (integral_nonneg fun _ => abs_nonneg _) (by decide)
end Twist.Ruler
end
end PartRidgeClose

section PartPredIntegral
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def pay := (R.L^2)⁻¹ * totalSign (R.L*R.q)

lemma pred_A (B C : ℝ) :
    (∫ A, R.pred (A,B,C)) =
      (2*R.lock C*bell (axis (0,B,C)/R.q))*(|C|/2*R.pay) := by
  change (∫ A, 2*R.lock C*bell (axis (0,B,C)/R.q)*R.band (discr (A,B,C))) = _
  rw [integral_const_mul,R.discr_int];rfl

lemma pred_B (C : ℝ) :
    (∫ B : ℝ, ∫ A : ℝ, R.pred (A,B,C)) = R.q*R.pay*(R.lock C*C^2) := by
  simp_rw [R.pred_A]
  rw [integral_mul_const,integral_const_mul,R.axis_int]
  conv_rhs => rw [← sq_abs C]
  ring

lemma bill_as (a : ℝ) :
    R.ridgeBill a = R.q*R.pay * ∫ C : ℝ, ridge a C*(R.lock C*C^2) := by
  rw [ridgeBill,← rev_eq (R.ridge_weight a),revRows]
  simp_rw [integral_const_mul (μ := (volume : Measure ℝ)),R.pred_B]
  simp_rw [mul_left_comm (ridge _ _) (R.q*R.pay)]
  rw [integral_const_mul]

lemma pay_price : b.w (-120001) ≤ R.pay ∧ R.pay ≤ b.w (-119999) := by
  rw [pay,R.LL,b.inv]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left R.good.lower (b.nn _))
    have he := R.rich.num (show (64:ℝ) ≤ 10^80 by norm_num)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
    exact b.mul_le le_rfl he (by norm_num) (by decide)
  exact b.mul_le le_rfl (R.good.upper.trans (R.rich.num (by norm_num)))
    ((by norm_num : (0:ℝ)≤1/64).trans R.good.lower) (by decide)
end Twist.Ruler
end
end PartPredIntegral

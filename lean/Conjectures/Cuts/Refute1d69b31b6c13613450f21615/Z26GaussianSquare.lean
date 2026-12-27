import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z16Fog
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z25TransitSample
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z06Profile

section PartGaussianSquare
noncomputable section
namespace Twist
open Osc MeasureTheory ProbabilityTheory
open PrimeRows (X coord)

def bend (a g : ℝ) := a/3 + sC*g
lemma bend_ct (a : ℝ) : Continuous (bend a) := by unfold bend;fun_prop
lemma gau_square : (∫ g, g^2 ∂gau) = 2 := by
  have hh := variance_fun_id_gaussianReal (μ := 0) (v := 2)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hh
  simpa [gau,integral_id_gaussianReal] using hh
lemma gau_int1 : Integrable (fun g => g) gau :=
  integrable_norm_iff (by fun_prop) |>.mp (by simpa using gau_mom 1)
lemma gau_int2 : Integrable (fun g => g^2) gau := by
  simpa [Real.norm_eq_abs,sq_abs] using gau_mom 2

lemma bend_square (a : ℝ) :
    Integrable (fun g => (bend a g)^2) gau ∧
      (∫ g, (bend a g)^2 ∂gau) = 4/45+a^2/9 := by
  have he (g : ℝ) : bend a g ^ 2 = (a/3)^2 + (2*(a/3)*sC)*g + sC^2*g^2 := by
    unfold bend;ring
  have hi : Integrable (fun g => (a/3)^2 + (2*(a/3)*sC)*g) gau := (integrable_const ((a/3)^2)).add (gau_int1.const_mul (2*(a/3)*sC))
  have hj := gau_int2.const_mul (sC^2)
  simp_rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_add (integrable_const _) (gau_int1.const_mul _),
    integral_const_mul,integral_const_mul,gau_square]
  have hz : (∫ g, g ∂gau) = 0 := integral_id_gaussianReal
  rw [hz,integral_const,probReal_univ,one_smul,sC_sq];ring

lemma bend_small {a : ℝ} (h : |a| ≤ 1) (g : ℝ) : |bend a g| ≤ 1+‖g‖ := by
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),abs_mul,abs_of_pos sC_pos]
  exact add_le_add (by linarith) (mul_le_of_le_one_left (abs_nonneg _)
    (by nlinarith [sC_sq,sC_pos] : sC ≤ 1))
end Twist
end
end PartGaussianSquare

section PartRidgeForm
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def rootD := (kG/sA)*(kG/sB)
lemma rootD_pos : 0 < rootD :=
  mul_pos (div_pos kG_pos sA_pos) (div_pos kG_pos sB_pos)
lemma rootD_le : rootD ≤ 100 := by
  have ha := (div_le_div_of_nonneg_right kG_le sA_pos.le).trans ((one_div _).trans_le sA_inv)
  have hb := (div_le_div_of_nonneg_right kG_le sB_pos.le).trans ((one_div _).trans_le sB_inv)
  exact (mul_le_mul ha hb (div_pos kG_pos sB_pos).le (by norm_num)).trans (by norm_num)

lemma ridge_form (a C : ℝ) :
    ridge a C = rootD * Real.exp (-(a^2/2)) * pdf sC (C-a/3) := by
  have he : ((0-a)/(2*sA))^2 = a^2/2 := by
    rw [div_pow,mul_pow,sA_sq,zero_sub,neg_sq];ring
  change pdf sA (0-a) * (pdf sB (0-0) * pdf sC (C-corr a 0)) = _
  rw [pdf,he,pdf,sub_zero,zero_div,zero_pow (by decide : 2 ≠ 0),neg_zero,Real.exp_zero,
    corr,zero_sub,neg_neg,rootD]
  ring

def cropped (a : ℝ) := ∫ g, R.lock (bend a g) * (bend a g)^2 ∂gau
lemma ridge_as (a : ℝ) :
    (∫ C : ℝ, ridge a C*(R.lock C*C^2)) = rootD*Real.exp (-(a^2/2))*R.cropped a := by
  unfold cropped bend
  rw [change1 sC_pos (a/3) (fun C => R.lock C*C^2),← integral_const_mul]
  simp only [ridge_form,mul_assoc]
end Twist.Ruler
end
end PartRidgeForm

section PartCropLoss
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def gauLarge (g : ℝ) := (1+‖g‖)^402
lemma gauLarge_int : Integrable gauLarge gau := norm_mom _ zero_le_one 402 (gau_mom 402)
lemma gauLarge_nn (g : ℝ) : 0 ≤ gauLarge g := by unfold gauLarge;positivity

structure Stocks (b : Base) : Prop where
  gauFee : (∫ g, gauLarge g ∂gau) ≤ b.w 1
  basis : b.w (-1) ≤ rootD

lemma lock_int (a : ℝ) :
    Integrable (fun g => R.lock (bend a g) * (bend a g)^2) gau :=
  (bend_square a).1.bdd_mul (R.lock_meas.comp (bend_ct a).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => R.lock_le (bend a g))

lemma crop_point {a : ℝ} (h : |a| ≤ 1) (g : ℝ) :
    |R.lock (bend a g)*(bend a g)^2 - (bend a g)^2| ≤ (R.M^400)⁻¹*gauLarge g := by
  have hp := R.Mp
  by_cases he : bend a g = 0
  · simp only [he,lock,ne_eq,not_true_eq_false,false_and,ite_false,zero_mul,zero_pow (by decide : 2 ≠ 0),
      sub_zero,abs_zero]
    exact mul_nonneg (by positivity) (gauLarge_nn g)
  rw [lock]
  split
  · rw [one_mul,sub_self,abs_zero];exact mul_nonneg (by positivity) (gauLarge_nn g)
  next hn =>
    have hm := (not_le.mp (fun ht => hn ⟨he,ht⟩)).le
    rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _),le_inv_mul_iff₀ (by positivity : 0 < R.M^400)]
    have hh := bend_small h g
    have ht := mul_le_mul (pow_le_pow_left₀ hp.le (hm.trans hh) 400)
      (pow_le_pow_left₀ (abs_nonneg _) hh 2) (by positivity) (by positivity)
    rw [sq_abs,← pow_add] at ht
    exact ht
end Twist.Ruler
end
end PartCropLoss

section PartVary
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def shiftW (a : ℝ) := 4/45 + a^2/9
def leadW (a : ℝ) := 4/45 + a^2/15

lemma lead_taylor (a : ℝ) :
    |Real.exp (-(a^2/2))*shiftW a - leadW a| ≤ a^4 := by
  let y := Real.exp (-(a^2/2))
  have he : y*shiftW a - leadW a = (4/45)*(y-1+a^2/2)+(a^2/9)*(y-1) := by
    unfold shiftW leadW;ring
  obtain ⟨hu,hv⟩ := heat_small (by positivity : 0 ≤ a^2/2)
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/45),abs_of_nonneg (by positivity : 0 ≤ a^2/9)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4/45))
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a^2/9))).trans (by nlinarith [sq_nonneg (a^2)])

lemma shift_big {a : ℝ} (ha : 1 ≤ |a|) : shiftW a ≤ a^4 := by
  have ht := one_le_pow₀ ha (n := 2)
  rw [sq_abs] at ht
  unfold shiftW
  nlinarith [sq_nonneg (a^2-1)]
end Twist
end
end PartVary

section PartCropBill
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

variable {a : ℝ}
lemma crop_small (h : Stocks b) (ha : |a| ≤ 1) :
    |R.cropped a-shiftW a| ≤ b.w (-79999) := by
  rw [cropped,shiftW,← (bend_square a).2,
    ← integral_sub (R.lock_int a) (bend_square a).1,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (gauLarge_int.const_mul ((R.M^400)⁻¹))
    (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact R.crop_point ha g
  rw [integral_const_mul,R.bound,b.pow,b.inv]
  exact b.mul_le le_rfl h.gauFee (integral_nonneg gauLarge_nn) (by decide)

lemma crop_big (ha : 1 ≤ |a|) :
    |R.cropped a-shiftW a| ≤ a^4 := by
  rw [cropped,shiftW,← (bend_square a).2,
    ← integral_sub (R.lock_int a) (bend_square a).1,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (bend_square a).1
    (Filter.Eventually.of_forall fun g => ?_)).trans ((bend_square a).2.trans_le (shift_big ha))
  rw [Real.norm_eq_abs,lock]
  split
  · rw [one_mul,sub_self,abs_zero];exact sq_nonneg _
  rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]

lemma crop_price (h : Stocks b) (a : ℝ) :
    |Real.exp (-(a^2/2))*R.cropped a - leadW a| ≤ b.w (-79999)+2*a^4 := by
  have ht : |R.cropped a-shiftW a| ≤ b.w (-79999)+a^4 := by
    rcases le_total |a| 1 with he|he
    · exact (R.crop_small h he).trans (le_add_of_nonneg_right (by positivity))
    exact (R.crop_big he).trans (le_add_of_nonneg_left (b.nn _))
  refine (abs_sub_le _ _ _).trans ((add_le_add (show _ ≤ b.w (-79999)+a^4 from ?_) (lead_taylor a)).trans ?_)
  · rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans ht
  linarith
end Twist.Ruler
end
end PartCropBill

section PartModelFee
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def fee := R.q*R.pay*rootD

lemma pay_pos : 0 < R.pay := (b.p _).trans_le R.pay_price.1
lemma fee_pos : 0 < R.fee := mul_pos (mul_pos R.qp R.pay_pos) rootD_pos
lemma fee_upper : R.fee ≤ b.w (-178998) := by
  rw [fee,R.step]
  exact b.mul_le (b.mul_le le_rfl R.pay_price.2 R.pay_pos.le (k := -178999) (by decide))
    (rootD_le.trans (R.rich.num (by norm_num))) rootD_pos.le (by decide)
lemma fee_lower (h : Stocks b) : b.w (-179002) ≤ R.fee := by
  refine le_trans ?_ (mul_le_mul (mul_le_mul R.step.ge R.pay_price.1 (b.nn _) R.qp.le)
    h.basis (b.nn _) (mul_pos R.qp R.pay_pos).le)
  rw [b.prod,b.prod];exact b.le (by decide)

lemma bill_lead (h : Stocks b) (a : ℝ) :
    |billAt R.pred a - R.fee*leadW a| ≤ b.w (-235197) + b.w (-178997)*a^4 := by
  have he : R.ridgeBill a = R.fee*(Real.exp (-(a^2/2))*R.cropped a) := by
    rw [R.bill_as,R.ridge_as,fee];ring
  have hh : |R.ridgeBill a-R.fee*leadW a| ≤ b.w (-258997)+b.w (-178997)*a^4 := by
    rw [he,← mul_sub,abs_mul,abs_of_pos R.fee_pos]
    apply (mul_le_mul_of_nonneg_left (R.crop_price h a) R.fee_pos.le).trans
    rw [mul_add,← mul_assoc]
    exact add_le_add (b.mul_le R.fee_upper le_rfl (b.nn _) (by decide))
      (mul_le_mul_of_nonneg_right (b.mul_le R.fee_upper b.w2 zero_le_two (by decide)) (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add (R.ridge_bill _) hh).trans (by
    rw [← add_assoc];exact add_le_add_left (b.add (by decide) (by decide)) _))
end Twist.Ruler
end
end PartModelFee

section PartGrip
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def grip := ∑ n ∈ R.nodes, bell (R.q*n)
lemma grip_floor : b.w 58999 ≤ R.grip := by
  let u := 1/(2*R.q)
  have hq := R.qp
  have hh (i : ℤ) (hi : i ∈ cluster 0 u) : |(i:ℝ)| ≤ u := by
    simpa using cluster_mem hi
  have hi : cluster 0 u ⊆ R.nodes := by
    intro i hi
    have hu : u ≤ 2/R.q := by unfold u;field_simp;norm_num
    have hl := abs_le.mp ((hh i hi).trans hu)
    have hc := Int.le_ceil (2/R.q+2)
    refine mem_Icc.mpr ⟨?_,?_⟩ <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith
  unfold grip
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => bell_nonneg _))
  have hb (i : ℤ) (hi : i ∈ cluster 0 u) : 1/625 ≤ bell (R.q*i) := by
    apply bell_floor
    rw [abs_mul,abs_of_pos hq]
    apply (mul_le_mul_of_nonneg_left (hh i hi) hq.le).trans
    unfold u;field_simp;norm_num
  refine le_trans ?_ (sum_le_sum hb)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (cluster_size 0 u) (by norm_num : (0:ℝ) ≤ 1/625))
  have ht : 2000*b.w 58999 ≤ b.w 59000 := b.mul_le (R.rich.num (by norm_num))
    le_rfl (b.nn _) (by decide)
  have he : u = b.w 59000 / 2 := by
    unfold u;rw [one_div,mul_inv,R.step,b.inv,neg_neg];ring
  rw [he]
  linarith [b.ge (show (0:ℤ) ≤ 58999 by decide)]

def price := R.grip * R.fee / 15
lemma price_floor (h : Stocks b) : b.w (-120004) ≤ R.price := by
  rw [price,le_div_iff₀ (by norm_num)]
  apply le_trans _ (mul_le_mul R.grip_floor (R.fee_lower h) (b.nn _) ((b.nn _).trans R.grip_floor))
  rw [b.prod]
  exact b.mul_le le_rfl (R.rich.num (by norm_num)) (by norm_num) (by decide)
end Twist.Ruler
end
end PartGrip

section PartScope
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

open scoped ComplexConjugate
structure Scope (O : Finset Occ) (f : ℂ → ℂ) (j : ℤ) : Prop where
  mem : ∀ i, i ∈ O ↔ i.1 ∈ tile j 4 ∧ HasOcc f i
  pos : ∀ z ∈ tile j 4, f z = 0 → 0 < analyticOrderNatAt f z
  sym : ∀ z ∈ tile j 4, f z = 0 → f (conj z) = 0

lemma Scope.has (h : Scope O f j) (hi : i ∈ O) : HasOcc f i := ((h.mem i).mp hi).2
lemma Scope.pair (h : Scope O f j) (hp : p ∈ O.offDiag) : Double f p.1.1 p.2.1 :=
  (h.has (mem_offDiag.mp hp).1).double (h.has (mem_offDiag.mp hp).2.1) (mem_offDiag.mp hp).2.2
lemma Scope.flip (h : Scope O f j) (hi : i ∈ O) :
    HasOcc f (conj i.1, 0) := by
  have he := (h.mem i).mp hi
  have hh : conj i.1 ∈ tile j 4 := by simpa [tile] using he.1
  exact h.pos _ hh (h.sym _ he.1 he.2.zero)

lemma near_inside (hz : R.near w z) (hw : |w-j| ≤ 21/10) : z ∈ tile j 4 := by
  have hy := (Complex.abs_im_le_norm _).trans (near_small hz)
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hy
  exact ⟨by linarith [abs_sub_le z.re w j,near_re hz,R.sep_q],by linarith [R.sep_q]⟩

lemma near_flip (hz : R.near w z) : R.near w (conj z) := by
  have he : conj z - w = conj (z-(w:ℂ)) := by simp
  rwa [near,he,Complex.norm_conj]
end Twist.Ruler
end
end PartScope

import Conjectures.TriangleLogSaving.Am15.Z22Normalize

section PartGreedy
noncomputable section
namespace Twist
open Finset Filter Topology

/-- The residual is kept integral by rescaling by powers of two. -/
def mark (r : ℤ) : ℤ := if 0 ≤ r then -1 else 1
def trail (a r : ℤ) : ℕ → ℤ
  | 0 => r
  | n+1 => 2*trail a r n + mark (trail a r n)*(a+2*(n+1:ℕ))
def flag (a r : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else mark (trail a r (n-1))

lemma mark_abs (r : ℤ) : |mark r|=1 := by unfold mark; split <;> norm_num
lemma trail_bound {a r : ℤ} (ha : 0 ≤ a) (hr : |r| ≤ a) (n : ℕ) :
    |trail a r n| ≤ a+2*n := by
  induction n with
  | zero => simpa [trail]
  | succ n ih =>
    rw [trail,abs_le];rw [abs_le] at ih;unfold mark;split <;> push_cast <;> omega

def coeff (a r : ℤ) (n : ℕ) : ℝ :=
  (if n = 0 then (r:ℝ) else mark (trail a r (n-1))*(a+2*(n:ℝ))) * (1/2:ℝ)^n

lemma trail_sum (a r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n+1), coeff a r k = trail a r n * (1/2:ℝ)^n := by
  induction n with
  | zero => simp [trail,coeff]
  | succ n ih =>
    rw [sum_range_succ,ih,trail,coeff,if_neg (by omega),Nat.add_sub_cancel,pow_succ];push_cast;ring

lemma first_sum {a r : ℤ} (ha : 0 ≤ a) (hr : |r| ≤ a) :
    HasSum (coeff a r) 0 := by
  have ht := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (a:ℝ)
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left 2
  have hn : Summable (fun n : ℕ => ((a:ℝ)+2*n)*(1/2:ℝ)^n) := by
    simpa only [add_mul,mul_assoc,pow_one] using ht.add hs
  have he : Summable (coeff a r) := by
    refine Summable.of_norm_bounded hn (fun n => ?_)
    rw [coeff,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    split
    · subst n;simpa using (show |(r:ℝ)| ≤ a by exact_mod_cast hr)
    rw [abs_mul,← Int.cast_abs,mark_abs,Int.cast_one,one_mul,abs_of_nonneg (by positivity)]
  rw [he.hasSum_iff]
  refine tendsto_nhds_unique (he.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def,trail_sum]
  refine squeeze_zero_norm (fun n => ?_) hn.tendsto_atTop_zero
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast trail_bound ha hr n) (by positivity)
end Twist
end
end PartGreedy

section PartSeries
noncomputable section
namespace Twist
open Finset Filter Topology

def signed (a r : ℤ) (n : ℕ) := (flag a r n:ℝ) * (1/2:ℝ)^n
def mass (a r : ℤ) := ∑' n, signed a r n
def ledger (a r : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => 2*ledger a r n + mark (trail a r n)

lemma signed_norm (a r : ℤ) (n : ℕ) : ‖signed a r n‖ = (1/2:ℝ)^n := by
  have hf : |flag a r n|=1 := by unfold flag;split;norm_num;exact mark_abs _
  rw [signed,Real.norm_eq_abs,abs_mul,← Int.cast_abs,hf,Int.cast_one,one_mul,abs_of_nonneg (by positivity)]

lemma signed_sum (a r : ℤ) : HasSum (signed a r) (mass a r) :=
  (Summable.of_norm_bounded (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (fun i => (signed_norm a r i).le)).hasSum

lemma ledger_eq (a r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n+1), signed a r k = ledger a r n * (1/2:ℝ)^n := by
  induction n with
  | zero => simp [ledger,signed,flag]
  | succ n ih =>
    rw [sum_range_succ,ih,ledger,signed,flag,if_neg (by omega),Nat.add_sub_cancel,pow_succ];push_cast;ring

lemma mass_gap (a r : ℤ) (n : ℕ) :
    |mass a r-ledger a r n*(1/2:ℝ)^n| ≤ (1/2:ℝ)^n := by
  rw [← ledger_eq,← Real.norm_eq_abs, ← (signed_sum a r).tsum_eq,
    ← (signed_sum a r).summable.sum_add_tsum_nat_add (n+1),add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (((summable_nat_add_iff _).mpr
    (signed_sum a r).summable).norm)).trans
  simp_rw [signed_norm, pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num),pow_succ]
  exact le_of_eq (by ring)
end Twist
end
end PartSeries

section PartMass
noncomputable section
namespace Twist
open Many

def oddWt := decay 2*(3/2 - mass 5 (-5)/4)
def evenWt := mass 6 6 / 8

lemma decay_sq : decay 2 ^ 2 = 1/2 := by
  unfold decay; rw [inv_pow,Real.sq_sqrt (by norm_num)];norm_num
lemma decay_bound : 707/1000 ≤ decay 2 ∧ decay 2 ≤ 708/1000 := by
  constructor <;> nlinarith [decay_sq,decay_nn 2]

lemma odd_bound : 76/100 < oddWt ∧ oddWt < 77/100 := by
  have h := mass_gap 5 (-5) 7
  rw [show ledger 5 (-5) 7 = 215 by decide,abs_le] at h
  unfold oddWt;norm_num at h
  constructor <;> nlinarith [decay_bound.1,decay_bound.2]

lemma even_bound : 35/1000 < evenWt ∧ evenWt < 40/1000 := by
  have h := mass_gap 6 6 7
  rw [show ledger 6 6 7 = 39 by decide,abs_le] at h
  unfold evenWt;norm_num at h
  constructor <;> linarith

lemma first_signed {a r : ℤ} (ha : 0 ≤ a) (hr : |r| ≤ a) :
    HasSum (fun n : ℕ => signed a r n * (a+2*(n:ℝ))) ((a:ℝ)-r) := by
  have hh := (first_sum ha hr).add (hasSum_ite_eq (0:ℕ) ((a:ℝ)-r))
  rw [zero_add] at hh
  refine hh.congr_fun fun n => ?_
  by_cases hn : n=0
  · subst n;simp [signed,coeff,flag]
    <;> ring
  simp [signed,coeff,flag,hn,Ne.symm hn];ring
end Twist
end
end PartMass

section PartTriangle
noncomputable section
namespace Twist
open Complex

structure Angles where
  B : ℂ
  C : ℂ
  bn : ‖B‖ = 1
  cn : ‖C‖ = 1
  reB : B.re ≠ 0
  imB : B.im ≠ 0
  close : 3/4 + B * oddWt + C * evenWt = 0

lemma triangle : Nonempty Angles := by
  obtain ⟨hl,hu⟩ := odd_bound
  obtain ⟨hs,ht⟩ := even_bound
  have hp : 0 < oddWt := by linarith
  have hq : 0 < evenWt := by linarith
  let v := (evenWt^2-oddWt^2-(3/4:ℝ)^2)/(3/2*oddWt)
  have hv : -1 < v ∧ v < 0 := by
    unfold v;rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  have hj : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  let B : ℂ := ⟨v, Real.sqrt (1-v^2)⟩
  have bn : ‖B‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← normSq_eq_norm_sq,normSq_apply]
    simp only [B,← sq];rw [Real.sq_sqrt hj.le];ring
  have h : ‖3/4+B*oddWt‖ = evenWt := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hq.le,← normSq_eq_norm_sq,normSq_apply]
    have he : v*(3/2*oddWt) = evenWt^2 - oddWt^2 - (3/4:ℝ)^2 := div_mul_cancel₀ _ (by positivity)
    norm_num [B]
    nlinarith [congrArg (fun t => t * oddWt ^ 2) (Real.sq_sqrt hj.le)]
  refine ⟨B,-(3/4+B*oddWt)/evenWt,bn,?_,hv.2.ne,(Real.sqrt_pos.mpr hj).ne',?_⟩
  · rw [norm_div,norm_neg,h,norm_real,Real.norm_eq_abs,abs_of_pos hq,div_self hq.ne']
  rw [div_mul_cancel₀ _ (ofReal_ne_zero.mpr hq.ne'),add_neg_cancel]
end Twist
end
end PartTriangle

section PartSeed
noncomputable section
namespace Twist.Angles
open Many Complex
variable (A : Angles)

def unit : ℕ → ℂ
  | 0 => 1
  | 1 => A.B
  | 2 => -1
  | 3 => A.B
  | 4 => 1
  | n+5 => if n % 2=0 then -A.B * flag 5 (-5) (n/2) else A.C * flag 6 6 (n/2)

lemma unit_norm (n : ℕ) : ‖A.unit n‖ = 1 := by
  have hf (a r : ℤ) (n : ℕ) : ‖(flag a r n:ℂ)‖ = 1 := by
    rw [norm_intCast,← Int.cast_abs]
    unfold flag; split;norm_num;rw [mark_abs,Int.cast_one]
  match n with
  | 0 | 1 | 2 | 3 | 4 => simp [unit,A.bn]
  | n+5 => rw [unit];split <;> simp only [norm_mul,A.bn,A.cn,hf,norm_neg,mul_one]

def z (n : ℕ) := A.unit n * ((decay 2:ℂ)^n)

lemma z_norm (n : ℕ) : ‖A.z n‖ = decay 2 ^ n := by
  rw [z,norm_mul,A.unit_norm,one_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg (decay_nn _)]

lemma root_sq : (decay 2:ℂ)^2=1/2 := by rw [← ofReal_pow,decay_sq];push_cast;rfl

lemma z_odd (n : ℕ) :
    A.z (2*n+5) = -A.B*(decay 2:ℂ)/4 * signed 5 (-5) n := by
  rw [z,unit,if_pos (by omega),show 2*n/2=n by omega,pow_add,pow_mul,root_sq,
    show (decay 2:ℂ)^5 = ((decay 2:ℂ)^2)^2*(decay 2:ℂ) by ring,root_sq,signed]
  push_cast;ring

lemma z_even (n : ℕ) :
    A.z (2*n+1+5) = A.C/8 * signed 6 6 n := by
  rw [z,unit,if_neg (by omega),show (2*n+1)/2=n by omega,
    show 2*n+1+5=2*n+6 by omega,pow_add,pow_mul,root_sq,
    show (decay 2:ℂ)^6 = ((decay 2:ℂ)^2)^3 by ring,root_sq,signed]
  push_cast;ring
end Twist.Angles
end
end PartSeed

section PartBalance
noncomputable section
namespace Twist.Angles
open Many Complex Finset
variable (A : Angles)

lemma cube : (decay 2:ℂ)^3 = (decay 2:ℂ)/2 := by
  rw [pow_succ,root_sq];ring

lemma fourth : (decay 2:ℂ)^4 = 1/4 := by
  rw [pow_succ,cube];linear_combination (1/2:ℂ) * root_sq

lemma balance : HasSum A.z 0 := by
  have he : HasSum (fun n => A.z (2*n+5)) (-A.B*(decay 2:ℂ)/4 * mass 5 (-5)) := by
    simp_rw [z_odd];exact (hasSum_ofReal.mpr (signed_sum ..)).mul_left _
  have ho : HasSum (fun n => A.z (2*n+1+5)) (A.C/8 * mass 6 6) := by
    simp_rw [z_even];exact (hasSum_ofReal.mpr (signed_sum ..)).mul_left _
  have h := (hasSum_nat_add_iff (f := A.z) 5).mp (he.even_add_odd ho)
  convert h using 1
  have hh := A.close
  norm_num [sum_range_succ,z,unit,fourth,cube,root_sq,oddWt,evenWt] at hh ⊢
  linear_combination -hh

lemma moment : HasSum (fun n : ℕ => A.z n * n) 0 := by
  have he : HasSum (fun n : ℕ => A.z (2*n+5)*(↑(2*n+5:ℕ):ℂ))
      (-A.B*(decay 2:ℂ)/4 * ((5:ℤ)-(-5:ℤ):ℝ)) := by
    refine ((hasSum_ofReal.mpr (first_signed (a := 5) (r := -5) (by decide)
      (by decide))).mul_left (-A.B*(decay 2:ℂ)/4)).congr_fun fun n => ?_
    rw [z_odd];push_cast;ring
  have ho : HasSum (fun n : ℕ => A.z (2*n+1+5)*(↑(2*n+1+5:ℕ):ℂ))
      (A.C/8 * ((6:ℤ)-(6:ℤ):ℝ)) := by
    refine ((hasSum_ofReal.mpr (first_signed (a := 6) (r := 6) (by decide)
      (by decide))).mul_left (A.C/8)).congr_fun fun n => ?_
    rw [z_even];push_cast;ring
  have h := (hasSum_nat_add_iff (f := fun n => A.z n * n) 5).mp (he.even_add_odd ho)
  convert h using 1
  norm_num [sum_range_succ,z,unit,fourth,cube,root_sq];ring
end Twist.Angles
end
end PartBalance

import Conjectures.Goldbach.RoughShiftExceptionalSet.Part032
import Mathlib.Analysis.Fourier.AddCircle
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part034
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006

/-! 阻尼序列保留零次项。限制在 d 的倍数上的级数可以逐项求和。 -/

namespace ExceptionalSetResearch.RoughShift
open AddCircle Finset Real
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def freq (w : ℕ → ℂ) (t : AddCircle (1:ℝ)) : ℂ :=
  ∑' n : ℕ, w n * fourier (n : ℤ) t

def decay (X n : ℕ) : ℝ := exp (-(n:ℝ)/X)

def periodic (X d n : ℕ) : ℂ := if d ∣ n then (decay X n:ℂ) else 0

theorem decay_sum {X : ℕ} (hx : 0 < X) : Summable (decay X) := by
  have h := (Real.summable_exp_nat_mul_iff.mpr
    (neg_lt_zero.mpr (inv_pos.mpr (Nat.cast_pos.mpr hx : 0 < (X:ℝ)))))
  unfold decay
  simpa only [mul_neg,div_eq_mul_inv,neg_mul] using h

theorem periodic_sum {X : ℕ} (hx : 0 < X) (d : ℕ) :
    Summable (fun n => ‖periodic X d n‖) := by
  apply (decay_sum hx).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  unfold periodic decay
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  · simp [Real.exp_nonneg]

theorem fourier_sum {w : ℕ → ℂ} (hw : Summable (fun n => ‖w n‖))
    (t : AddCircle (1:ℝ)) :
    Summable (fun n : ℕ => w n * fourier (n : ℤ) t) := by
  apply Summable.of_norm
  simpa using hw

theorem damp_lt {X d : ℕ} (hx : 0 < X) (hd : 0 < d) (t : ℝ) :
    ‖damp X d t‖ < 1 := by
  rw [damp,Complex.norm_exp,Real.exp_lt_one_iff]
  simp only [neg_mul,Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,pole_re,neg_lt_zero]
  positivity

theorem periodic_freq {X d : ℕ} (hx : 0 < X) (hd : 0 < d) (t : ℝ) :
    freq (periodic X d) (t : AddCircle (1:ℝ)) = geometric X d t := by
  let f := fun n : ℕ => periodic X d n * fourier (n:ℤ) (t : AddCircle (1:ℝ))
  have hi : Function.Injective (fun k : ℕ => d*k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have hs : Function.support f ⊆ Set.range (fun k : ℕ => d*k) := by
    intro n hn
    have hdv : d ∣ n := by
      by_contra hdv
      exact hn (by simp [f,periodic,hdv])
    obtain ⟨k,hk⟩ := hdv
    exact ⟨k,hk.symm⟩
  change (∑' n, f n) = _
  rw [← hi.tsum_eq hs,geometric,← tsum_geometric_of_norm_lt_one (damp_lt hx hd t)]
  apply tsum_congr
  intro k
  dsimp only [f]
  rw [periodic,ite_eq_left (dvd_mul_right _ _),decay,fourier_coe_apply,Complex.ofReal_exp,
    ← Complex.exp_add,damp,← Complex.exp_nat_mul]
  congr 1
  push_cast
  simp only [div_eq_mul_inv,inv_one,mul_one,pole,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

end
end ExceptionalSetResearch.RoughShift

/-! 交换有限除数和与绝对收敛的傅里叶级数。 -/

namespace ExceptionalSetResearch.RoughShift
open AddCircle Finset Real
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def rSeq (X D n : ℕ) : ℂ := ((rModel D n * decay X n : ℝ) : ℂ)

theorem rSeq_decomp (X D : ℕ) :
    rSeq X D = fun n => ∑ S ∈ rIndex D, ∑ T ∈ S.powerset,
      (rWeight S T:ℂ) * periodic X (den T) n := by
  funext n
  unfold rSeq rModel rEval
  simp only [Finset.sum_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  by_cases h : den T ∣ n <;> simp [periodic,h]

theorem finite_norm {ι : Type*} {f : ι → ℕ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Summable (fun n => ‖f i n‖)) :
    Summable (fun n => ‖∑ i ∈ s, f i n‖) :=
  (summable_sum h).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)

theorem finite_freq {ι : Type*} {f : ι → ℕ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Summable (fun n => ‖f i n‖)) (t : AddCircle (1:ℝ)) :
    freq (fun n => ∑ i ∈ s, f i n) t = ∑ i ∈ s, freq (f i) t := by
  simp only [freq,Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun i hi => fourier_sum (h i hi) t)

theorem periodic_scaled {X : ℕ} (hx : 0 < X) (S T : Finset ℕ) :
    Summable (fun n => ‖(rWeight S T:ℂ) * periodic X (den T) n‖) := by
  simpa only [norm_mul] using (periodic_sum hx (den T)).mul_left ‖(rWeight S T:ℂ)‖

theorem rSeq_sum {X : ℕ} (hx : 0 < X) (D : ℕ) :
    Summable (fun n => ‖rSeq X D n‖) := by
  rw [rSeq_decomp]
  exact finite_norm fun S _ => finite_norm fun T _ => periodic_scaled hx S T

theorem rSeq_freq {X : ℕ} (hx : 0 < X) (D : ℕ) (t : ℝ) :
    freq (rSeq X D) (t : AddCircle (1:ℝ)) = spectrum X D t := by
  rw [rSeq_decomp,spectrum,finite_freq (fun S _ => finite_norm
    (fun T _ => periodic_scaled hx S T))]
  refine sum_congr rfl fun S hs => ?_
  rw [finite_freq (fun T _ => periodic_scaled hx S T)]
  refine sum_congr rfl fun T ht => ?_
  have hp := (rDen_bounds hs ht).1
  rw [← periodic_freq hx hp]
  simp only [freq,mul_assoc,tsum_mul_left]

end
end ExceptionalSetResearch.RoughShift

/-! 任意频率的差值估计。所需上游输入分别是有理逼近、主弧估计和可和性。 -/

namespace ExceptionalSetResearch.RoughShift
open AddCircle Finset Real
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Filter ArithmeticFunction

def mSeq (X n : ℕ) : ℂ := ((vonMangoldt n * decay X n:ℝ):ℂ)

def diffSeq (X n : ℕ) : ℂ := mSeq X n - rSeq X (depth X) n

def ArcInput : Prop := ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 256 ≤ X →
  ∀ t : AddCircle (1:ℝ), ∃ a b : ℕ, ∃ β : ℝ, Arc X a b β ∧
    t = ((β+(a:ℝ)/b:ℝ):AddCircle (1:ℝ)) ∧
    ‖freq (mSeq X) t - (mode b:ℂ)/pole X β‖ ≤ C * root4 X ^ 3 * ell X

def SummableInput : Prop := ∀ X : ℕ, 1 ≤ X → Summable (fun n => ‖mSeq X n‖)

def UniformInput : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  Summable (fun n => ‖diffSeq X n‖) ∧
  ∀ t : AddCircle (1:ℝ), ‖freq (diffSeq X) t‖ ≤ C * root4 X ^ 3 * ell X

theorem diffSeq_sum (h : SummableInput) {X : ℕ} (hx : 1 ≤ X) :
    Summable (fun n => ‖diffSeq X n‖) :=
  ((h X hx).add (rSeq_sum hx _)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_sub_le _ _)

theorem diffSeq_freq (h : SummableInput) {X : ℕ} (hx : 1 ≤ X) (t : ℝ) :
    freq (diffSeq X) (t:AddCircle (1:ℝ)) =
      freq (mSeq X) (t:AddCircle (1:ℝ)) - spectrum X (depth X) t := by
  rw [← rSeq_freq hx]
  simp only [freq,diffSeq,sub_mul]
  exact (fourier_sum (h X hx) _).tsum_sub (fourier_sum (rSeq_sum hx _) _)

theorem uniform_input (hφ : RatioInput) (hs : SummableInput) (ha : ArcInput) :
    UniformInput := by
  obtain ⟨C,hc,h⟩ := ha
  refine ⟨C+10,by positivity,?_⟩
  filter_upwards [root4_tendsto.eventually (eventually_ge_atTop (2*(1+4*π))),
    eventually_ge_atTop 256] with X hr hx
  have hx' : 1 ≤ X := by omega
  refine ⟨diffSeq_sum hs hx',?_⟩
  intro t
  obtain ⟨a,b,β,harc,rfl,he⟩ := h X hx t
  rw [diffSeq_freq hs hx']
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((mode b:ℂ)/pole X β) _).trans
  rw [norm_sub_rev ((mode b:ℂ)/pole X β)]
  apply (add_le_add he (spectrum_approx hφ hx' harc hr)).trans
  exact le_of_eq (by ring)

end
end ExceptionalSetResearch.RoughShift

/-! 用一个截断的素数序列做卷积。截断前缀包含右端点 U。 -/

namespace ExceptionalSetResearch.RoughShift
open AddCircle Finset Real
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open ArithmeticFunction

def convolution (u v : ℕ → ℂ) (N : ℕ) :=
  ∑ k ∈ range (N+1), u k * v (N-k)

def cut (X U k : ℕ) := if k ≤ U then mSeq X k else 0

def BesselInput : Prop :=
  ∀ {u v : ℕ → ℂ}, Summable (fun n => ‖u n‖) → Summable (fun n => ‖v n‖) →
  ∀ A : ℝ, (∀ t : AddCircle (1:ℝ), ‖freq v t‖ ≤ A) →
  ∀ E : Finset ℕ, ∑ n ∈ E, ‖convolution u v n‖^2 ≤ A^2 * ∑' n, ‖u n‖^2

theorem frequency_product {u v : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖))
    (hv : Summable (fun n => ‖v n‖)) (t : AddCircle (1:ℝ)) :
    freq u t * freq v t = freq (convolution u v) t := by
  have ha : Summable (fun n : ℕ => ‖u n * fourier (n:ℤ) t‖) := by simpa using hu
  have hb : Summable (fun n : ℕ => ‖v n * fourier (n:ℤ) t‖) := by simpa using hv
  unfold freq
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb]
  apply tsum_congr
  intro n
  rw [convolution,sum_mul]
  apply sum_congr rfl
  intro k hk
  have h : (k:ℤ)+(↑(n-k):ℤ) = n := by have := mem_range.mp hk; omega
  rw [← h,fourier_add]
  ring

theorem cut_sum (hs : SummableInput) {X : ℕ} (hx : 1 ≤ X) (U : ℕ) :
    Summable (fun n => ‖cut X U n‖) := by
  apply (hs X hx).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  unfold cut
  split_ifs <;> simp

theorem decay_le (X k : ℕ) : decay X k ≤ 1 := by
  rw [decay,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

def energyCoeff : ℝ := Real.log 4 + 4

theorem energyCoeff_pos : 0 < energyCoeff := by
  unfold energyCoeff
  linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

theorem psi_bound (X : ℕ) : ∑ n ∈ range (X+1), vonMangoldt n ≤ energyCoeff * X := by
  have he : range (X+1) = insert 0 (Ioc 0 X) := by ext; simp
  rw [he,sum_insert (by simp),ArithmeticFunction.map_zero,zero_add]
  simpa only [energyCoeff,Chebyshev.psi,Nat.floor_natCast] using
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) X)

/-- 保留一份芒戈尔特权求和，只对另一份逐点使用对数上界。 -/
theorem cut_bound {X U : ℕ} (hx : 1 ≤ X) (hu : U ≤ X) :
    (∑' n, ‖cut X U n‖^2) ≤ energyCoeff * X * ell X := by
  rw [tsum_eq_sum (s := range (X+1)) (by
    intro k hk
    simp only [mem_range] at hk
    simp [cut,show ¬ k ≤ U by omega])]
  have he : 0 ≤ ell X := zero_le_one.trans (ell_one hx)
  apply le_trans (b := ∑ k ∈ range (X+1), vonMangoldt k * ell X)
  · refine sum_le_sum fun k hk => ?_
    have hk' : k ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hp := vonMangoldt_nonneg (n := k)
    have hl : vonMangoldt k ≤ ell X :=
      (lambda_log hx hk').trans (by unfold ell; linarith)
    unfold cut
    split_ifs
    · rw [mSeq,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hp (show 0 ≤ decay X k from (exp_pos _).le)),pow_two]
      have h := mul_le_of_le_one_right hp (decay_le X k)
      exact mul_le_mul h (h.trans hl) (mul_nonneg hp (show 0 ≤ decay X k from (exp_pos _).le)) hp
    · rw [norm_zero,zero_pow (by decide)]
      exact mul_nonneg hp he
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (psi_bound X) he

theorem decay_mul {N k : ℕ} (hk : k ≤ N) (X : ℕ) :
    decay X k * decay X (N-k) = decay X N := by
  rw [decay,decay,decay,← Real.exp_add,Nat.cast_sub hk]
  congr 1
  ring

theorem convolution_at {N U : ℕ} (hu : U ≤ N) (X : ℕ) :
    convolution (cut X U) (diffSeq X) N =
      ((decay X N * discrepancy (depth X) N U:ℝ):ℂ) := by
  have h : range (U+1) ⊆ range (N+1) := range_mono (by omega)
  rw [convolution,← sum_subset h (by
    intro k _ hk
    simp only [mem_range] at hk
    simp [cut,show ¬ k ≤ U by omega]),discrepancy,ite_eq_left hu,
    weightedPrefix,modelPrefix,← sum_sub_distrib,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [cut,ite_eq_left hk',diffSeq,rSeq,mSeq,mSeq,← decay_mul (hk'.trans hu)]
  push_cast
  ring

end
end ExceptionalSetResearch.RoughShift

/-! 前缀误差的二阶矩。截断点 U 可以随 X 取值，估计的常数与 U 无关。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real Finset
noncomputable section

theorem decay_lower {X N : ℕ} (hx : 1 ≤ X) (hn : N ≤ X) :
    1 ≤ exp 1 * decay X N := by
  rw [decay,← exp_add,Real.one_le_exp_iff]
  have h : (N:ℝ) ≤ X := by exact_mod_cast hn
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  rw [neg_div,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ hx',one_mul]
  exact h

theorem disc_sq {X N : ℕ} (hx : 1 ≤ X) (hn : N ≤ X) (U : ℕ) :
    discrepancy (depth X) N U ^ 2 ≤
      exp 1 ^ 2 * ‖convolution (cut X U) (diffSeq X) N‖ ^ 2 := by
  by_cases hu : U ≤ N
  · rw [convolution_at hu,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,← mul_assoc,
      ← mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (decay_lower hx hn))
  · rw [discrepancy,ite_eq_right hu,zero_pow (by decide)]
    positivity

theorem moment_input (hs : SummableInput) (hf : UniformInput) (hb : BesselInput) :
    MomentInput := by
  obtain ⟨C,hc,h⟩ := hf
  have hk := energyCoeff_pos
  refine ⟨energyCoeff * exp 1 ^ 2 * C^2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hX hx
  intro U hu
  have h₁ := hb (cut_sum hs hx U) hX.1 _ hX.2 (range (X+1))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (cut_bound hx hu) (sq_nonneg _))
  apply (sum_le_sum (s := range (X+1)) fun N hn =>
    disc_sq hx (Nat.lt_succ_iff.mp (mem_range.mp hn)) U).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq
  unfold excSize
  have h₃ : root4 X ^ 6 = sqrt X * (X:ℝ) := by
    rw [show 6 = 2+4 from rfl,pow_add,root4_sq,root4_pow]
  simp only [mul_pow,← pow_mul,show 3*2=6 from rfl,h₃]
  ring

end
end ExceptionalSetResearch.RoughShift

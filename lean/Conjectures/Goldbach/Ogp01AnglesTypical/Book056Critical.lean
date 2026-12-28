import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book053Residual
import Conjectures.Goldbach.Ogp01AnglesTypical.Book055Vector
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Critical.WSupport
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {neg : Bool} {W : Joint} {x t : ℝ} {c v b i d j m n : ℕ}
theorem support (h : part neg W x t (c,v) (b,i,d,j,m,n) ≠ 0) :
    b ∈ v.divisors ∧ i=c ∧ d ∈ (v/b).divisors ∧ j=v/b/d := by
  have he : key (b,i,d,j,m,n) = (c,v) := by
    by_contra hc
    exact h (by simp [part,hc])
  rw [part,ite_eq_left he] at h
  have hb : b ≠ 0 := fun hz => h (by simp [entry,amp,hz])
  have hd : d ≠ 0 := fun hz => h (by simp [entry,amp,hz])
  have hj : j ≠ 0 := fun hz => h (by simp [entry,hz])
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,mul_ne_zero hb (mul_ne_zero hd hj)⟩,
    rfl,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,mul_ne_zero hd hj⟩,rfl⟩
theorem tsum_eq_zero {α : Type} {f : α → ℂ} (h : ∀ a, f a = 0) : (∑' a, f a) = 0 := by
  simp only [h,tsum_zero]
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WPart
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def arg (t : ℝ) (c v : ℕ) := Real.log v + 2*Real.log c - t
variable {v b d : ℕ}
theorem product_eq (hb : b ∈ v.divisors) (hd : d ∈ (v/b).divisors) :
    b * (d * (v/b/d)) = v := by
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
theorem arg_eq (hb : b ∈ v.divisors) (hd : d ∈ (v/b).divisors) (c : ℕ) (t : ℝ) :
    levelArg t b c d (v/b/d) = arg t c v := by
  have hj := quotient_ne hd
  have hm : Real.log v = Real.log b + (Real.log d + Real.log (↑(v/b/d):ℝ)) := by
    have hu := (Nat.pos_of_mem_divisors hd).ne'
    have hu' := (Nat.pos_of_mem_divisors hb).ne'
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hu) (Nat.cast_ne_zero.mpr hj),
      ← Real.log_mul (Nat.cast_ne_zero.mpr hu') (mul_ne_zero (Nat.cast_ne_zero.mpr hu)
        (Nat.cast_ne_zero.mpr hj)),← Nat.cast_mul,← Nat.cast_mul,product_eq hb hd]
  rw [levelArg,arg,hm]
  ring
theorem part_eq (hb : b ∈ v.divisors) (hd : d ∈ (v/b).divisors) (c : ℕ) (neg : Bool)
    (W : Joint) (x t : ℝ) (p : Indices) :
    part neg W x t (c,v) (b,c,d,v/b/d,p) =
      (b:ℂ)⁻¹ * (c:ℂ)⁻¹ * ((d:ℂ)⁻¹ *
        matchRow neg (v/b/d) (score (W (arg t c v)) (lengthAt x b c) d) p) := by
  obtain ⟨m,n⟩ := p
  simp only [part,key,product_eq hb hd,ite_true,entry,quotient_ne hd,ne_eq,
    not_false_eq_true,true_and,matchRow,divides]
  split
  · rw [amp,cellAt,arg_eq hb hd,score,height]
    ring
  simp
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WTower
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def Admissible (W : Joint) := ∀ r : ℝ, Regular (W r)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WScales
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {a b v : ℕ}
theorem reverse_levels (v a b : ℕ) : v/b/a = v/a/b := by
  rw [Nat.div_div_eq_div_mul,mul_comm b a,Nat.div_div_eq_div_mul]
theorem dual_length (ha : a ∈ v.divisors) (hb : b ∈ (v/a).divisors)
    (c : ℕ) (x t : ℝ) :
    Voronoi.shift (v/a/b) (lengthAt x b c) - 3*arg t c v = lengthAt (3*t-x) a c := by
  have hx := (Nat.pos_of_mem_divisors ha).ne'
  have hy := (Nat.pos_of_mem_divisors hb).ne'
  have hz := quotient_ne hb
  have hm : Real.log v = Real.log a + (Real.log b + Real.log (↑(v/a/b):ℝ)) := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hy) (Nat.cast_ne_zero.mpr hz),
      ← Real.log_mul (Nat.cast_ne_zero.mpr hx) (mul_ne_zero (Nat.cast_ne_zero.mpr hy)
        (Nat.cast_ne_zero.mpr hz)),← Nat.cast_mul,← Nat.cast_mul,product_eq ha hb]
  rw [Voronoi.shift,lengthAt,arg,hm,lengthAt]
  ring
def average (a b c d : ℂ) := (a+b+c-d)/2
def Relates (W : Joint) (H : Bool → Joint) : Prop :=
  ∀ (neg : Bool) (r x : ℝ) (K : ℕ), K ≠ 0 → base^2 ∣ K →
    let z := Voronoi.shift K x - 3*r
    layer neg (W r) x K = average
      (layer neg (H false r) z K) (layer (!neg) (H false r) z K)
      (layer neg (H true r) z K) (layer (!neg) (H true r) z K)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WBeams
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def input (a t b u : ℝ) : Joint :=
  fun _ => beams (fun _ => 1) (fun _ => 1) a t b u
def output (a t b u : ℝ) (p : Bool) : Joint :=
  fun r => beams (transform (Voronoi.arch p)) (transform (Voronoi.arch p))
    (3*r-a) (-t) (3*r-b) (-u)
theorem layer_output (a t b u : ℝ) (p neg : Bool) (r x : ℝ) (K : ℕ) [NeZero K] :
    layer neg (output a t b u p r) (Voronoi.shift K x - 3*r) K =
      reflected p neg (x+a) t (x+b) u K := by
  have h := strip_transform (Voronoi.arch p) (Adjoint.params_bound data.k (!p))
  rw [output,layer_beams h h,reflected,Voronoi.shift,Voronoi.shift,Voronoi.shift,
    show 3*Real.log K-x-3*r+(3*r-a) = 3*Real.log K-(x+a) by ring,
    show 3*Real.log K-x-3*r+(3*r-b) = 3*Real.log K-(x+b) by ring]
theorem relates_beams (a t b u : ℝ) : Relates (input a t b u) (output a t b u) := by
  intro neg r x K hK hk₀
  have : NeZero K := ⟨hK⟩
  simp only [input,layer_beams one_strip one_strip,layer_output]
  exact both hk₀ neg (x+a) t (x+b) u
theorem layer_const (neg : Bool) (c : ℂ) (F : Face) (x : ℝ) (K : ℕ) :
    layer neg (fun a b => c * F a b) x K = c * layer neg F x K := by
  rw [layer,layer,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [cellSum,cellSum,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [score]
  ring
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WBounds
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic (tauD tauD_nn tauD_dvd)
theorem A_bound (d n : ℕ) :
    ‖A d n‖ ≤ tauD d ^ 3 * tauD n ^ 2 := by
  by_cases hd : d = 0
  · rw [Voronoi.symm,hd,A_zero,norm_zero]
    exact mul_nonneg (pow_nonneg (tauD_nn _) _) (sq_nonneg _)
  by_cases hn : n = 0
  · rw [hn,A_zero,norm_zero]
    exact mul_nonneg (pow_nonneg (tauD_nn _) _) (sq_nonneg _)
  rw [A,double,shared]
  apply (norm_sum_le _ _).trans
  trans ∑ _i ∈ (d.gcd n).divisors, tauD d^2 * tauD n^2
  · apply sum_le_sum
    intro i hi
    have hf (m : ℕ) (hm : m ≠ 0) (h : i ∣ m) :
        ‖Sym.coeff 2 (m/i)‖ ≤ tauD m^2 :=
      (Sym.coeff_bound _ _).trans (pow_le_pow_left₀ (tauD_nn _)
        (tauD_dvd hm (Nat.div_dvd_of_dvd h)) 2)
    have hi' := Nat.dvd_of_mem_divisors hi
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (Quartic.Select.mu_small _)).trans
      (mul_le_mul (hf d hd (hi'.trans (Nat.gcd_dvd_left _ _)))
        (hf n hn (hi'.trans (Nat.gcd_dvd_right _ _))) (norm_nonneg _) (sq_nonneg _))
  rw [sum_const,nsmul_eq_mul,pow_succ' (tauD d) 2,mul_assoc]
  exact mul_le_mul_of_nonneg_right (tauD_dvd hd (Nat.gcd_dvd_left _ _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
def Controlled (ε B : ℝ) := 1 ≤ B ∧ ∀ n : ℕ, tauD n ≤ B * Real.exp (ε * Real.log n)
theorem controlled {ε : ℝ} (he : 0 < ε) : ∃ B, Controlled ε B := by
  obtain ⟨B,hB,h⟩ := Quartic.div_price he
  refine ⟨B,hB,fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [tauD,Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau]; linarith
  rw [mul_comm ε,← Real.rpow_def_of_pos (by positivity)]
  exact h n
theorem Controlled.coeff_bound {ε B : ℝ} (h : Controlled ε B) (d n : ℕ) :
    ‖coeff d n‖ ≤ B^5 * Real.exp (3*ε*Real.log d + (2*ε-1/2)*Real.log n) := by
  rw [coeff,norm_mul]
  have hu : ‖active d n‖ ≤ ‖A d n‖ := by unfold active; split <;> simp
  have hb : 0 ≤ B := zero_le_one.trans h.1
  apply (mul_le_mul_of_nonneg_right ((hu.trans (A_bound d n)).trans
    (mul_le_mul (pow_le_pow_left₀ (tauD_nn _) (h.2 d) 3)
      (pow_le_pow_left₀ (tauD_nn _) (h.2 n) 2) (sq_nonneg _) (by positivity)))
      (norm_nonneg (raw n))).trans_eq
  rw [raw,norm_exp,div_ofNat_re,neg_re,ofReal_re,mul_pow,mul_pow,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,mul_mul_mul_comm,← mul_assoc,← pow_add, mul_assoc,← Real.exp_add,
    mul_assoc,← Real.exp_add]
  push_cast
  ring_nf
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WDecay
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def fade (a : ℝ) (n : ℕ) := Real.exp (-a * Real.log n)
theorem fade_nn (a : ℝ) (n : ℕ) : 0 ≤ fade a n := (Real.exp_pos _).le
theorem fade_sum {a : ℝ} (h : 1 < a) : Summable (fade a) := by
  rw [← summable_nat_add_iff 1]
  have hs := Real.summable_nat_rpow.mpr (show -a < -1 by linarith)
  refine ((summable_nat_add_iff 1).mpr hs).congr ?_
  intro n
  simp only [fade]
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
theorem inv_cost (n : ℕ) : ‖(n:ℂ)⁻¹‖ ≤ Real.exp (-Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  rw [norm_inv,norm_natCast,Real.exp_neg,Real.exp_log (by positivity)]
def ampCost (e : ℝ) (b c d m n : ℕ) :=
  -Real.log b - Real.log c + (6*e-1)*Real.log d + (2*e-1/2)*(Real.log m+Real.log n)
theorem Controlled.amp_cost {ε B : ℝ} (h : Controlled ε B) (b c d m n : ℕ) :
    ‖amp b c d m n‖ ≤ B^10 * Real.exp (ampCost ε b c d m n) := by
  have hb := zero_le_one.trans h.1
  simp only [amp,norm_mul,norm_conj]
  apply (mul_le_mul (mul_le_mul (mul_le_mul (inv_cost b) (inv_cost c)
    (norm_nonneg _) (by positivity)) (inv_cost d) (norm_nonneg _) (by positivity))
    (mul_le_mul (h.coeff_bound d m) (h.coeff_bound d n) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [mul_mul_mul_comm (B^5),← pow_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    mul_left_comm,← Real.exp_add,ampCost]
  ring_nf
def Price (W : Joint) (C : ℝ) :=
  0 ≤ C ∧ ∀ r s t : ℝ, ‖W r s t‖ ≤ C * Real.exp (s+t-2*r)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WMajor
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def basic := fade (5/4)
def major : Point → ℝ
  | (b,c,d,j,m,n) => basic b * (basic c * (basic d * (basic j * (basic m * basic n))))
theorem basic_nn : ∀ n, 0 ≤ basic n := fade_nn _
theorem major_nn (p : Point) : 0 ≤ major p := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  simp only [major,basic,fade]
  positivity
theorem basic_sum : Summable basic := fade_sum (a:=5/4) (by norm_num)
theorem attach {ι : Type} {g : ι → ℝ} (h : Summable g ∧ ∀ i, 0 ≤ g i) :
    (Summable fun p : ℕ × ι => basic p.1 * g p.2) ∧
      (∀ p : ℕ × ι, 0 ≤ basic p.1 * g p.2) :=
  ⟨basic_sum.mul_of_nonneg h.1 basic_nn h.2,fun p => mul_nonneg (basic_nn _) (h.2 _)⟩
theorem major_sum : Summable major := by
  have h₂ := attach (g:=basic) ⟨basic_sum,basic_nn⟩
  have h₆ := attach (attach (attach (attach h₂)))
  refine h₆.1.congr ?_
  rintro ⟨b,c,d,j,m,n⟩
  rfl
variable {B C : ℝ} {W : Joint}
theorem Price.majorise (h : Price W C) (hb : Controlled (1/16) B) (neg : Bool) (x t : ℝ)
    (p : Point) : ‖entry neg W x t p‖ ≤ B^10*C*Real.exp (2*x+2*t) * major p := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  have hc := h.1
  rw [entry]
  split
  next =>
    rw [norm_mul,cellAt]
    apply (mul_le_mul (hb.amp_cost b c d m n) (h.2 _ _ _) (norm_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm (B^10),mul_assoc (B^10*C),← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [major,basic,fade,← Real.exp_add,Real.exp_le_exp,ampCost,
      height,lengthAt,Nat.cast_pow,Real.log_pow,levelArg]
    push_cast
    linarith [Real.log_natCast_nonneg b,Real.log_natCast_nonneg c,Real.log_natCast_nonneg d,
      Real.log_natCast_nonneg j,Real.log_natCast_nonneg m,Real.log_natCast_nonneg n]
  rw [norm_zero]
  exact mul_nonneg (by positivity) (major_nn _)
theorem Price.summable (h : Price W C) (neg : Bool) (x t : ℝ) :
    Summable (entry neg W x t) := by
  obtain ⟨B,hb⟩ := controlled (show (0:ℝ)<1/16 by norm_num)
  exact (major_sum.mul_left _).of_norm_bounded (h.majorise hb neg x t)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WAdmissible
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Joint} {neg : Bool} {C : ℝ}
theorem score_from_entry (neg : Bool) (W : Joint) (x r : ℝ) {d : ℕ} (hd : 0 < d)
    (p : Indices) :
    score (W r) x d p = (d:ℂ) * entry neg W x (Real.log d-r) (1,1,d,1,p) := by
  obtain ⟨m,n⟩ := p
  have hn := Nat.cast_ne_zero (R:=ℂ) |>.mpr hd.ne'
  simp only [entry,one_ne_zero,ne_eq,not_false_eq_true,one_dvd,and_self,ite_true,
    amp,Nat.cast_one,inv_one,one_mul,cellAt,levelArg,Real.log_one,mul_zero,zero_add, add_zero,sub_sub_cancel,height,lengthAt,sub_zero,score]
  rw [← mul_assoc,mul_inv_cancel_left₀ hn]
def Valid (neg : Bool) (W : Joint) := ∀ x t, Summable (entry neg W x t)
theorem Valid.admissible (h : Valid neg W) : Admissible W := by
  intro r x d hd
  have hin : Function.Injective (fun p : Indices => ((1,1,d,1,p) : Point)) := by
    intro p q e
    exact congrArg (fun v : Point => v.2.2.2.2) e
  have hh := ((h x (Real.log d-r)).comp_injective hin).mul_left (d:ℂ)
  exact hh.congr fun p => (score_from_entry neg W x r hd p).symm
theorem Price.admissible (h : Price W C) : Admissible W :=
  Valid.admissible (h.summable false)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WFloor
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def count (x : ℝ) := ⌊Real.exp x⌋₊
theorem count_bound (x : ℝ) : (count x:ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos _).le
theorem count_error {η : ℝ} (h : 0 ≤ η) (h' : η ≤ 1) (x : ℝ) :
    |(count x:ℝ) - Real.exp x| ≤ Real.exp (η*x) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (count_bound x)),neg_sub]
  rcases le_total x 0 with hx|hx
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Real.exp_le_exp.mpr
      (by nlinarith))
  have he : Real.exp x < (count x:ℝ) + 1 := Nat.lt_floor_add_one _
  exact (show Real.exp x-(count x:ℝ) ≤ 1 by linarith).trans
    (Real.one_le_exp (mul_nonneg h hx))
def readAt (q : ℝ) (j : ℕ) (r : ℝ) : Prop := j ≠ 0 ∧ Real.log j - q ≤ r
theorem count_iff (q r : ℝ) (j : ℕ) :
    readAt q j r ↔ j ∈ Ioc 0 (count (q+r)) := by
  rw [readAt,mem_Ioc,Nat.pos_iff_ne_zero]
  by_cases hj : j=0
  · simp [hj]
  rw [and_iff_right hj,and_iff_right hj,count,Nat.le_floor_iff (Real.exp_pos _).le,
    ← Real.log_le_iff_le_exp (by positivity)]
  constructor <;> intro h <;> linarith
theorem count_sum {E : Type} [NormedAddCommGroup E] (v : E) (q r : ℝ) :
    HasSum (fun j => if readAt q j r then v else 0) (count (q+r) • v) := by
  have h : HasSum (fun j => if readAt q j r then v else 0)
      (∑ j ∈ Ioc 0 (count (q+r)), if readAt q j r then v else 0) := hasSum_sum_of_ne_finset_zero (s:=Ioc 0 (count (q+r)))
    (f:=fun j => if readAt q j r then v else 0) (fun j hj => ite_eq_right (mt (count_iff q r j).mp hj))
  have he : (∑ j ∈ Ioc 0 (count (q+r)), if readAt q j r then v else 0) = count (q+r) • v := by
    rw [sum_congr rfl (g:=fun _ => v) (fun j hj => ite_eq_left ((count_iff q r j).mpr hj)),
      sum_const,Nat.card_Ioc,Nat.sub_zero]
  exact he ▸ h
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WIntegral
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def tilted (a : ℝ) (g : ℝ → ℂ) := fun r : ℝ => Real.exp (a*r) * ‖g r‖
structure Tail (f g : ℝ → ℂ) : Prop where
  meas : Measurable g
  int : Integrable (tilted 1 g)
  repr : ∀ r, f r = ∫ s in Set.Ici r, g s
def readings (f : ℝ → ℂ) (q : ℝ) (j : ℕ) :=
  if j ≠ 0 then f (Real.log j-q) else 0
def staircase (g : ℝ → ℂ) (q : ℝ) (r : ℝ) := (count (q+r):ℂ)*g r
theorem measurable_count : Measurable count := by unfold count;fun_prop
variable {f g : ℝ → ℂ}
theorem Tail.count_int (h : Tail f g) (q : ℝ) :
    Integrable (fun r => (count (q+r):ℝ) * ‖g r‖) := by
  have hh := h.meas
  have hm := measurable_count
  refine (h.int.const_mul (Real.exp q)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
  filter_upwards with r
  rw [Real.norm_of_nonneg (by positivity),tilted,one_mul,← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (count_bound _) (norm_nonneg _)
theorem Tail.staircase_int (h : Tail f g) (q : ℝ) : Integrable (staircase g q) := by
  have hh := h.meas
  have hm := measurable_count
  exact (h.count_int q).mono' (by unfold staircase;apply Measurable.aestronglyMeasurable;fun_prop)
    (.of_forall fun r => by simp [staircase])
theorem Tail.counted (h : Tail f g) (q : ℝ) :
    HasSum (readings f q) (∫ r, staircase g q r) := by
  let F (j : ℕ) (r : ℝ) := if readAt q j r then g r else 0
  let G (j : ℕ) (r : ℝ) := if readAt q j r then ‖g r‖ else 0
  have eq (j : ℕ) : F j = if j ≠ 0 then (Set.Ici (Real.log j-q)).indicator g else 0 := by
    funext r
    by_cases h : j=0 <;> simp [F,readAt,h,Set.indicator]
  have fm (j : ℕ) : AEStronglyMeasurable (F j) volume := by
    rw [eq]
    split
    · exact h.meas.aestronglyMeasurable.indicator measurableSet_Ici
    exact aestronglyMeasurable_zero
  have gs (r : ℝ) : HasSum (fun j => G j r) ((count (q+r):ℝ)*‖g r‖) := by
    simpa only [nsmul_eq_mul] using count_sum ‖g r‖ q r
  have gi : Integrable (fun r => ∑' j, G j r) := by
    simpa only [(gs _).tsum_eq] using h.count_int q
  have fs (r : ℝ) : HasSum (fun j => F j r) (staircase g q r) := by
    simpa only [nsmul_eq_mul,staircase] using count_sum (g r) q r
  have hs := hasSum_integral_of_dominated_convergence G fm
    (fun j => .of_forall fun r => by simp only [F,G];split <;> simp)
    (.of_forall fun r => (gs r).summable) gi (.of_forall fs)
  refine hs.congr_fun fun j => ?_
  rw [eq,readings]
  split
  · rw [h.repr,integral_indicator measurableSet_Ici]
  simp
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WDiscrepancy
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def density (g : ℝ → ℂ) := ∫ s : ℝ, (Real.exp s : ℂ) * g s
variable {f g : ℝ → ℂ} {η : ℝ}
theorem Tail.weighted_int (h : Tail f g) :
    Integrable (fun s : ℝ => (Real.exp s : ℂ) * g s) := by
  have hh := h.meas
  refine h.int.mono' (by fun_prop) ?_
  filter_upwards with r
  simp [tilted,abs_of_pos]
theorem Tail.discrepancy (h : Tail f g) (he : 0 ≤ η) (he' : η ≤ 1)
    (hi : Integrable (tilted η g)) (q : ℝ) :
    ‖(∑' j, readings f q j) - (Real.exp q : ℂ) * density g‖ ≤
      Real.exp (η*q) * ∫ r, tilted η g r := by
  rw [(h.counted q).tsum_eq,density,← integral_const_mul,
    ← integral_sub (h.staircase_int q) (h.weighted_int.const_mul _),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun r => ?_)
  rw [staircase,← mul_assoc,← sub_mul,norm_mul,← ofReal_mul,← ofReal_natCast,
    ← ofReal_sub,norm_real,Real.norm_eq_abs,← Real.exp_add,tilted,← mul_assoc,
    ← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_right (count_error he he' _) (norm_nonneg _)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WDiagonal
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Ray := ℕ × ℕ × ℕ × ℕ
def embed : Ray × ℕ → Point
  | ((b,c,d,m),j) => (b,c,d,j,m,m)
theorem embed_inj : Function.Injective embed := by
  rintro ⟨⟨b,c,d,m⟩,j⟩ ⟨⟨b',c',d',m'⟩,j'⟩
  simp [embed]
  tauto
def factor : Ray → ℂ
  | (b,c,d,m) => amp b c d m m
def rayShift : Ray → ℝ
  | (b,c,d,m) => 3*(Real.log b+Real.log c)+2*Real.log d+Real.log m
def modShift : Ray → ℝ
  | (b,c,d,_) => Real.log b+2*Real.log c+Real.log d
def restriction (W : Joint) (z r : ℝ) := W r z z
def sampleLine (W : Joint) (x t : ℝ) (p : Ray) :=
  factor p * ∑' j, readings (restriction W (x-rayShift p)) (t-modShift p) j
theorem sample_entry (W : Joint) (x t : ℝ) (p : Ray) (j : ℕ) :
    diag false W x t (embed (p,j)) =
      factor p * readings (restriction W (x-rayShift p)) (t-modShift p) j := by
  obtain ⟨b,c,d,m⟩ := p
  simp only [embed,diag,gap_zero,and_true,factor,readings,rayShift,modShift]
  split
  · rw [cellAt,restriction,height,lengthAt,levelArg,Nat.cast_pow,Real.log_pow]
    push_cast
    ring_nf
  simp
theorem diagonal_sum {W : Joint} {x t : ℝ} (h : Summable (entry false W x t)) :
    HasSum (sampleLine W x t) (D false W x t) := by
  have hg := diag_sum h
  have he : HasSum (diag false W x t ∘ embed) (D false W x t) := by
    refine (embed_inj.hasSum_iff ?_).mpr hg.hasSum
    rintro ⟨b,c,d,j,m,n⟩ hn
    have hm : m ≠ n := by
      rintro rfl
      exact hn ⟨((b,c,d,m),j),rfl⟩
    simp [diag,gap_zero,hm]
  apply he.prod_fiberwise
  intro p
  simpa only [Function.comp_apply,sample_entry,tsum_mul_left,sampleLine] using
    (he.summable.prod_factor p).hasSum
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WRay
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def damp (θ : ℝ) (p : Ray) := ‖factor p‖ * Real.exp (-θ * rayShift p)
def damped (θ : ℝ) := ∑' p, damp θ p
theorem mod_nn (p : Ray) : 0 ≤ modShift p := by
  obtain ⟨b,c,d,m⟩ := p
  rw [modShift]
  linarith [Real.log_natCast_nonneg b,Real.log_natCast_nonneg c,Real.log_natCast_nonneg d]
theorem damp_nn (θ : ℝ) (p : Ray) : 0 ≤ damp θ p :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
theorem damped_nn (θ : ℝ) : 0 ≤ damped θ := tsum_nonneg (damp_nn θ)
theorem damp_sum {θ : ℝ} (ht : 0 < θ) : Summable (damp θ) := by
  obtain ⟨B,hb⟩ := controlled (show 0 < θ/16 by positivity)
  have h := fade_sum (show 1 < 1+θ/2 by linarith)
  have h₂ := h.mul_of_nonneg h (fade_nn _) (fade_nn _)
  have h₃ := h.mul_of_nonneg h₂ (fade_nn _) (fun p => mul_nonneg (fade_nn _ _) (fade_nn _ _))
  have h₄ := h.mul_of_nonneg h₃ (fade_nn _) (fun p =>
    mul_nonneg (fade_nn _ _) (mul_nonneg (fade_nn _ _) (fade_nn _ _)))
  refine Summable.of_nonneg_of_le (damp_nn _) ?_ (h₄.mul_left (B^10))
  rintro ⟨b,c,d,m⟩
  simp only [damp,factor,rayShift,fade]
  apply (mul_le_mul_of_nonneg_right (hb.amp_cost b c d m m) (Real.exp_pos _).le).trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← Real.exp_add,Real.exp_le_exp,ampCost]
  nlinarith [mul_nonneg ht.le (Real.log_natCast_nonneg b),
    mul_nonneg ht.le (Real.log_natCast_nonneg c),
    mul_nonneg ht.le (Real.log_natCast_nonneg d),
    mul_nonneg ht.le (Real.log_natCast_nonneg m)]
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WProfile
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
structure Profile (W : Joint) (g : Face) (θ η C : ℝ) : Prop where
  hθ : 0 < θ
  hη : 0 ≤ η
  hη' : η ≤ 1
  hc : 0 ≤ C
  tail : ∀ z, Tail (restriction W z) (g z)
  int : ∀ z, Integrable (tilted η (g z))
  cost : ∀ z, (∫ r, tilted η (g z) r) ≤ C * Real.exp (θ*z)
def lead (g : Face) (x : ℝ) (p : Ray) :=
  factor p * ((Real.exp (-modShift p):ℂ) * density (g (x-rayShift p)))
variable {W : Joint} {g : Face} {θ η C : ℝ}
theorem Profile.price (h : Profile W g θ η C) (x t : ℝ) (p : Ray) :
    ‖sampleLine W x t p - (Real.exp t:ℂ)*lead g x p‖ ≤
      C * Real.exp (θ*x + η*t) * damp θ p := by
  have hh := (h.tail (x-rayShift p)).discrepancy h.hη h.hη' (h.int _) (t-modShift p)
  have hc := h.hc
  rw [sampleLine,lead,mul_left_comm (↑(Real.exp t):ℂ),← mul_assoc (↑(Real.exp t):ℂ),
    ← ofReal_mul,← Real.exp_add,← sub_eq_add_neg,← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (h.cost _)
    (Real.exp_pos _).le)) (norm_nonneg _)).trans
  rw [damp,mul_left_comm (Real.exp _),mul_mul_mul_comm C,mul_left_comm ‖factor p‖,
    ← Real.exp_add,← Real.exp_add,mul_assoc C]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (norm_nonneg (factor p))) hc
  nlinarith [mul_nonneg h.hη (mod_nn p)]
theorem Profile.difference (h : Profile W g θ η C) (x t : ℝ) :
    Summable (fun p => sampleLine W x t p - (Real.exp t:ℂ)*lead g x p) :=
  ((damp_sum h.hθ).mul_left _).of_norm_bounded (h.price x t)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WLeading
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Joint} {g : Face} {θ η C : ℝ}
theorem Profile.leading_sum (h : Profile W g θ η C) (hw : Valid false W) (x : ℝ) :
    Summable (lead g x) := by
  have hu := (diagonal_sum (hw x 0)).summable.sub (h.difference x 0)
  exact hu.congr fun p => by simp
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WGapCost
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem gap_log (neg : Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Real.log (gap neg m n) ≤ Real.log 2 + (Real.log m + Real.log n) := by
  by_cases hz : gap neg m n = 0
  · rw [hz,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (add_nonneg (Real.log_natCast_nonneg _)
      (Real.log_natCast_nonneg _))
  have hs : gap neg m n ≤ m+n := by unfold gap;split <;> omega
  have hu : m+n ≤ 2*(m*n) := by
    have h1 := Nat.le_mul_of_pos_right m hn
    have h2 := Nat.le_mul_of_pos_left n hm
    omega
  rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hs.trans hu)
def Mild (W : Joint) (η C : ℝ) :=
  0 ≤ η ∧ 0 ≤ C ∧ ∀ r s t : ℝ, ‖W r s t‖ ≤ C * Real.exp (s+t-η*r)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WApprox
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Field2 := ℝ → ℝ → ℂ
def Approx (θ η : ℝ) (Y : Field2) (f : ℝ → ℂ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ x t : ℝ, ‖Y x t - (Real.exp t:ℂ)*f x‖ ≤ A * Real.exp (θ*x+η*t)
variable {θ η : ℝ} {Y Z : Field2} {f g : ℝ → ℂ}
theorem Approx.add (h : Approx θ η Y f) (k : Approx θ η Z g) :
    Approx θ η (fun x t => Y x t + Z x t) (fun x => f x + g x) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A+B,by positivity,fun x t => ?_⟩
  rw [mul_add,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h _ _) (k _ _))
theorem Approx.sub (h : Approx θ η Y f) (k : Approx θ η Z g) :
    Approx θ η (fun x t => Y x t - Z x t) (fun x => f x - g x) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A+B,by positivity,fun x t => ?_⟩
  rw [mul_sub,sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ _) (k _ _))
theorem Approx.half (h : Approx θ η Y f) :
    Approx θ η (fun x t => Y x t/2) (fun x => f x/2) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A/2,by positivity,fun x t => ?_⟩
  rw [← mul_div_assoc,← sub_div,norm_div,show ‖(2:ℂ)‖=2 by norm_num,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h _ _) (by norm_num)
theorem Approx.zero : Approx θ η (fun _ _ => 0) (fun _ => 0) :=
  ⟨0,le_rfl,fun x t => by simp⟩
def HasMain (θ η : ℝ) (Y : Field2) := ∃ f, Approx θ η Y f
theorem HasMain.avg {U V : Field2} (h : HasMain θ η Y) (k : HasMain θ η Z)
    (m : HasMain θ η U) (n : HasMain θ η V) :
    HasMain θ η (fun x t => average (Y x t) (Z x t) (U x t) (V x t)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  obtain ⟨_,m⟩ := m
  obtain ⟨_,n⟩ := n
  exact ⟨_,(((h.add k).add m).sub n).half⟩
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WTerminal
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def loss : ℝ := 1/100
structure Terminal (W : Joint) : Prop where
  exists_price : ∃ C, Price W C
  mild : ∃ C, Mild W loss C
  profile : ∃ g C, Profile W g 2 loss C
def Reversible (neg : Bool) (W : Joint) :=
  ∃ H : Bool → Joint, Relates (complementary neg W) H ∧ ∀ p, Terminal (H p)
def center (F : Field2) : Field2 := fun z t => F (3*t-z) (2*t-z)
variable {W : Joint} {neg : Bool}
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WLink
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def Circuit (F G U V : Field2) : Prop :=
  ∀ x t, F x t - G (3*t-x) t = V (3*t-x) t - U x t
structure Initial (W : Joint) (g : Face) : Prop where
  valid : Valid false W
  profile : ∃ C, Profile W g loss loss C
  rev : Reversible false W
structure Partner (W : Joint) : Prop where
  valid : ∀ n, Valid n W
  profile : ∃ g C, Profile W g loss loss C
  rev : ∀ n, Reversible n W
variable {W : Joint} {g : Face} {H : Bool → Joint}
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WLine
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def E (r : ℝ) : ℂ := Real.exp r
theorem E_norm (r : ℝ) : ‖E r‖ = Real.exp r := by simp [E]
theorem E_add (r s : ℝ) : E (r+s) = E r * E s := by rw [E,E,E,Real.exp_add,ofReal_mul]
theorem E_zero : E 0 = 1 := by simp [E]
def ErrorAt (r : ℝ) (f : ℝ → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (r*x)
variable {r θ η : ℝ} {f g : ℝ → ℂ} {F : Field2}
theorem ErrorAt.sub (h : ErrorAt r f) (k : ErrorAt r g) :
    ErrorAt r (fun x => f x - g x) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A+B,by positivity,fun x hx => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x hx) (k x hx))
theorem ErrorAt.scale (h : ErrorAt r f) (a b : ℝ) :
    ErrorAt (r+a) (fun x => E (a*x+b)*f x) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A*Real.exp b,by positivity,fun x hx => ?_⟩
  rw [norm_mul,E_norm]
  apply (mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,mul_assoc,← Real.exp_add,← Real.exp_add]
  ring_nf
theorem Approx.line (h : Approx θ η F f) (a b c d : ℝ) (he : θ*a+η*c ≤ 1/60) :
    ErrorAt (1/60) (fun x => F (a*x+b) (c*x+d) - E (c*x+d)*f (a*x+b)) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A*Real.exp (θ*b+η*d),by positivity,fun x hx => ?_⟩
  apply (h _ _).trans
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  linarith [mul_le_mul_of_nonneg_right he hx]
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WOffset
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def mid (x w : ℝ) := 2/3*x + w/3
def up (x w : ℝ) := 1/3*x + 2*w/3
def down (x w : ℝ) := 1/3*x + -(w/3)
variable {F G U V : Field2} {f g u v : ℝ → ℂ}
theorem Approx.first_line (h : Approx loss loss F f) (w a : ℝ) :
    ErrorAt (1/60) (fun x => F (x+a) (mid x w) - E (mid x w) * f (x+a)) := by
  simpa only [one_mul,mid] using h.line 1 a (2/3) (w/3) (by norm_num [loss])
theorem Circuit.midline (h : Circuit F G U V) (x w : ℝ) :
    F (x+w) (mid x w) - G x (mid x w) = V x (mid x w) - U (x+w) (mid x w) := by
  have hh := h (x+w) (mid x w)
  rw [show 3*mid x w-(x+w)=x by rw [mid];ring] at hh
  exact hh
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WIncrements
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def price : ℝ := -(13/20)
def Moves (f : ℝ → ℂ) :=
  ∀ w, ∃ c : ℂ, ErrorAt price (fun x => f (x+w) - f x - E (-(x/3))*c)
variable {F G U V : Field2} {f g u v : ℝ → ℂ}
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WDecayStep
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℝ → ℂ} {r C : ℝ}
theorem price_neg : price < 0 := by norm_num [price]
theorem exp_lt {r : ℝ} (h : r < 0) : Real.exp r < 1 := Real.exp_lt_one_iff.mpr h
theorem geom_bound (h : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (r*x)) {x : ℝ}
    (hx : 0 ≤ x) (n : ℕ) :
    ‖f (n+x)‖ ≤ C * Real.exp (r*x) * Real.exp r ^ n := by
  rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,
    show r*x+↑n*r=r*((n:ℝ)+x) by ring]
  exact h _ (by positivity)
theorem ErrorAt.sample_sum (h : ErrorAt r f) (hr : r < 0) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ => f (n+x)) := by
  obtain ⟨C,_,h⟩ := h
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le (exp_lt hr)).mul_left _).of_norm_bounded
    (geom_bound h hx)
theorem ErrorAt.nat_sum (h : ErrorAt r f) (hr : r < 0) :
    Summable (fun n : ℕ => f n) := by
  simpa only [add_zero] using h.sample_sum hr (x:=0) le_rfl
theorem Moves.translate (h : Moves f) (w : ℝ) :
    Tendsto (fun n : ℕ => f (n+w) - f n) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := h w
  have he : ErrorAt (-(1/3)) (fun x => E (-(x/3))*c) := by
    refine ⟨‖c‖,norm_nonneg _,fun x _ => ?_⟩
    rw [norm_mul,E_norm,mul_comm,show -(x/3) = -(1/3)*x by ring]
  have hs := (hc.nat_sum price_neg).add (he.nat_sum (by norm_num))
  simpa only [sub_add_cancel] using hs.tendsto_atTop_zero
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WLimits
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def step (f : ℝ → ℂ) (x : ℝ) := f (x+1)-f x
def limitAt (f : ℝ → ℂ) (x : ℝ) := f x + ∑' n : ℕ, step f (n+x)
variable {f : ℝ → ℂ}
theorem lim_step (h : ErrorAt price (step f)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => f (n+x)) atTop (𝓝 (limitAt f x)) := by
  have he := (h.sample_sum price_neg hx).hasSum.tendsto_sum_nat
  have h₁ (N : ℕ) : (∑ n ∈ range N, step f (n+x)) = f (N+x)-f x := by
    simpa only [step,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,add_right_comm _ 1 x]
      using sum_range_sub (fun n : ℕ => f (n+x)) N
  have h₂ := (tendsto_const_nhds (x:=f x)).add he
  have aux (a b : ℂ) : a + (b-a) = b := by abel
  simpa only [h₁,aux,limitAt] using h₂
theorem common_limit (h : ErrorAt price (step f)) (hf : Moves f) {x : ℝ} (hx : 0 ≤ x) :
    limitAt f x = limitAt f 0 := by
  have h₁ := lim_step h hx
  have h₂ := lim_step h (x:=0) le_rfl
  simp only [add_zero] at h₂
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) (hf.translate _))
theorem flat (h : ErrorAt price (step f)) (hf : Moves f) :
    ErrorAt price (fun x => f x - limitAt f 0) := by
  obtain ⟨C,hC,hb⟩ := id h
  have hr := exp_lt price_neg
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos _).le hr
  have he : 0 < 1 - Real.exp price := sub_pos.mpr hr
  refine ⟨C*(1-Real.exp price)⁻¹,by positivity,fun x hx => ?_⟩
  dsimp only
  rw [← common_limit h hf hx,limitAt,show ∀ a b : ℂ, a - (a+b) = -b by intros;abel,norm_neg,mul_right_comm]
  exact tsum_of_norm_bounded (hg.mul_left _) (geom_bound hb hx)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WExpansion
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def corrected (f : ℝ → ℂ) (A : ℂ) (x : ℝ) := f x - E (-(x/3))*A
def Expansion (f : ℝ → ℂ) :=
  ∃ L A : ℂ, ErrorAt price (fun x => f x - E (-(x/3))*A - L)
variable {f : ℝ → ℂ}
theorem Moves.adjust (h : Moves f) (A : ℂ) : Moves (corrected f A) := by
  intro w
  obtain ⟨c,hc⟩ := h w
  refine ⟨c-(E (-(w/3))-1)*A,?_⟩
  refine Eq.mp (congrArg (ErrorAt price) ?_) hc
  funext x
  rw [corrected,corrected,show -((x+w)/3) = -(x/3)+ -(w/3) by ring,E_add]
  ring
theorem Moves.correct (h : Moves f) : ∃ A, ErrorAt price (step (corrected f A)) := by
  obtain ⟨c,hc⟩ := h 1
  have hn : E (-(1/3))-1 ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    rw [E_norm,norm_one] at hh
    exact (exp_lt (r:=-(1/3)) (by norm_num)).ne hh
  let A := c / (E (-(1/3))-1)
  have ha : (E (-(1/3))-1)*A = c := mul_div_cancel₀ _ hn
  refine ⟨A,?_⟩
  refine Eq.mp (congrArg (ErrorAt price) ?_) hc
  funext x
  rw [step,corrected,corrected,show -((x+1)/3) = -(x/3)+ -(1/3) by ring,E_add]
  linear_combination E (-(x/3))*ha
theorem Moves.expansion (h : Moves f) : Expansion f := by
  obtain ⟨A,hA⟩ := h.correct
  exact ⟨_,A,flat hA (h.adjust A)⟩
end
end GLPrime.Eisen.Higher.Weyl
end

-- Residual.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
variable (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
def patcher (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ∈ Nat.factoredNumbers q.primeFactors then combine (α,ψ.primitiveCharacter) n else 0
lemma patcher_bound (n : ℕ) : ‖patcher α ψ n‖ ≤ 1 := by
  unfold patcher
  split
  · exact (combine (α,ψ.primitiveCharacter)).norm_le_one _
  simp
lemma patcher_sum (hs : 1 < s.re) : LSeriesSummable (patcher α ψ) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => patcher_bound α ψ n) hs
lemma combine_lift {n : ℕ} (hc : n.Coprime q) :
    combine (α,ψ) n = combine (α,ψ.primitiveCharacter) n := by
  have hu : IsUnit (n:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [combine_nat,combine_nat]
  congr 1
  simpa [changeLevel_primitiveCharacter] using lift_unit ψ.conductor_dvd_level ψ.primitiveCharacter hu
variable [NeZero q]
lemma patch_convolution (hn : n ≠ 0) :
    (LSeries.convolution (patcher α ψ) ((fun v : ℕ => ((combine (α,ψ)) v : ℂ)))) n = combine (α,ψ.primitiveCharacter) n := by
  obtain ⟨h,hh⟩ := factor_exists q hn
  simp only [LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal
    (fun i j => patcher α ψ i * combine (α,ψ) j)]
  rw [sum_eq_single_of_mem h.val (Nat.mem_divisors.mpr ⟨hh.1,hn⟩)]
  · rw [patcher,ite_eq_left h.property,combine_lift _ _ hh.2,
      ← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' hh.1]
  intro i hi hih
  by_cases hu : i ∈ Nat.factoredNumbers q.primeFactors
  · have hc : ¬(n/i).Coprime q := fun hc => hih
      (congrArg Subtype.val (Exact.unique (h:=⟨i,hu⟩) ⟨Nat.dvd_of_mem_divisors hi,hc⟩ hh))
    rw [combine_nat,MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime _ _).mp hc),
      mul_zero,mul_zero]
  rw [patcher,ite_eq_right hu,zero_mul]
lemma patch_L [NeZero Q] [NeZero ψ.conductor] (hs : 1 < s.re) :
    LSeries (patcher α ψ) s * (combine (α,ψ)).LFunction s =
      (combine (α,ψ.primitiveCharacter)).LFunction s := by
  rw [LFunction_eq_LSeries _ hs,LFunction_eq_LSeries _ hs,
    ← LSeries_convolution' (patcher_sum α ψ hs)
      ((combine (α,ψ)).LSeriesSummable_of_one_lt_re hs)]
  exact LSeries_congr (fun {_} hn => patch_convolution α ψ hn) s
lemma patched [NeZero Q] (hc : Form N k ξ f) :
    LSeries.convolution (patcher α ψ) (input α ψ k f) = mark (combine (α,ψ)) (A k f) := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  funext n
  by_cases hn : n = 0
  · rw [hn,LSeries.convolution_map_zero,Adjoint.mark_zero]
  have hl : 1 < (2:ℂ).re := by norm_num
  apply LSeries.eq_of_LSeries_eventually_eq
    (((patcher_sum α ψ hl).convolution (reduced_sum _ _ hc hl)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _))
    ((Adjoint.A_sum _ _ _ hc hl).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) _ hn
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hs : 1 < (x:ℂ).re := hx
  have hs' : (x:ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  have hn₀ := (combine (α,ψ)).LFunction_ne_zero_of_one_le_re (.inr hs') hs.le
  apply mul_left_cancel₀ hn₀
  rw [LSeries_convolution' (patcher_sum α ψ hs) (reduced_sum _ _ hc hs),← mul_assoc,
    mul_comm ((combine (α,ψ)).LFunction _),patch_L _ _ hs,reduced_value _ _ hc hs,
    Adjoint.rankin _ _ _ hc hs]
end GLPrime.Eisen.Residual
end
end

-- Residual.Convolve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open MeasureTheory
variable {F : ℂ → ℂ}
def termPair (f g : ℕ → ℂ) (F : ℂ → ℂ) (x t : ℝ) (ij : ℕ × ℕ) :=
  f ij.1 * g ij.2 * sample F x t (ij.1 * ij.2)
lemma pair_sum (hF : Strip F) (hf : LSeriesSummable f (3/2))
    (hg : LSeriesSummable g (3/2)) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (x t : ℝ) :
    Summable (termPair f g F x t) := by
  let C := ∫ u : ℝ, ‖packet F x t (line 1 u)‖
  have hp := summable_mul_of_summable_norm hf.norm hg.norm
  apply Summable.of_norm_bounded (hp.norm.mul_left C)
  rintro ⟨i,j⟩
  have h₁ : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  by_cases h : i*j = 0
  · rcases Nat.mul_eq_zero.mp h with h|h <;> simp [h,termPair,hf₀,hg₀]
  let u : ℕ → ℂ := fun n => if n = i*j then f i * g j else 0
  have hu : u 0 = 0 := ite_eq_right (Ne.symm h)
  have he : LSeries.term u (3/2) (i*j) =
      LSeries.term f (3/2) i * LSeries.term g (3/2) j := by
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp h
    rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero hi,LSeries.term_of_ne_zero hj,
      Nat.cast_mul,natCast_mul_natCast_cpow,div_mul_div_comm]
    simp [u]
  have hx := norm_integral_le_integral_norm (μ:=volume) (item F u x t (i*j))
  simp_rw [item_integral hF hu,item_norm,integral_mul_const,he,show u (i*j) = f i * g j by simp [u]] at hx
  exact hx
lemma pair_fold (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) :
    (∑' b : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n}, termPair f g F x t b.val) =
      (LSeries.convolution (f) (g)) n * sample F x t n := by
  by_cases hn : n = 0
  · subst n
    rw [LSeries.convolution_map_zero,zero_mul]
    refine HasSum.tsum_eq (hasSum_zero.congr_fun ?_)
    rintro ⟨⟨i,j⟩,hij⟩
    change i*j = 0 at hij
    rcases Nat.mul_eq_zero.mp hij with h|h <;> simp [h,termPair,hf₀,hg₀]
  rw [show (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n} = ↑n.divisorsAntidiagonal by
      ext; simp [hn],Finset.tsum_subtype' n.divisorsAntidiagonal (termPair f g F x t)]
  simp only [LSeries.convolution_def,sum_mul]
  refine sum_congr rfl fun ⟨i,j⟩ h => ?_
  exact congrArg (fun d => f i * g j * sample F x t d) (Nat.mem_divisorsAntidiagonal.mp h).1
lemma shifted (hF : Strip F) (hf : LSeriesSummable f (3/2))
    (hg : LSeriesSummable g (3/2)) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (x t : ℝ) :
    HasSum (fun n => f n * raw n * sumAt F g (x-Real.log n) t)
      (sumAt F (LSeries.convolution (f) (g)) x t) := by
  have hp := pair_sum hF hf hg hf₀ hg₀ x t
  have hs := hp.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)
  simp_rw [pair_fold hf₀ hg₀] at hs
  rw [sumAt,hs.tsum_eq]
  apply hp.hasSum.prod_fiberwise
  intro i
  apply ((sumAt_summable hF hg₀ hg (x-Real.log i) t).hasSum.mul_left (f i * raw i)).congr_fun
  intro j
  by_cases hi : i = 0
  · simp [termPair,hi,hf₀]
  by_cases hj : j = 0
  · simp [termPair,hj,hg₀]
  rw [termPair,Quartic.sample_mul (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)]
  ring
end GLPrime.Eisen.Residual
end
end

-- Residual.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
variable [NeZero Q] [NeZero q] (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
def twistCost (i : Smooth q) :=
  combine (α,ψ.primitiveCharacter) i.val * raw i.val
lemma direct (hc : Form N k ξ f) (x t : ℝ) :
    HasSum (fun i : Smooth q => twistCost α ψ i *
      sumAt (fun _ => 1) (input α ψ k f) (x-Real.log i.val) t)
      (sumAt (fun _ => 1) (mark (combine (α,ψ)) (A k f)) x t) := by
  have hs : 1 < (3/2:ℂ).re := by norm_num
  have h₀ : patcher α ψ 0 = 0 :=
    ite_eq_right (fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl)
  have hh := shifted one_strip (patcher_sum α ψ hs)
    (show LSeriesSummable (input α ψ k f) _ from reduced_sum _ _ hc hs)
    h₀ (reduced_zero ..) x t
  rw [patched _ _ hc] at hh
  let U := fun n => patcher α ψ n * raw n * sumAt (fun _ => 1) (input α ψ k f) (x-Real.log n) t
  have hu : ∀ n ∉ Set.range (Subtype.val : Smooth q → ℕ), U n = 0 := by
    intro n hn
    have he : n ∉ Nat.factoredNumbers q.primeFactors := fun h => hn ⟨⟨n,h⟩,rfl⟩
    simp [U,patcher,he]
  apply ((Subtype.val_injective.hasSum_iff hu).mpr hh).congr_fun
  intro i
  simp only [U,Function.comp_apply,twistCost,patcher,ite_eq_left i.property]
omit [NeZero Q] [NeZero q] in
lemma twistCost_norm (i : Smooth q) : ‖twistCost α ψ i‖ ≤ fade (1/2) i.val := by
  rw [twistCost,norm_mul,raw,norm_exp]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le ((combine (α,ψ.primitiveCharacter)).norm_le_one _)).trans_eq ?_
  rw [fade,div_ofNat_re,neg_re,ofReal_re]
  congr 1
  ring
variable [NeZero M] [NeZero r]
end GLPrime.Eisen.Residual
end
end

-- Paired.Ram
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Voronoi Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
def prize (g : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => if q ∣ g then q else 0,by split <;> simp⟩
def value (g : ℕ) := prize g * (μ : ArithmeticFunction ℂ)
theorem prize_mul (g : ℕ) : (prize g).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [prize],fun {a b} _ _ hc => ?_⟩
  have h : a*b ∣ g ↔ a ∣ g ∧ b ∣ g :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha : a ∣ g <;> by_cases hb : b ∣ g <;> simp [prize,h,ha,hb]
theorem value_mul (g : ℕ) : (value g).IsMultiplicative :=
  (prize_mul g).mul isMultiplicative_moebius.intCast
theorem value_ram (neg : Bool) (m n : ℕ) {q : ℕ} (hq : q ≠ 0) :
    ram neg q m n = value (gap neg m n) q := by
  let C : ArithmeticFunction ℂ := ⟨fun q => if q=0 then 0 else ram neg q m n,by simp⟩
  have he : C * ζ = prize (gap neg m n) := by
    ext q
    by_cases hh : q=0
    · subst q; simp
    have : NeZero q := ⟨hh⟩
    rw [coe_mul_zeta_apply,← Nat.sum_div_divisors]
    change _ = if q ∣ gap neg m n then (q:ℂ) else 0
    simp only [← divides]
    rw [← ram_sum]
    refine sum_congr rfl fun a ha => ?_
    exact ite_eq_right (quotient_ne ha)
  rw [value,← he,mul_assoc,coe_zeta_mul_coe_moebius,mul_one]
  exact (ite_eq_right hq).symm
theorem ram_factor (neg : Bool) (m n : ℕ) (hB : B ≠ 0) (hq : q ≠ 0)
    (hc : B.Coprime q) :
    ram neg (B*q) m n = ram neg B m n * ram neg q m n := by
  rw [value_ram _ _ _ (mul_ne_zero hB hq),value_ram _ _ _ hB,value_ram _ _ _ hq,
    (value_mul _).map_mul_of_coprime hc]
theorem ram_diag [NeZero B] (m : ℕ) :
    ram false B m m = (units B).card := by
  simp [ram,biPhase,rev,conj_mul',unit_phase]
theorem ram_supported [NeZero B] (hh : Residual.Smooth B)
    (he : Residual.Exact g hh) :
    value g B = value hh.val B := by
  rw [value,value,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  have hd := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have hc : p.1 ∈ Nat.factoredNumbers B.primeFactors := Nat.mem_factoredNumbers_of_dvd
    (Nat.mem_factoredNumbers_of_primeFactors_subset (NeZero.ne B) (Finset.Subset.refl _)) hd
  have hu : p.1 ∣ g ↔ p.1 ∣ hh.val :=
    ⟨fun h => he.divides ⟨p.1,hc⟩ h,fun h => h.trans he.1⟩
  simp [prize,hu]
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Level
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
def level := base^2
instance : NeZero level := by
  unfold level
  exact ⟨pow_ne_zero _ (NeZero.ne _)⟩
lemma dead {d : ℕ} (hd : ¬d.Coprime base) (n : ℕ) : Weyl.coeff d n = 0 := by
  have hz : ¬ (d^2*n).Coprime base := fun h => hd
    (h.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
  rw [Weyl.coeff,active,ite_eq_right hz,zero_mul]
lemma dead_cell {d : ℕ} (hd : ¬d.Coprime base) (neg : Bool) (F : Face) (x : ℝ) (q : ℕ) :
    cellSum neg F x d q = 0 := by simp [cellSum,score,dead hd]
theorem at_level (neg : Bool) (F : Face) (x : ℝ) (q : ℕ) :
    layer neg F x (level*q) =
      ∑ d ∈ q.divisors, cellSum neg F x d (level*(q/d)) := by
  by_cases hq : q=0
  · simp [layer,hq]
  have h₀ : level*q ≠ 0 := mul_ne_zero (NeZero.ne _) hq
  have hd : q.divisors ⊆ (level*q).divisors := fun d hh =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hh).trans (dvd_mul_left _ _),h₀⟩
  rw [layer,← sum_subset hd]
  · exact sum_congr rfl fun d hd => by rw [Nat.mul_div_assoc level (Nat.dvd_of_mem_divisors hd)]
  intro d hd hn
  refine dead_cell (fun h => hn ?_) _ _ _ _
  exact Nat.mem_divisors.mpr ⟨(h.pow_right 2).dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hd),hq⟩
def badge (neg : Bool) (i : Indices) := ram neg level i.1 i.2
lemma badge_bound (neg : Bool) (i : Indices) :
    ‖badge neg i‖ ≤ ((units level).card:ℝ) := ram_bound neg _ _
def agreement (neg : Bool) (q : ℕ) (f : Indices → ℂ) :=
  ∑' p, badge neg p * matchRow neg q f p
theorem whole (hf : Regular F) (hd : 0 < d) (hq : q ≠ 0) (hc : q.Coprime base)
    (neg : Bool) (x : ℝ) :
    (∑ a ∈ q.divisors, cellSum neg F x d (level*(q/a))) =
      (q:ℂ) * agreement neg q (score F x d) := by
  have : NeZero q := ⟨hq⟩
  have h := hasSum_sum (s:=q.divisors) fun a ha => hf.has_cell hd
    (mul_ne_zero (NeZero.ne level) (quotient_ne ha)) neg x
  rw [← h.tsum_eq,agreement,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have he : ∀ a ∈ q.divisors, ram neg (level*(q/a)) p.1 p.2 =
      badge neg p * ram neg (q/a) p.1 p.2 := fun a ha =>
    ram_factor neg p.1 p.2 (NeZero.ne _) (quotient_ne ha)
      ((hc.pow_right 2).symm.of_dvd_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha)))
  rw [← mul_sum,sum_congr rfl he,← mul_sum,ram_sum,matchRow]
  split <;> ring
theorem weighted (hf : Regular F) (hc : h.Coprime base)
    (neg : Bool) (x : ℝ) :
    (h:ℂ)⁻¹ * (∑ a ∈ h.divisors, layer neg F x (level*(h/a))) =
      ∑ d ∈ h.divisors, (d:ℂ)⁻¹ * agreement neg (h/d) (score F x d) := by
  have eq : (∑ a ∈ h.divisors, layer neg F x (level*(h/a))) =
      ∑ a ∈ h.divisors, ∑ d ∈ (h/a).divisors, cellSum neg F x d (level*((h/d)/a)) := by
    simp only [at_level]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul h d a,mul_comm d a,Nat.div_div_eq_div_mul]
  rw [eq,Voronoi.swap (n:=h) (fun a d => cellSum neg F x d (level*((h/d)/a))),mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [whole hf (Nat.pos_of_mem_divisors hd) (quotient_ne hd)
    (hc.of_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))) neg x]
  have hh : (h:ℂ) = (d:ℂ) * ↑(h/d) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx := Nat.cast_ne_zero (R:=ℂ) |>.mpr (quotient_ne hd)
  rw [hh,mul_inv,mul_assoc,inv_mul_cancel_left₀ hx]
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Portion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
def valid (k : ℕ × ℕ) := k.1.Coprime base ∧ k.2.Coprime base
def tail (p : Point) : Indices := p.2.2.2.2
def mark (neg : Bool) (p : Point) := if valid (Weyl.key p) then badge neg (tail p) else 0
def bundle (neg : Bool) (f : Point → ℂ) := fun p => mark neg p * f p
lemma bundled {f : Point → ℂ} (hf : Summable f) (neg : Bool) : Summable (bundle neg f) := by
  refine (hf.norm.mul_left ((units level).card:ℝ)).of_norm_bounded fun p => ?_
  rw [bundle,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mark]
  split
  · exact badge_bound _ _
  simp
def portion (neg : Bool) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) :=
  fun p => badge neg (tail p) * part neg W x t k p
variable {c : ℕ} {x t : ℝ}
lemma portion_sum (he : Summable (entry neg W x t)) (k : ℕ × ℕ) :
    Summable (portion neg W x t k) := by
  refine ((part_sum he k).norm.mul_left ((units level).card:ℝ)).of_norm_bounded fun p => ?_
  rw [portion,norm_mul]
  exact mul_le_mul_of_nonneg_right (badge_bound neg (tail p)) (norm_nonneg _)
theorem reduce_portion (h : Summable (portion neg W x t (c,v))) :
    (∑' p, portion neg W x t (c,v) p) =
      ∑ b ∈ v.divisors, ∑ d ∈ (v/b).divisors, ∑' p : Indices,
        portion neg W x t (c,v) (b,c,d,v/b/d,p) := by
  rw [h.tsum_prod,tsum_eq_sum (s:=v.divisors)]
  · refine sum_congr rfl fun b _ => ?_
    have hb := h.prod_factor b
    rw [hb.tsum_prod,tsum_eq_single c]
    · have hc := hb.prod_factor c
      rw [hc.tsum_prod,tsum_eq_sum (s:=(v/b).divisors)]
      · refine sum_congr rfl fun d _ => ?_
        rw [(hc.prod_factor d).tsum_prod,tsum_eq_single (v/b/d)]
        intro j hj
        exact Weyl.tsum_eq_zero fun ⟨m,n⟩ => Classical.byContradiction fun hz => hj (Weyl.support (right_ne_zero_of_mul hz)).2.2.2
      intro d hd
      exact Weyl.tsum_eq_zero fun ⟨j,m,n⟩ => Classical.byContradiction fun hz => hd (Weyl.support (right_ne_zero_of_mul hz)).2.2.1
    intro i hi
    exact Weyl.tsum_eq_zero fun ⟨d,j,m,n⟩ => Classical.byContradiction fun hz => hi (Weyl.support (right_ne_zero_of_mul hz)).2.1
  intro b hb
  exact Weyl.tsum_eq_zero fun ⟨i,d,j,m,n⟩ => Classical.byContradiction fun hz => hb (Weyl.support (right_ne_zero_of_mul hz)).1
theorem sum_portion (h : Summable (portion neg W x t (c,v))) :
    (∑' p, portion neg W x t (c,v) p) =
      ∑ b ∈ v.divisors, (b:ℂ)⁻¹ * (c:ℂ)⁻¹ *
        ∑ d ∈ (v/b).divisors, (d:ℂ)⁻¹ * agreement neg (v/b/d)
          (score (W (arg t c v)) (lengthAt x b c) d) := by
  rw [reduce_portion h]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [portion,tail,part_eq hb hd,agreement,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  ring
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Tower
section
namespace GLPrime.BasePairedTower
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BasePairedTower
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
def pile (neg : Bool) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) :=
  let c := k.1
  let v := k.2
  (v:ℂ)⁻¹ * (c:ℂ)⁻¹ * ∑ b ∈ v.divisors, ∑ a ∈ (v/b).divisors,
    layer neg (W (arg t c v)) (lengthAt x b c) (level*(v/b/a))
theorem pile_value (hW : Admissible W) (neg : Bool) (x t : ℝ)
    (c v : ℕ) (hv : v.Coprime base) (h : Summable (portion neg W x t (c,v))) :
    pile neg W x t (c,v) = ∑' p, portion neg W x t (c,v) p := by
  rw [sum_portion h]
  simp only [pile]
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← weighted (hW (arg t c v)) (hv.of_dvd_left (Nat.div_dvd_of_dvd
    (Nat.dvd_of_mem_divisors hb))) neg (lengthAt x b c)]
  have he : (v:ℂ)⁻¹ = (b:ℂ)⁻¹ * (↑(v/b):ℂ)⁻¹ := by
    rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
  rw [he,mul_right_comm (b:ℂ)⁻¹,mul_assoc]
def family (neg : Bool) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) :=
  if valid k then pile neg W x t k else 0
def moment (neg : Bool) (W : Joint) (x t : ℝ) :=
  ∑' p, bundle neg (entry neg W x (t-Real.log level)) p
theorem family_sum {x t : ℝ} (hW : Admissible W)
    (h : Summable (entry neg W x (t-Real.log level))) :
    HasSum (family neg W x (t-Real.log level)) (moment neg W x t) := by
  refine ((bundled h neg).hasSum.tsum_fiberwise Weyl.key).congr_fun ?_
  rintro ⟨c,v⟩
  rw [GLPrime.BasePairedTower.tsum_subtypeBase,family]
  by_cases hk : valid (c,v)
  · rw [ite_eq_left hk,pile_value hW neg _ _ _ _ hk.2 (portion_sum h _)]
    exact tsum_congr fun p => by
      by_cases hu : Weyl.key p = (c,v) <;>
        simp [portion,part,bundle,mark,Set.indicator,hu,hk]
  rw [ite_eq_right hk]
  symm
  exact Weyl.tsum_eq_zero fun p => by
    by_cases hu : Weyl.key p = (c,v) <;>
      simp [bundle,mark,Set.indicator,hu,hk]
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Duality
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
theorem newLength {a b : ℕ} (ha : a ∈ v.divisors) (hb : b ∈ (v/a).divisors)
    (c : ℕ) (x t : ℝ) :
    Voronoi.shift (level*(v/a/b)) (lengthAt x b c) - 3*arg (t-Real.log level) c v =
      lengthAt (3*t-x) a c := by
  rw [← dual_length ha hb c x t,Voronoi.shift,Voronoi.shift,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne level))
      (Nat.cast_ne_zero.mpr (quotient_ne hb)),Weyl.arg,Weyl.arg]
  ring
theorem turn (neg : Bool) (W : Joint) (x t : ℝ) (c v : ℕ) :
    pile neg W x t (c,v) = (v:ℂ)⁻¹ * (c:ℂ)⁻¹ *
      ∑ a ∈ v.divisors, ∑ b ∈ (v/a).divisors,
        layer neg (W (arg t c v)) (lengthAt x b c) (level*(v/a/b)) := by
  simp only [pile]
  rw [Voronoi.swap (n:=v) (fun b a =>
    layer neg (W (arg t c v)) (lengthAt x b c) (level*(v/b/a)))]
  exact congrArg ((v:ℂ)⁻¹ * (c:ℂ)⁻¹ * ·) (sum_congr rfl fun a _ => sum_congr rfl
    fun b _ => by rw [reverse_levels v a b])
variable {H : Bool → Joint}
theorem pile_eq (h : Relates W H) (neg : Bool) (x t : ℝ) (k : ℕ × ℕ) :
    pile neg W x (t-Real.log level) k = average
      (pile neg (H false) (3*t-x) (t-Real.log level) k) (pile (!neg) (H false) (3*t-x) (t-Real.log level) k)
      (pile neg (H true) (3*t-x) (t-Real.log level) k) (pile (!neg) (H true) (3*t-x) (t-Real.log level) k) := by
  obtain ⟨c,v⟩ := k
  rw [turn]
  let f := fun (neg : Bool) (p : Bool) (a b : ℕ) =>
    layer neg (H p (arg (t-Real.log level) c v)) (lengthAt (3*t-x) a c) (level*(v/a/b))
  trans (v:ℂ)⁻¹ * (c:ℂ)⁻¹ *
    ∑ a ∈ v.divisors, ∑ b ∈ (v/a).divisors,
      average (f neg false a b) (f (!neg) false a b) (f neg true a b) (f (!neg) true a b)
  · refine congrArg ((v:ℂ)⁻¹ * (c:ℂ)⁻¹ * ·) (sum_congr rfl fun a ha =>
      sum_congr rfl fun b hb => ?_)
    have hh := h neg (arg (t-Real.log level) c v) (lengthAt x b c) (level*(v/a/b)) (mul_ne_zero (NeZero.ne _) (quotient_ne hb)) (dvd_mul_right _ _)
    dsimp only at hh
    rw [newLength ha hb] at hh
    exact hh
  simp only [average,← sum_div,sum_sub_distrib,sum_add_distrib,f,pile]
  ring
theorem average_sum {ι : Type} {a b c d : ι → ℂ} {A B C D : ℂ}
    (ha : HasSum a A) (hb : HasSum b B) (hc : HasSum c C) (hd : HasSum d D) :
    HasSum (fun i => average (a i) (b i) (c i) (d i)) (average A B C D) :=
  (((ha.add hb).add hc).sub hd).div_const 2
theorem duality (h : Relates W H) (hW : Admissible W) (hH : ∀ p, Admissible (H p))
    (neg : Bool) (x t : ℝ) (sw : Summable (entry neg W x (t-Real.log level)))
    (sh : ∀ n p, Summable (entry n (H p) (3*t-x) (t-Real.log level))) :
    moment neg W x t = average
      (moment neg (H false) (3*t-x) t) (moment (!neg) (H false) (3*t-x) t)
      (moment neg (H true) (3*t-x) t) (moment (!neg) (H true) (3*t-x) t) := by
  have hs (n p : Bool) := family_sum (hH p) (sh n p)
  refine (family_sum hW sw).unique ?_
  exact (average_sum (hs neg false) (hs (!neg) false) (hs neg true) (hs (!neg) true)).congr_fun
    (fun k => by
      simp only [family]
      split
      · exact pile_eq h neg x t k
      simp [average])
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Changes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
variable {f g : ℝ → ℂ} {U V : Field2} {x r : ℝ}
def rate : ℝ := 1/24
def shiftErr (f : ℝ → ℂ) (w t : ℝ) := f (t+w)-E w*f t
def slow (f : ℝ → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖f t‖ ≤ C * Real.exp (rate*t)
def changes (U : Field2) :=
  ∀ z w : ℝ, slow (shiftErr (center U z) w)
theorem slow_sub (hf : slow f) (hg : slow g) : slow (fun t => f t-g t) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h t) (k t))
theorem slow_mul (u : ℂ) (hf : slow f) : slow (fun t => u*f t) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨‖u‖*C,by positivity,fun t => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)
theorem slow_avg {p q : ℝ → ℂ} (hf : slow f) (hg : slow g) (hp : slow p) (hq : slow q) :
    slow (fun t => average (f t) (g t) (p t) (q t)) := by
  have hh := slow_mul (1/2)
    (slow_sub (slow_sub (slow_sub hf (slow_mul (-1) hg)) (slow_mul (-1) hp)) hq)
  convert hh using 1
  funext t
  rw [average]
  ring
theorem changes.avg {P Q : Field2} (hf : changes U) (hg : changes V)
    (hp : changes P) (hq : changes Q) :
    changes (fun x t => average (U x t) (V x t) (P x t) (Q x t)) := by
  intro z w
  convert slow_avg (hf z w) (hg z w) (hp z w) (hq z w) using 1
  funext t
  simp only [shiftErr,center,average]
  ring
def fast (f : ℝ → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖f t‖ ≤ C * Real.exp ((rate-1)*t)
def rescale (f : ℝ → ℂ) (t : ℝ) := E (-t)*f t
lemma rescaled (hf : ∀ w, slow (shiftErr f w)) (w : ℝ) :
    fast (fun t => rescale f (t+w)-rescale f t) := by
  obtain ⟨C,hC,h⟩ := hf w
  refine ⟨C*Real.exp (-w),by positivity,fun t => ?_⟩
  have he : E (-(t+w))*E w = E (-t) := by rw [← E_add];ring_nf
  dsimp only
  rw [rescale,rescale,← he,mul_assoc,← mul_sub,norm_mul,E_norm]
  apply (mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,mul_assoc C,← Real.exp_add,← Real.exp_add]
  ring_nf
end GLPrime.Eisen.Higher.Paired
end
end

end Ogp01AnglesTypicalProof

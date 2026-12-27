import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneLink
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.FormSupport -/
section
/-! # Divisibility and two strict cuts for each rational argument -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S B R : ℝ} {s : Finset Point} {F : Point → ℂ} {N p : ℕ}

theorem dot_scale_row (u x : Point) (a : ℤ) :
    dot (a • u) x = a * dot u x := by simp [dot];ring

theorem Tests.support (h : Tests s F B) (hs : s ⊆ square S) {a : Form}
    (hu : size a.num ≤ R) (hn : 4*R*S ≤ N) (p : ℕ) :
    Tests (s.filter fun x => a.whole x ∧ a.centered p x) F (overhead N ^ 2 * B) := by
  let _ : NeZero a.den := ⟨a.positive.ne'⟩
  have hh (x : Point) (hx : x ∈ s) : 2*|dot a.num x| ≤ (N:ℤ) := by
    have H := dot_bound hu (size_le.mpr (hs hx))
    have ht : 2*|((dot a.num x:ℤ):ℝ)| ≤ N := by linarith
    exact_mod_cast ht
  have hm := h.modular a.num (0 : ZMod a.den)
  have hl := hm.narrow (u := (2:ℤ) • a.num) (M := N) (fun x hx => by
    rw [dot_scale_row,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact hh x (mem_filter.mp hx).1) ((p:ℤ)*a.den)
  have hr := hl.narrow (u := (-2:ℤ) • a.num) (M := N) (fun x hx => by
    rw [dot_scale_row,abs_mul,abs_neg,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact hh x (mem_filter.mp (mem_filter.mp hx).1).1) ((p:ℤ)*a.den)
  rw [overhead,pow_two,mul_assoc]
  convert hr using 1
  ext x
  rw [mem_filter]
  simp only [mem_filter,Form.whole,Form.centered,ZMod.intCast_zmod_eq_zero_iff_dvd,
    dot_scale_row]
  rw [show 2 * |dot a.num x| = |2*dot a.num x| by rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)],abs_lt]
  simp only [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

namespace Quad
variable (Q : Quad p)

def admissible (I : Finset (Fin 4)) (x : Point) :=
  ∀ i ∈ I, (Q.a i).whole x ∧ (Q.a i).centered p x

theorem on_subset (h : Tests s F B) (hs : s ⊆ square S) (hu : Q.Proper R)
    (hn : 4*R*S ≤ N) (I : Finset (Fin 4)) :
    Tests (s.filter (Q.admissible I)) F (overhead N ^ (2*I.card) * B) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : s.filter (Q.admissible ∅) = s := by ext x; simp [admissible]
    simpa [he] using h
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,mul_add,mul_one,add_comm,pow_add,mul_assoc]
    have H := ih.support (Subset.trans (filter_subset _ _) hs) (hu.numerators i) hn p
    convert H using 1
    ext x
    simp [admissible, and_assoc,and_left_comm,and_comm]

variable [Fact p.Prime]

def base (S : ℝ) :=
  (3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 (Q.f 0)

theorem tests (hu : Q.Proper R) (hs : 1 ≤ S) (hn : 4*R*S ≤ N) :
    Tests (square S) Q.weight (overhead N ^ 8 * Q.base S) := by
  intro t
  have H := Q.on_subset (Q.field_tests hu hs) Subset.rfl hu hn univ t
  have he : (∑ x ∈ square S, wave t x * Q.weight x) =
      ∑ x ∈ (square S).filter (Q.admissible univ), wave t x * Q.fieldWeight (red p x) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    · next h => rw [Q.field_eq hu (fun i => h i (mem_univ i))]
    · next h =>
      have hz : Q.weight x = 0 := by
        by_contra hh
        exact h (fun i _ => Q.active x hh i)
      rw [hz,mul_zero]
  rw [he]
  simpa only [base,card_univ,Fintype.card_fin] using H

theorem region {n : ℕ} (hu : Q.Proper R) (hs : 1 ≤ S) (hn : 4*R*S ≤ N)
    (hh : Region S N n s) :
    Tests s Q.weight (overhead N ^ (n+8) * Q.base S) := by
  rw [pow_add,mul_assoc]
  exact hh.price (Q.tests hu hs hn)

end Quad

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ResidueCost -/
section
/-! # Fourier expansion of an arbitrary periodic coefficient with linear cost in the modulus -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Periodic
variable {d : ℕ} [NeZero d]

def basisFn (j a : Residue d) : ℂ := ZMod.stdAddChar (dot j a)

theorem orthogonal (a b : Residue d) :
    ∑ j : Residue d, basisFn j a * conj (basisFn j b) =
      if a = b then (d:ℂ)^2 else 0 := by
  have he (j : Residue d) : basisFn j a * conj (basisFn j b) =
      ZMod.stdAddChar (j.1*(a.1-b.1)) * ZMod.stdAddChar (j.2*(a.2-b.2)) := by
    rw [basisFn,basisFn,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    unfold dot
    ring
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,FreeNumerator.char_orthogonal,sub_eq_zero,
    Prod.ext_iff]
  by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;> simp [h,k,sq]

def coef (f : Residue d → ℂ) (j : Residue d) : ℂ :=
  ∑ a, f a * basisFn j a

theorem inversion (f : Residue d → ℂ) (b : Residue d) :
    (∑ j, coef f j * conj (basisFn j b)) = f b * (d:ℂ)^2 := by
  simp only [coef,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← mul_sum,orthogonal]

theorem parseval (f : Residue d → ℂ) :
    (∑ j, ‖coef f j‖^2) = (d:ℝ)^2 * ∑ a, ‖f a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
  have he (j : Residue d) : coef f j * conj (coef f j) =
      ∑ a, conj (f a) * (coef f j * conj (basisFn j a)) := by
    have H : conj (coef f j) = ∑ a, conj (f a * basisFn j a) := by
      unfold coef
      exact map_sum _ _ _
    rw [H,mul_sum]
    exact sum_congr rfl fun a _ => by rw [map_mul]; ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,inversion,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

theorem mass {f : Residue d → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1) :
    ∑ j, ‖coef f j‖ ≤ (d:ℝ)^3 := by
  have hh : ∑ a, ‖f a‖^2 ≤ (d:ℝ)^2 := calc
    _ ≤ ∑ _ : Residue d, (1:ℝ) :=
      sum_le_sum fun a _ => pow_le_one₀ (norm_nonneg _) (hf a)
    _ = _ := by simp [Residue,ZMod.card,sq]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun j => ‖coef f j‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,parseval] at hc
  have he : (Fintype.card (Residue d):ℝ) = (d:ℝ)^2 := by simp [Residue,ZMod.card,sq]
  rw [he] at hc
  apply le_of_sq_le_sq _ (by positivity)
  exact hc.trans (calc
    _ ≤ (d:ℝ)^2*((d:ℝ)^2*(d:ℝ)^2) := by gcongr
    _ = _ := by ring)

def freq (j : Residue d) :=
  frequency (1,0) j.1 + frequency (0,1) j.2

theorem wave_eq (j : Residue d) (x : Point) :
    wave (freq j) x = conj (basisFn j (red d x)) := by
  rw [freq,wave_add,← mode_wave,← mode_wave,basisFn,← AddChar.map_neg_eq_conj]
  simp [Sampling.Arc.mode,red,dot,AddChar.map_add_eq_mul]
  exact mul_comm _ _

theorem test {f : Residue d → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1)
    {s : Finset Point} {F : Point → ℂ} {B : ℝ} (h : Tests s F B) :
    ‖∑ x ∈ s, f (red d x) * F x‖ ≤ (d:ℝ)*B := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos _
  have HE :
      (∑ x ∈ s, f (red d x) * F x) * (d:ℂ)^2 =
        ∑ j, coef f j * ∑ x ∈ s, wave (freq j) x * F x := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun x _ => ?_
    simp only [wave_eq,← mul_assoc,← sum_mul,inversion]
    ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  calc
    _ = ‖(∑ x ∈ s, f (red d x) * F x) * (d:ℂ)^2‖ := by simp
    _ ≤ ∑ j, ‖coef f j‖ * B := by
      rw [HE]
      exact (norm_sum_le _ _).trans <| sum_le_sum fun j _ =>
        (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
    _ ≤ (d:ℝ)^3 * B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mass hf) h.nonneg
    _ = _ := by ring

end Periodic

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FirstColumn -/
section
/-! # Removing primitivity on a finite set of nonzero columns -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open ArithmeticFunction
open scoped Moebius

variable {S : ℝ} {x : Point} {s : Finset Point} {b : ℕ}

def content (x : Point) := x.1.gcd x.2

theorem content_pos (hx : x ≠ 0) : 0 < content x := by
  apply Nat.pos_of_ne_zero
  intro he
  obtain ⟨hl,hr⟩ := Int.gcd_eq_zero_iff.mp he
  exact hx (Prod.ext hl hr)

theorem divides_iff : b ∣ content x ↔ (b:ℤ) ∣ x.1 ∧ (b:ℤ) ∣ x.2 := by
  rw [content,Int.gcd_eq_natAbs,Nat.dvd_gcd_iff,Int.natCast_dvd,Int.natCast_dvd]

theorem divides_split (h : b ∣ content x) : ∃ y : Point, (b:ℤ) • y = x := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩⟩ := divides_iff.mp h
  exact ⟨(a,c),Prod.ext ha.symm hc.symm⟩

theorem size_multiple (b : ℕ) (y : Point) :
    size ((b:ℤ) • y) = b * size y := by rw [size_mul]; simp

theorem divides_le (h : b ∣ content x) (hx : x ≠ 0) : (b:ℝ) ≤ size x := by
  obtain ⟨y,rfl⟩ := divides_split h
  rw [size_multiple]
  have hy : y ≠ 0 := by rintro rfl; simp at hx
  exact le_mul_of_one_le_right (by positivity) (size_one hy)

def divisible (s : Finset Point) (b : ℕ) := s.filter fun x => b ∣ content x

theorem divisible_card (hs : s ⊆ square S) (hb : 0 < b) (h : (b:ℝ) ≤ S) :
    ((divisible s b).card:ℝ) ≤ 9 * (S/b)^2 := by
  have hp : (0:ℝ) < b := by positivity
  refine le_trans ?_ (square_size ((one_le_div hp).mpr h))
  apply Nat.cast_le.mpr
  refine card_le_card_of_surjOn (fun y => (b:ℤ) • y) ?_
  intro x hx
  obtain ⟨hsx,hbx⟩ := mem_filter.mp hx
  obtain ⟨y,rfl⟩ := divides_split hbx
  refine ⟨y,size_le.mp ?_,rfl⟩
  rw [le_div_iff₀' hp,← size_multiple]
  exact size_le.mpr (hs hsx)

theorem Tests.divisible {B : ℝ} {F : Point → ℂ} (h : Tests s F B) (hb : 0 < b) :
    Tests (Columns.divisible s b) F B := by
  let _ : NeZero b := ⟨hb.ne'⟩
  have H := (h.modular (1,0) (0:ZMod b)).modular (0,1) (0:ZMod b)
  convert H using 1
  ext x
  rw [Columns.divisible,mem_filter,mem_filter,mem_filter,divides_iff]
  simp [dot,ZMod.intCast_zmod_eq_zero_iff_dvd,and_assoc]

theorem small_divisors (hs : s ⊆ square S) (hn : ∀ x ∈ s, x ≠ 0) (x : Point) (hx : x ∈ s) :
    ((Icc 1 ⌊S⌋₊).filter fun b => b ∣ content x) = (content x).divisors := by
  ext b
  rw [mem_filter,mem_Icc,Nat.mem_divisors]
  have hp := content_pos (hn x hx)
  exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
    Nat.le_floor ((divides_le h.1 (hn x hx)).trans (size_le.mpr (hs hx)))⟩,h.1⟩⟩

theorem remove_primitive (hs : s ⊆ square S) (hn : ∀ x ∈ s, x ≠ 0) (F : Point → ℂ) :
    ∑ x ∈ visible s, F x =
      ∑ b ∈ Icc 1 ⌊S⌋₊, (μ b : ℂ) * ∑ x ∈ divisible s b, F x := by
  simp only [visible,divisible,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := Icc _ _)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,← sum_mul,small_divisors hs hn x hx,FreeNumerator.mu_divisors]
  by_cases h : x.1.gcd x.2 = 1 <;> simp [primitive,Int.isCoprime_iff_gcd_eq_one,content,h]

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ReciprocalTail -/
section
/-! # A uniform split at a real cutoff in the sum over common divisors -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S A B C : ℝ} {M n : ℕ}

theorem telescope_step (h : 1 ≤ n) :
    (1:ℝ)/(n:ℝ)^2 ≤ (-2:ℝ)/((n+1:ℕ):ℝ) - (-2:ℝ)/n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  have hp : (0:ℝ) < n := by linarith
  push_cast
  field_simp
  linarith

theorem reciprocal_tail (ha : 0 < A) (M : ℕ) :
    ∑ i ∈ Ico (⌊A⌋₊+1) (M+1), (1:ℝ)/(i:ℝ)^2 ≤ 2/A := by
  by_cases hm : ⌊A⌋₊ ≤ M
  · have hl : A < ((⌊A⌋₊+1:ℕ):ℝ) := by simpa using Nat.lt_floor_add_one A
    refine le_trans (sum_le_sum (s := Ico (⌊A⌋₊+1) (M+1))
      (fun i hi => telescope_step (by obtain ⟨_,_⟩ := mem_Ico.mp hi;omega : 1 ≤ i))) ?_
    rw [sum_Ico_sub (fun k : ℕ => (-2:ℝ)/k) (Nat.succ_le_succ hm)]
    have hh : (-2:ℝ)/((M+1:ℕ):ℝ) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    rw [neg_div,neg_div,sub_neg_eq_add]
    refine le_trans (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))) ?_
    exact div_le_div_of_nonneg_left (by norm_num) ha hl.le
  · rw [Ico_eq_empty_of_le (by omega),sum_empty]
    positivity

theorem divisor_split (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C) (f : ℕ → ℝ)
    (h₁ : ∀ i ∈ Icc 1 M, f i ≤ B) (h₂ : ∀ i ∈ Icc 1 M, f i ≤ C/(i:ℝ)^2) :
    ∑ i ∈ Icc 1 M, f i ≤ A * B + C * (2/A) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 M) (fun i => i ≤ ⌊A⌋₊)]
  apply add_le_add
  · have sub : ((Icc 1 M).filter fun i => i ≤ ⌊A⌋₊) ⊆ Icc 1 ⌊A⌋₊ :=
      fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    refine (sum_le_sum (fun i hi => h₁ i (mem_filter.mp hi).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans
      (by simpa using Nat.floor_le ha.le)) hb
  · have he : ((Icc 1 M).filter fun i => ¬ i ≤ ⌊A⌋₊) = Ico (⌊A⌋₊+1) (M+1) := by
      ext k
      simp only [mem_filter,mem_Icc,mem_Ico]
      omega
    refine (sum_le_sum (fun i hi => h₂ i (mem_filter.mp hi).1)).trans ?_
    rw [he]
    simp_rw [show ∀ i : ℕ, C/(i:ℝ)^2 = C * (1/(i:ℝ)^2) from fun i => by ring]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (reciprocal_tail ha M) hc

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ConstantMode -/
section
/-! # The constant mode with primitivity and an arbitrary periodic coefficient -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open ArithmeticFunction
open scoped Moebius

variable {S A B R : ℝ} {M n d p : ℕ} [NeZero d] {s : Finset Point}
  {F : Point → ℂ} {g : Residue d → ℂ}

omit [NeZero d] in
theorem trivial_sum (s : Finset Point) (hg : ∀ a, ‖g a‖ ≤ 1) (hf : ∀ x, ‖F x‖ ≤ 1) :
    ‖∑ x ∈ s, g (red d x) * F x‖ ≤ (s.card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := s) (fun x _ =>
    (norm_mul (g (red d x)) (F x)).le.trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (hf _)))

theorem Tests.visible_sum (h : Tests s F B) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) (hs : s ⊆ square S) (hn : ∀ x ∈ s, x ≠ 0)
    (ha : 0 < A) :
    ‖∑ x ∈ visible s, g (red d x) * F x‖ ≤ A*(d*B) + 18*S^2/A := by
  have hp := h.nonneg
  let G (x : Point) := g (red d x)*F x
  let f (i : ℕ) := ‖∑ x ∈ Columns.divisible s i, G x‖
  change ‖∑ x ∈ visible s, G x‖ ≤ _
  rw [remove_primitive hs hn]
  refine le_trans (b := ∑ b ∈ Icc 1 ⌊S⌋₊, f b) ?_ ?_
  · refine (norm_sum_le _ _).trans (sum_le_sum (fun b _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (FreeNumerator.mu_bound b)
  rw [show 18*S^2/A = 9*S^2*(2/A) by ring]
  apply divisor_split ha (by positivity) (by positivity)
  · intro i hi
    exact Periodic.test hg (h.divisible (mem_Icc.mp hi).1)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hh : (i:ℝ) ≤ S := (Nat.cast_le.mpr hu).trans
      (Nat.floor_le (by by_contra! hS; rw [Nat.floor_of_nonpos hS.le] at hu; omega))
    rw [mul_div_assoc,← div_pow]
    exact (trivial_sum _ hg hf).trans (divisible_card hs hl hh)

variable [Fact p.Prime]

def budget (Q : Quad p) (S A : ℝ) (M n d : ℕ) :=
  A * (d * (overhead M ^ (n+8) * Q.base S)) + 18*S^2/A

/-- Uniform in the cuts and the coefficient. It is also valid for $d=1$. -/
theorem Quad.constant {Q : Quad p} (h : Q.Proper R) (hs : 1 ≤ S)
    (hc : 4*R*S ≤ M) (hr : Region S M n s) (hn : ∀ x ∈ s, x ≠ 0)
    (hg : ∀ a, ‖g a‖ ≤ 1) (ha : 0 < A) :
    ‖∑ x ∈ visible s, g (red d x) * Q.weight x‖ ≤ budget Q S A M n d :=
  (Q.region h hs hc hr).visible_sum Q.bound hg hr.inside hn ha

end Columns

end Plane

end
end
end Complements
end

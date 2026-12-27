import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticWords
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticStep

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from WordLengths and LowPowers in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Fourier coefficient domination of finite matrix symbols. Products of
symbols are controlled entry by entry by the convolution of their
nonnegative majorants. The matrices need not commute.
-/

namespace Qrt2.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

/-- The complex number b is real and bounds the modulus of a. -/
structure Cap (a b : ℂ) : Prop where
  val : (b.re:ℂ) = b
  le : ‖a‖ ≤ b.re

namespace Cap
variable {a b c d : ℂ}

theorem nn (h : Cap a b) : 0 ≤ b.re := (norm_nonneg _).trans h.le

theorem norm (h : Cap a b) : ‖b‖ = b.re := by
  calc
    ‖b‖ = ‖(b.re:ℂ)‖ := by rw [h.val]
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h.nn]

theorem of_real {r : ℝ} (h : ‖a‖ ≤ r) : Cap a (r:ℂ) := ⟨rfl,h⟩

theorem of_nn {r : ℝ} (h : 0 ≤ r) : Cap (r:ℂ) r := by
  apply of_real
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h]

theorem zero : Cap 0 0 := ⟨by simp,by simp⟩
theorem one : Cap 1 1 := ⟨by simp,by simp⟩

theorem right (h : Cap a b) : Cap b b := ⟨h.val,h.norm.le⟩

theorem trans (h : Cap a b) (k : Cap b c) : Cap a c :=
  ⟨k.val,h.le.trans ((Complex.re_le_norm _).trans k.le)⟩

theorem add (h : Cap a b) (k : Cap c d) : Cap (a+c) (b+d) := by
  have he : b+d = ((b.re+d.re:ℝ):ℂ) := by rw [Complex.ofReal_add,h.val,k.val]
  rw [he]
  exact of_real ((norm_add_le _ _).trans (add_le_add h.le k.le))

theorem mul (h : Cap a b) (k : Cap c d) : Cap (a*c) (b*d) := by
  have he : b*d = ((b.re*d.re:ℝ):ℂ) := by rw [Complex.ofReal_mul,h.val,k.val]
  rw [he]
  apply of_real
  rw [norm_mul]
  exact mul_le_mul h.le k.le (norm_nonneg _) h.nn

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, Cap (f i) (g i)) :
    Cap (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [Complex.re_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => (h i hi).val
  · rw [Complex.re_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).le)

theorem eq_zero (h : Cap a 0) : a = 0 :=
  norm_le_zero_iff.mp (by simpa using h.le)

end Cap

abbrev Symbol (Γ H : Type*) [AddCommGroup Γ] := AddChar Γ ℂ → Matrix H H ℂ

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ]
  {A B C D : Symbol Γ H}

/-- Entrywise inverse Fourier coefficient. -/
def coeff (A : Symbol Γ H) (g : Γ) (x y : H) :=
  synth (fun ξ => A ξ x y) g

def Major (A B : Symbol Γ H) : Prop :=
  ∀ g x y, Cap (coeff A g x y) (coeff B g x y)

theorem mean_apply {ι : Type*} (s : Finset ι) (A : ι → Matrix H H ℂ) (x y : H) :
    (𝔼 i ∈ s, A i) x y = 𝔼 i ∈ s, A i x y := by
  rw [expect, Matrix.smul_apply,Matrix.sum_apply]
  rfl

theorem coeff_mean (A : Symbol Γ H) (x y : H) :
    coeff A 0 x y = (𝔼 ξ, A ξ) x y := by
  simp [coeff,synth,mean_apply]

@[simp] theorem coeff_zero (g : Γ) (x y : H) : coeff 0 g x y = 0 := by simp [coeff,synth]

theorem coeff_one [DecidableEq H] (g : Γ) (x y : H) :
    coeff 1 g x y = if g = 0 ∧ x = y then 1 else 0 := by
  by_cases h : x = y
  · simp only [coeff,Pi.one_apply,Matrix.one_apply,ite_eq_left h]
    simp only [h,and_true]
    exact synth_one g
  · simp [coeff,synth,h]

theorem coeff_add (A B : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (A+B) g x y = coeff A g x y + coeff B g x y := by
  simp only [coeff,synth,Pi.add_apply,Matrix.add_apply,add_mul,expect_add_distrib]

theorem coeff_scale (a : ℂ) (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (a • A) g x y = a * coeff A g x y := by
  simp only [coeff,synth,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_expect]

theorem coeff_sum (s : Finset ι) (A : ι → Symbol Γ H) (g : Γ) (x y : H) :
    coeff (∑ i ∈ s, A i) g x y = ∑ i ∈ s, coeff (A i) g x y := by
  simp only [coeff,synth,Finset.sum_apply,Matrix.sum_apply,sum_mul,expect_sum_comm]

theorem coeff_mul [Fintype H] (A B : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (A*B) g x y = ∑ z, ∑ u, coeff A u x z * coeff B (g-u) z y := by
  have he (z : H) := synth_mul (fun ξ => A ξ x z) (fun ξ => B ξ z y) g
  simp only [coeff,synth,Pi.mul_apply,Matrix.mul_apply,sum_mul,expect_sum_comm]
  apply sum_congr rfl
  intro z _
  exact he z

namespace Major

theorem right (h : Major A B) : Major B B :=
  fun g x y => (h g x y).right

theorem trans (h : Major A B) (k : Major B C) : Major A C :=
  fun g x y => (h g x y).trans (k g x y)

theorem zero : Major (0 : Symbol Γ H) 0 := by
  intro g x y
  rw [coeff_zero]
  exact Cap.zero

theorem one [DecidableEq H] : Major (1 : Symbol Γ H) 1 := by
  intro g x y
  rw [coeff_one]
  split
  · exact Cap.one
  · exact Cap.zero

theorem add (h : Major A B) (k : Major C D) : Major (A+C) (B+D) := by
  intro g x y
  rw [coeff_add,coeff_add]
  exact (h g x y).add (k g x y)

theorem scale (h : Major A B) {a : ℝ} (ha : 0 ≤ a) : Major ((a:ℂ) • A) ((a:ℂ) • B) := by
  intro g x y
  rw [coeff_scale,coeff_scale]
  exact (Cap.of_nn ha).mul (h g x y)

theorem sum {s : Finset ι} {f g : ι → Symbol Γ H} (h : ∀ i ∈ s, Major (f i) (g i)) :
    Major (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro u x y
  rw [coeff_sum,coeff_sum]
  exact Cap.sum fun i hi => h i hi u x y

theorem mul [Fintype H] (h : Major A B) (k : Major C D) : Major (A*C) (B*D) := by
  intro g x y
  rw [coeff_mul,coeff_mul]
  exact Cap.sum fun z _ => Cap.sum fun u _ => (h u x z).mul (k (g-u) z y)

theorem pow [Fintype H] [DecidableEq H] (h : Major A B) (n : ℕ) :
    Major (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Major
end
end Qrt2.Small

end

section

/-!
Averaging over shifts multiplies each Fourier coefficient by the
corresponding scalar character average. This applies to any finite
mixture, including mixtures of different residue-character lines.
-/

namespace Qrt2.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ]
  {A B C : Symbol Γ H} {d e ε : ℝ}

def shift (ψ : AddChar Γ ℂ) (A : Symbol Γ H) : Symbol Γ H := fun ξ => A (ξ+ψ)

theorem coeff_shift (ψ : AddChar Γ ℂ) (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (shift ψ A) g x y = ψ g * coeff A g x y := by
  have he := Equiv.sum_comp (Equiv.addRight ψ)
    (fun ξ => A ξ x y * ξ (-g))
  simp only [coeff, synth, shift, expect_eq_sum_div_card]
  rw [← he,← mul_div_assoc,mul_sum]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro ξ _
  change _ = ψ g * (A (ξ + ψ) x y * (ξ+ψ) (-g))
  rw [AddChar.add_apply]
  rw [show ψ g * (A (ξ+ψ) x y * (ξ (-g) * ψ (-g))) =
    A (ξ+ψ) x y * ξ (-g) * (ψ g * ψ (-g)) by ring,
    ← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,mul_one]

def multiplier (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ) (g : Γ) :=
  ∑ i ∈ s, (w i:ℂ) * p i g

def mix (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ) (A : Symbol Γ H) :
    Symbol Γ H := ∑ i ∈ s, (w i:ℂ) • shift (p i) A

theorem coeff_mix (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ)
    (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (mix s p w A) g x y = multiplier s p w g * coeff A g x y := by
  rw [mix, coeff_sum, multiplier,sum_mul]
  simp only [coeff_scale, coeff_shift,mul_assoc]

omit [Fintype Γ] in
theorem multiplier_zero {s : Finset ι} (p : ι → AddChar Γ ℂ) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) : multiplier s p w 0 = 1 := by
  simp [multiplier,← Complex.ofReal_sum,hw]

theorem point_mean {A : Symbol Γ H} (hn : ∀ g, g ≠ 0 → ∀ x y, coeff A g x y = 0)
    (ξ : AddChar Γ ℂ) : A ξ = 𝔼 ψ, A ψ := by
  apply Matrix.ext
  intro x y
  rw [← coeff_mean]
  have he : (∑ g, coeff A g x y * ξ g) = A ξ x y := wave_synth (fun ψ => A ψ x y) ξ
  rw [← he,sum_eq_single 0]
  · rw [AddChar.map_zero_eq_one,mul_one]
  · exact fun g _ h => by rw [hn g h,zero_mul]
  · simp

variable {s : Finset ι} {p : ι → AddChar Γ ℂ} {w : ι → ℝ}

theorem mix_eq_mean (hw : ∑ i ∈ s, w i = 1)
    (hz : ∀ g, g ≠ 0 → ∀ x y, coeff A g x y ≠ 0 → multiplier s p w g = 0)
    (ξ : AddChar Γ ℂ) : mix s p w A ξ = 𝔼 ψ, A ψ := by
  have h : ∀ g, g ≠ 0 → ∀ x y, coeff (mix s p w A) g x y = 0 := by
    intro g hg x y
    rw [coeff_mix]
    by_cases he : coeff A g x y = 0
    · rw [he,mul_zero]
    · rw [hz g hg x y he,zero_mul]
  rw [point_mean h]
  apply Matrix.ext
  intro x y
  rw [← coeff_mean,← coeff_mean,coeff_mix,multiplier_zero _ hw,one_mul]

variable [DecidableEq H]

/-- Bound for the diagonal and exact vanishing off the diagonal after averaging. -/
def MeanCap (A : Symbol Γ H) (d : ℝ) : Prop :=
  ∀ x y, ‖coeff A 0 x y‖ ≤ if x = y then d else 0

theorem MeanCap.mono (h : MeanCap A d) (he : d ≤ e) : MeanCap A e := by
  intro x y
  exact (h x y).trans (by split <;> simp [he])

theorem MeanCap.of_major (h : MeanCap B d) (hh : Major A B) : MeanCap A d := by
  intro x y
  exact (hh 0 x y).le.trans ((Complex.re_le_norm _).trans (h x y))

theorem MeanCap.add (h : MeanCap A d) (k : MeanCap B e) : MeanCap (A+B) (d+e) := by
  intro x y
  rw [coeff_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (h x y) (k x y)).trans
  split <;> simp

theorem MeanCap.scale (h : MeanCap A d) (he : 0 ≤ e) : MeanCap ((e:ℂ) • A) (e*d) := by
  intro x y
  rw [coeff_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  apply (mul_le_mul_of_nonneg_left (h x y) he).trans
  split <;> simp

theorem MeanCap.sum {f : ι → Symbol Γ H} {b : ι → ℝ} (h : ∀ i ∈ s, MeanCap (f i) (b i)) :
    MeanCap (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  intro x y
  rw [coeff_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i hi => h i hi x y).trans
  by_cases he : x = y <;> simp [he]

theorem MeanCap.zero : MeanCap (0 : Symbol Γ H) 0 := by
  intro x y
  simp

theorem MeanCap.one : MeanCap (1 : Symbol Γ H) 1 := by
  intro x y
  rw [coeff_one]
  by_cases he : x = y <;> simp [he]

theorem Major.averaged (h : Major A B) (he : 0 ≤ ε)
    (hm : MeanCap A d) (hw : ∑ i ∈ s, w i = 1)
    (hh : ∀ g, g ≠ 0 → ∀ x y, coeff B g x y ≠ 0 → ‖multiplier s p w g‖ ≤ ε) :
    Major (mix s p w A) ((d:ℂ) • (1 : Symbol Γ H) + (ε:ℂ) • B) := by
  intro g x y
  rw [coeff_mix,coeff_add,coeff_scale,coeff_scale, coeff_one]
  by_cases hg : g = 0
  · subst g
    rw [multiplier_zero _ hw,one_mul]
    have hz : Cap (coeff A 0 x y) ((d:ℂ) * if (0:Γ) = 0 ∧ x = y then 1 else 0) := by
      have hh' := Cap.of_real (hm x y)
      by_cases hxy : x = y <;> simpa [hxy] using hh'
    have hh' : Cap 0 ((ε:ℂ) * coeff B 0 x y) :=
      by simpa only [zero_mul] using (show Cap 0 (ε:ℂ) from Cap.of_real (by simpa using he)).mul (h.right 0 x y)
    simpa only [add_zero] using hz.add hh'
  simp only [hg,false_and,ite_false,mul_zero,zero_add]
  by_cases hz : coeff B g x y = 0
  · have hz' := (show Cap (coeff A g x y) 0 from hz ▸ h g x y).eq_zero
    rw [hz,hz',mul_zero,mul_zero]
    exact Cap.zero
  exact (Cap.of_real (hh g hg x y hz)).mul (h g x y)

end
end Qrt2.Small

end

section

/-!
The zero coefficient of a mixed product is bounded using the moments of
one uncompressed symbol. At each stage we only retain the running exponent
of that symbol. The scalar binomial factor accounts for the zero blocks.
-/

namespace Qrt2.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H ι ι' : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype H] [DecidableEq H]
  {D A : Symbol Γ H} {d e R : ℝ} {n l : ℕ} {s : Finset ι} {u : ι → ℕ} {c : ι → ℝ}

/-- An arbitrary positive mixture of even powers. -/
def blend (s : Finset ι) (u : ι → ℕ) (c : ι → ℝ) (D : Symbol Γ H) :=
  ∑ i ∈ s, (c i:ℂ) • D^(2*u i)

theorem Major.blend (h : Major D D) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Major (blend s u c D) (blend s u c D) :=
  Major.sum fun i hi => (h.pow _).scale (hc i hi)

theorem extend_powers (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e) (a b : ℕ) (hab : b+a*l ≤ n*l) :
    MeanCap (D^(2*b) * ((d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D)^a)
      (R^b * (d + e * (∑ i ∈ s, c i * R^(u i)))^a) := by
  induction a generalizing b with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,mul_one]
    exact hD _ (by omega)
  | succ a ih =>
    rw [Nat.succ_mul] at hab
    let B := (d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D
    let r := d + e * ∑ i ∈ s, c i * R^(u i)
    have h₁ : MeanCap ((d:ℂ) • (D^(2*b) * B^a)) (d * (R^b * r^a)) :=
      (ih b (by omega)).scale hd
    have h₂ : MeanCap ((e:ℂ) • (D^(2*b) * blend s u c D * B^a))
        (e * (∑ i ∈ s, c i * (R^(b+u i) * r^a))) := by
      apply MeanCap.scale _ he
      unfold blend
      rw [Finset.mul_sum,Finset.sum_mul]
      apply MeanCap.sum
      intro i hi
      rw [mul_smul_comm,smul_mul_assoc,← pow_add,← Nat.mul_add]
      exact (ih (b+u i) (by have := hu _ hi; omega)).scale (hc _ hi)
    rw [pow_succ',← mul_assoc,mul_add,add_mul,mul_smul_comm,mul_one,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
    apply (h₁.add h₂).mono
    apply le_of_eq
    change d * (R^b * r^a) + e * (∑ i ∈ s, c i * (R^(b+u i) * r^a)) = R^b * r^(a+1)
    rw [show (∑ i ∈ s, c i * (R^(b+u i) * r^a)) =
      (∑ i ∈ s, c i * R^(u i)) * (R^b * r^a) from by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [pow_add]
        ring]
    rw [pow_succ]
    unfold r
    ring

theorem blend_power_bound (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : Major A ((d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D)) :
    MeanCap (A^n) ((d + e * (∑ i ∈ s, c i * R^(u i)))^n) := by
  apply MeanCap.of_major _ (h.pow _)
  simpa only [Nat.mul_zero,pow_zero,one_mul] using
    extend_powers hD hc hu hd he n 0 (by omega)

theorem blend_support {g : Γ} {x y : H} (h : coeff (blend s u c D) g x y ≠ 0) :
    ∃ i ∈ s, coeff (D^(2*u i)) g x y ≠ 0 := by
  by_contra! hn
  apply h
  rw [blend,coeff_sum]
  exact sum_eq_zero fun i hi => by rw [coeff_scale,hn i hi,mul_zero]

variable {t : Finset ι'} {p : ι' → AddChar Γ ℂ} {w : ι' → ℝ}

theorem secondary_estimate (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e) (ha : MeanCap A d)
    (h : Major A (blend s u c D))
    (hw : ∑ i ∈ t, w i = 1)
    (hh : ∀ i ∈ s, ∀ g, g ≠ 0 → ∀ x y, coeff (D^(2*u i)) g x y ≠ 0 →
      ‖multiplier t p w g‖ ≤ e) :
    MeanCap ((mix t p w A)^n) ((d + e * (∑ i ∈ s, c i * R^(u i)))^n) := by
  apply blend_power_bound hD hc hu hd he
  apply h.averaged he ha hw
  intro g hg x y hy
  obtain ⟨i,hi,hc'⟩ := blend_support hy
  exact hh i hi g hg x y hc'

end
end Qrt2.Small

end
section

/-!
The full and compressed one-step symbols. The character uses the positive
sign, and the translation acts on functions by evaluating at x plus the
given displacement.
-/

namespace Qrt2.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H U : Type*} [AddCommGroup Γ]
  [DecidableEq H] [Fintype H] {B C : Finset H}

def gate (Γ : Type*) [AddCommGroup Γ] (B : Finset H) : Symbol Γ H :=
  fun _ => Matrix.diagonal (fun x => if x ∈ B then 1 else 0)

theorem gate_mul_apply (A : Symbol Γ H) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H) :
    (gate Γ B * A) ξ x y = if x ∈ B then A ξ x y else 0 := by
  rw [Pi.mul_apply,gate,Matrix.diagonal_mul]
  split <;> simp

theorem mul_gate_apply (A : Symbol Γ H) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H) :
    (A * gate Γ B) ξ x y = if y ∈ B then A ξ x y else 0 := by
  rw [Pi.mul_apply,gate,Matrix.mul_diagonal]
  split <;> simp

@[simp] theorem gate_univ : gate Γ (univ : Finset H) = 1 := by
  funext ξ
  simp [gate,Matrix.diagonal_one]

theorem gate_gate (B : Finset H) : gate Γ B * gate Γ B = gate Γ B := by
  funext ξ
  apply Matrix.ext
  intro x y
  rw [gate_mul_apply]
  by_cases hx : x ∈ B <;> simp [gate,hx,Matrix.diagonal_apply]

omit [Fintype H] in
theorem gate_hermitian (B : Finset H) (ξ : AddChar Γ ℂ) : (gate Γ B ξ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [gate]
  · simp [gate,h,Ne.symm h]

theorem gate_major [Fintype Γ] (h : B ⊆ C) : Major (gate Γ B) (gate Γ C) := by
  intro g x y
  have he (B : Finset H) : coeff (gate Γ B) g x y =
      if x ∈ B then coeff 1 g x y else 0 := by
    rw [← mul_one (gate Γ B)]
    by_cases hx : x ∈ B
    · simp only [coeff,gate_mul_apply,ite_eq_left hx]
    · simp [coeff,gate_mul_apply,hx,synth]
  rw [he,he]
  by_cases hx : x ∈ B
  · rw [ite_eq_left hx,ite_eq_left (h hx)]
    exact Major.one g x y
  rw [ite_eq_right hx,coeff_one]
  split_ifs <;> first | exact Cap.zero | exact ⟨by simp,by simp⟩

variable [AddCommGroup H]

structure Steps (Γ H U : Type*) [AddCommGroup Γ] [AddCommGroup H] where
  val : U → Triple
  freq : Triple →+ Γ
  tag : Triple →+ H

namespace Steps
variable (S : Steps Γ H U) [Fintype U]

def jump (a : ℝ) (u : U) : Symbol Γ H :=
  fun ξ => Matrix.of fun x y =>
    if x + S.tag (S.val u) = y then (a:ℂ) * ξ (S.freq (S.val u)) else 0

def full (a : ℝ) : Symbol Γ H := ∑ u, S.jump a u

def restrict (a : ℝ) (B : Finset H) := gate Γ B * S.full a * gate Γ B

omit [Fintype H] in
theorem full_apply (a : ℝ) (ξ : AddChar Γ ℂ) (x y : H) :
    S.full a ξ x y = ∑ u, if x + S.tag (S.val u) = y then
      (a:ℂ) * ξ (S.freq (S.val u)) else 0 := by
  simp only [full,jump,Finset.sum_apply,Matrix.sum_apply,Matrix.of_apply]

theorem restrict_apply (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H) :
    S.restrict a B ξ x y =
      if x ∈ B ∧ y ∈ B then S.full a ξ x y else 0 := by
  rw [restrict,mul_gate_apply,gate_mul_apply]
  split_ifs <;> tauto

@[simp] theorem restrict_univ (a : ℝ) : S.restrict a univ = S.full a := by
  rw [restrict,gate_univ,one_mul,mul_one]

theorem restrict_gate (a : ℝ) (B : Finset H) :
    S.restrict a B * gate Γ B = S.restrict a B := by
  rw [restrict,mul_assoc,gate_gate]

theorem gate_restrict (a : ℝ) (B : Finset H) :
    gate Γ B * S.restrict a B = S.restrict a B := by
  rw [restrict,← mul_assoc,← mul_assoc,gate_gate]

omit [Fintype U] [Fintype H] in
theorem coeff_jump [Fintype Γ] (a : ℝ) (u : U) (g : Γ) (x y : H) :
    coeff (S.jump a u) g x y =
      if x + S.tag (S.val u) = y ∧ S.freq (S.val u) = g then (a:ℂ) else 0 := by
  by_cases he : x + S.tag (S.val u) = y
  · simp only [coeff,synth,jump,Matrix.of_apply,he,ite_true,true_and,mul_assoc,
      ← AddChar.map_add_eq_mul,← mul_expect, AddChar.expect_apply_eq_ite,
      ← sub_eq_add_neg, sub_eq_zero]
    split <;> simp
  · simp [coeff,synth,jump,he]

omit [Fintype H] in
theorem full_major [Fintype Γ] {a : ℝ} (ha : 0 ≤ a) : Major (S.full a) (S.full a) := by
  apply Major.sum
  intro u _ g x y
  rw [S.coeff_jump]
  split
  · exact Cap.of_nn ha
  · exact Cap.zero

theorem restrict_major [Fintype Γ] {a : ℝ} (ha : 0 ≤ a) (h : B ⊆ C) :
    Major (S.restrict a B) (S.restrict a C) :=
  ((gate_major h).mul (S.full_major ha)).mul (gate_major h)

theorem restrict_le [Fintype Γ] {a : ℝ} (ha : 0 ≤ a) (B : Finset H) :
    Major (S.restrict a B) (S.full a) := by
  simpa only [restrict_univ] using S.restrict_major ha (subset_univ B)

def Symmetric (S : Steps Γ H U) : Prop :=
  ∃ e : Equiv.Perm U, ∀ u, S.val (e u) = -S.val u

omit [Fintype H] in
theorem full_hermitian [Fintype Γ] (hs : S.Symmetric) (a : ℝ) (ξ : AddChar Γ ℂ) :
    (S.full a ξ).IsHermitian := by
  obtain ⟨e,he⟩ := hs
  apply Matrix.IsHermitian.ext
  intro x y
  rw [full_apply,full_apply,star_sum]
  apply Fintype.sum_equiv e
  intro u
  have hxy : x + -S.tag (S.val u) = y ↔ y + S.tag (S.val u) = x := by
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add,eq_comm]
  simp only [he,map_neg,hxy,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  split <;> simp

theorem restrict_hermitian [Fintype Γ] (hs : S.Symmetric)
    (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) : (S.restrict a B ξ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [restrict_apply,and_comm (a:=y ∈ B)]
  split
  · exact Matrix.IsHermitian.ext_iff.mp (S.full_hermitian hs a ξ) x y
  · simp

end Steps
end
end Qrt2.Small

end

section

/-!
Expansion by ordered words, with a region constraint at every visited
site. A terminal gate gives the same convention for the empty word.
-/

namespace Qrt2.Small.Steps
open Finset CubicCount
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H U : Type*} [AddCommGroup Γ] [AddCommGroup H]
  [Nonempty U] {n : ℕ} (S : Steps Γ H U)

def total (w : Fin n → U) := ∑ i, S.val (w i)

def pass (B : Finset H) (x : H) (w : Fin n → U) : Prop :=
  ∀ j ≤ n, x + (∑ i ∈ range j, S.tag (S.val (atRank (Equiv.refl _) i w))) ∈ B

omit [Nonempty U] in
theorem total_cons (u : U) (w : Fin n → U) :
    S.total ((Fin.cons (α := fun _ => U) u w)) = S.val u + S.total w := by
  rw [total,Fin.sum_univ_succ]
  simp [total]

omit [Nonempty U] in
theorem total_zero (w : Fin 0 → U) : S.total w = 0 := by simp [total]

theorem total_eq (w : Fin n → U) :
    S.total w = ∑ i ∈ range n, S.val (atRank (Equiv.refl _) i w) := by
  rw [← Fin.sum_univ_eq_sum_range,total]
  exact sum_congr rfl fun i _ => by rw [atRank_lt _ _ i.isLt]; rfl

theorem pass_start {B : Finset H} {x : H} {w : Fin n → U} (h : S.pass B x w) :
    x ∈ B := by simpa using h 0 (Nat.zero_le _)

theorem pass_zero (B : Finset H) (x : H) (w : Fin 0 → U) :
    S.pass B x w ↔ x ∈ B := by simp [pass]

theorem pass_cons (B : Finset H) (x : H) (u : U) (w : Fin n → U) :
    S.pass B x ((Fin.cons (α := fun _ => U) u w)) ↔ x ∈ B ∧ S.pass B (x+S.tag (S.val u)) w := by
  have hj (j : ℕ) (h : j ≤ n) :
      x + (∑ i ∈ range (j+1), S.tag (S.val (atRank (Equiv.refl _) i ((Fin.cons (α := fun _ => U) u w))))) =
      x + S.tag (S.val u) + (∑ i ∈ range j, S.tag (S.val (atRank (Equiv.refl _) i w))) := by
    rw [sum_range_succ',atRank_lt _ _ (Nat.zero_lt_succ _),Equiv.refl_apply,
      show (Fin.cons (α := fun _ => U) u w) ⟨0,Nat.zero_lt_succ _⟩ = u by rfl, add_comm _ (S.tag (S.val u)), ← add_assoc]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h' := (mem_range.mp hi).trans_le h
    rw [atRank_lt _ _ (Nat.succ_lt_succ h'),atRank_lt _ _ h',Equiv.refl_apply,Equiv.refl_apply]
    exact congrArg S.tag (congrArg S.val (Fin.cons_succ (α := fun _ => U) u w ⟨i,h'⟩))
  constructor
  · intro ha
    exact ⟨S.pass_start ha,fun j h => hj _ h ▸ ha (j+1) (Nat.succ_le_succ h)⟩
  rintro ⟨hx,hw⟩ (_|j) hj'
  · simpa using hx
  · rw [hj j (Nat.le_of_succ_le_succ hj')]
    exact hw _ (Nat.le_of_succ_le_succ hj')

def path (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H) (w : Fin n → U) :=
  if S.pass B x w ∧ x+S.tag (S.total w) = y then (a:ℂ)^n * ξ (S.freq (S.total w)) else 0

theorem path_cons [DecidableEq H] (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H)
    (u : U) (w : Fin n → U) :
    S.path a B ξ x y ((Fin.cons (α := fun _ => U) u w)) =
      (if x ∈ B ∧ x+S.tag (S.val u) ∈ B then (a:ℂ) * ξ (S.freq (S.val u)) else 0) *
        S.path a B ξ (x+S.tag (S.val u)) y w := by
  rw [path,pass_cons,total_cons,map_add,map_add,← add_assoc,
    AddChar.map_add_eq_mul,pow_succ',path]
  by_cases hp : S.pass B (x+S.tag (S.val u)) w
  · have ht := S.pass_start hp
    simp only [hp,ht,and_true,true_and]
    split_ifs <;> first | tauto | ring
  · simp [hp]

variable [DecidableEq H] [Fintype H] [Fintype U]

omit [Nonempty U] in
theorem restrict_action (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H)
    (A : Matrix H H ℂ) :
    (S.restrict a B ξ * A) x y =
    ∑ u, (if x ∈ B ∧ x+S.tag (S.val u) ∈ B then (a:ℂ) * ξ (S.freq (S.val u)) else 0) *
      A (x+S.tag (S.val u)) y := by
  have he (z : H) : S.restrict a B ξ x z * A z y =
      ∑ u, if x+S.tag (S.val u) = z then
        (if x ∈ B ∧ z ∈ B then (a:ℂ) * ξ (S.freq (S.val u)) else 0) * A z y else 0 := by
    rw [restrict_apply, full_apply]
    by_cases h : x ∈ B ∧ z ∈ B
    · simp only [h,true_and,ite_true,sum_mul,ite_mul,zero_mul]
    · simp [h]
  rw [Matrix.mul_apply]
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]

theorem expansion (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H) (n : ℕ) :
    ((S.restrict a B)^n * gate Γ B) ξ x y =
      ∑ w : Fin n → U, S.path a B ξ x y w := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_mul]
    simp only [path, total_zero,pass_zero,map_zero,add_zero,pow_zero,
      AddChar.map_zero_eq_one,mul_one,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,one_smul,gate,Matrix.diagonal_apply]
    split_ifs <;> tauto
  | succ n ih =>
    rw [pow_succ',mul_assoc,Pi.mul_apply,restrict_action]
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => U)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    rw [ih,mul_sum]
    apply sum_congr rfl
    exact fun w _ => (S.path_cons a B ξ x y u w).symm

theorem full_expansion (a : ℝ) (ξ : AddChar Γ ℂ) (x y : H) (n : ℕ) :
    ((S.full a)^n) ξ x y = ∑ w : Fin n → U, S.path a univ ξ x y w := by
  simpa only [gate_univ,restrict_univ,mul_one] using S.expansion a univ ξ x y n

theorem restrict_expansion (a : ℝ) (B : Finset H) (ξ : AddChar Γ ℂ) (x y : H) (hn : 0 < n) :
    ((S.restrict a B)^n) ξ x y = ∑ w : Fin n → U, S.path a B ξ x y w := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh := S.expansion a B ξ x y (m+1)
  rwa [pow_succ,mul_assoc,restrict_gate,← pow_succ] at hh

end
end Qrt2.Small.Steps

end

section

/-!
The Fourier coefficients of the finite matrix walk count paths.
The zero coefficient counts precisely the closed paths, provided
that the grid is injective on the relevant sums at zero.
-/

namespace Qrt2.Small.Steps
open Finset Fejer CubicCount
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H U : Type*} [AddCommGroup Γ] [AddCommGroup H]
  [Nonempty U] {n l : ℕ} (S : Steps Γ H U)

def NoWrap (l : ℕ) : Prop :=
  ∀ n ≤ l, ∀ w : Fin n → U, S.freq (S.total w) = 0 → S.total w = 0

variable [Fintype U]

def loops (n : ℕ) := univ.filter fun w : Fin n → U => S.total w = 0

omit [Nonempty U] in
theorem mem_loops {w : Fin n → U} : w ∈ S.loops n ↔ S.total w = 0 := by
  simp [loops]

variable [Fintype Γ]

omit [Fintype U] in
theorem synth_path (a : ℝ) (B : Finset H) (g : Γ) (x y : H) (w : Fin n → U) :
    synth (fun ξ => S.path a B ξ x y w) g =
      if S.pass B x w ∧ x + S.tag (S.total w) = y ∧ S.freq (S.total w) = g
      then (a:ℂ)^n else 0 := by
  by_cases hh : S.pass B x w ∧ x + S.tag (S.total w) = y
  · simp only [synth,path,ite_eq_left hh,mul_assoc,← AddChar.map_add_eq_mul,
      ← mul_expect,AddChar.expect_apply_eq_ite,← sub_eq_add_neg,sub_eq_zero]
    simp [hh.1,hh.2]
  · rw [ite_eq_right (show ¬(S.pass B x w ∧ x + S.tag (S.total w) = y ∧ S.freq (S.total w) = g) from fun h => hh ⟨h.1,h.2.1⟩)]
    simp [synth,path,hh]

theorem coeff_expansion {a : ℝ} {A : Symbol Γ H} {B : Finset H} {x y : H}
    (he : ∀ ξ, A ξ x y = ∑ w : Fin n → U, S.path a B ξ x y w) (g : Γ) :
    coeff A g x y = ∑ w : Fin n → U,
      if S.pass B x w ∧ x+S.tag (S.total w) = y ∧ S.freq (S.total w) = g
      then (a:ℂ)^n else 0 := by
  simp only [coeff,he,← S.synth_path,synth,sum_mul,expect_sum_comm]

variable [DecidableEq H]

theorem loop_coeff {a : ℝ} {A : Symbol Γ H} {B : Finset H} {x y : H}
    (he : ∀ ξ, A ξ x y = ∑ w : Fin n → U, S.path a B ξ x y w)
    (hw : S.NoWrap l) (hn : n ≤ l) :
    coeff A 0 x y = if x = y then
      (a:ℂ)^n * (((S.loops n).filter (S.pass B x)).card:ℂ) else 0 := by
  rw [S.coeff_expansion he]
  have h (w : Fin n → U) : S.freq (S.total w) = 0 ↔ S.total w = 0 :=
    ⟨hw n hn w,fun h => by rw [h,map_zero]⟩
  by_cases hxy : x = y
  · rw [ite_eq_left hxy]
    calc
      _ = ∑ _w ∈ (S.loops n).filter (S.pass B x), (a:ℂ)^n := by
        rw [sum_filter,loops,sum_filter]
        apply sum_congr rfl
        intro w _
        by_cases hc : S.total w = 0
        · simp [hc,hxy]
        · simp [h,hc]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  · rw [ite_eq_right hxy]
    apply sum_eq_zero
    intro w _
    by_cases hc : S.total w = 0
    · simp [hc,hxy]
    · simp [h,hc]

variable [Fintype H]

theorem full_coeff (a : ℝ) (x y : H) (hw : S.NoWrap l) (hn : n ≤ l) :
    coeff (S.full a ^ n) 0 x y =
      if x = y then (a:ℂ)^n * ((S.loops n).card:ℂ) else 0 := by
  rw [S.loop_coeff (fun ξ => S.full_expansion a ξ x y n) hw hn]
  have h : (S.loops n).filter (S.pass univ x) = S.loops n := by
    ext w
    simp [pass]
  rw [h]

theorem full_support (a : ℝ) {x y : H} {g : Γ} (he : coeff (S.full a ^ n) g x y ≠ 0) :
    ∃ w : Fin n → U, S.freq (S.total w) = g := by
  by_contra! hh
  apply he
  rw [S.coeff_expansion (fun ξ => S.full_expansion a ξ x y n)]
  exact sum_eq_zero fun w _ => ite_eq_right fun hw => hh w hw.2.2

theorem restrict_coeff (a : ℝ) (B : Finset H) (x y : H)
    (hw : S.NoWrap l) (hn : n ≤ l) (hp : 0 < n) :
    coeff (S.restrict a B ^ n) 0 x y =
      if x = y then (a:ℂ)^n * (((S.loops n).filter (S.pass B x)).card:ℂ) else 0 :=
  S.loop_coeff (fun ξ => S.restrict_expansion a B ξ x y hp) hw hn

variable {q s k : ℕ} {a t : ℝ}

omit [Fintype Γ] [DecidableEq H] [Fintype H] in
theorem loops_total {w : Fin n → U} (h : w ∈ S.loops n) :
    ∑ i ∈ range n, S.val (atRank (Equiv.refl _) i w) = 0 := by
  rw [← S.total_eq]
  exact (S.mem_loops).mp h

theorem full_mean (ha : 0 ≤ a) (hw : S.NoWrap l) (hn : n ≤ l)
    (hW : Word.Window t q S.val) (hg : Word.scaleGood t q)
    (hb : Word.Budget l q s (Fintype.card U)) (hk : n = 2*k) :
    MeanCap (S.full a ^ n) ((64 * a^2 * Fintype.card U * ((n:ℝ)+1))^k) := by
  intro x y
  rw [S.full_coeff a x y hw hn]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy,ite_eq_left hxy,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ha,Complex.norm_natCast]
    exact hW.raw (X:=fun i w => atRank (Equiv.refl _) i w)
      hg hb hn a hk (fun _ _ _ _ => atRank_injective _)
      (fun _ hw' => S.loops_total hw')
  · simp [hxy]

theorem full_mean_up_to (ha : 0 ≤ a) (hw : S.NoWrap l)
    (hW : Word.Window t q S.val) (hg : Word.scaleGood t q)
    (hb : Word.Budget l q s (Fintype.card U)) (hn : 2*k ≤ l) :
    MeanCap (S.full a ^ (2*k)) ((64 * a^2 * Fintype.card U * ((l:ℝ)+1))^k) := by
  apply (S.full_mean ha hw hn hW hg hb rfl).mono
  gcongr

theorem diag_coeff_norm (ha : 0 ≤ a) (B : Finset H) (x : H)
    (hw : S.NoWrap l) (hn : n ≤ l) (hp : 0 < n) :
    ‖coeff (S.restrict a B ^ n) 0 x x‖ =
      a^n * (((S.loops n).filter (S.pass B x)).card:ℝ) := by
  rw [S.restrict_coeff a B x x hw hn hp,ite_eq_left rfl,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,Complex.norm_natCast]

omit [Fintype Γ] [DecidableEq H] in
theorem count_starts (B : Finset H) (n : ℕ) :
    (∑ x, (((S.loops n).filter (S.pass B x)).card:ℝ)) =
      ∑ w ∈ S.loops n, ((univ.filter fun x => S.pass B x w).card:ℝ) := by
  simp only [card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]

end
end Qrt2.Small.Steps

namespace Qrt2.Small
open Finset CubicCount
open scoped Classical BigOperators
noncomputable section

variable {Γ H U ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype H]

def diagMean (A : Symbol Γ H) :=
  (∑ x, ‖coeff A 0 x x‖)/(Fintype.card H : ℝ)

variable [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [Fintype U] [Nonempty U]

def safe (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Fintype (K i)] :=
  univ.filter fun x : (∀ i, K i) => ∀ i, x i ≠ 0

variable (S : Steps Γ (∀ i, K i) U) {ρ : ∀ i, Word.Residue (K i)} {z u : Triple}
  {n k l q s m : ℕ} {a t : ℝ}

omit [Fintype Γ] [Fintype U] in
theorem Steps.starts_eq (htag : ∀ x, S.tag (S.val x) = Word.tags ρ z S.val x)
    (w : Fin n → U) :
    (univ.filter fun x => S.pass (safe K) x w) =
      origins (Word.tags ρ z S.val) n (fun i => atRank (Equiv.refl _) i w) := by
  ext x
  simp [Steps.pass,safe,origins,htag]

theorem Steps.compressed_mean (ha : 0 ≤ a) (hw : S.NoWrap l)
    (htag : ∀ x, S.tag (S.val x) = Word.tags ρ z S.val x)
    (hS : Word.Suitable S.val ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hn : n ≤ l) (hp : 0 < n) (hk : n = 2*k) :
    diagMean (S.restrict a (safe K) ^ n) ≤
      ((n:ℝ)+2)^2 * Alphabet.weightMax n (Real.exp (-(reciprocalSum K))) *
        (Alphabet.decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k := by
  unfold diagMean
  simp only [S.diag_coeff_norm ha _ _ hw hn hp,← mul_sum,S.count_starts,S.starts_eq htag,
    mul_div_assoc]
  exact hS.compressed (X:=fun i w => atRank (Equiv.refl _) i w)
    hB hn a hk (fun _ _ _ _ => atRank_injective _)
    (fun _ hw' => S.loops_total hw')

end
end Qrt2.Small

end

section

/-!
A common selection of admissible physical coordinates from finitely many
averaged diagonal estimates. No dimension factor is lost when bounding
the mean after this selection.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype H]
  {A B D : Symbol Γ H} {d e c : ℝ} {I : Finset ι}

omit [Fintype H] in
theorem Major.entry (h : Major A B) (g : Γ) (x y : H) :
    ‖coeff A g x y‖ ≤ ‖coeff B g x y‖ := (h g x y).le.trans (Complex.re_le_norm _)

theorem Major.diag (h : Major A B) : diagMean A ≤ diagMean B := by
  unfold diagMean
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h.entry 0 x x) (by positivity)

theorem diagMean_nonneg (A : Symbol Γ H) : 0 ≤ diagMean A := by
  unfold diagMean
  positivity

theorem diagMean_add (A B : Symbol Γ H) :
    diagMean (A+B) ≤ diagMean A + diagMean B := by
  unfold diagMean
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  rw [coeff_add]
  exact norm_add_le _ _

theorem diagMean_scale (hc : 0 ≤ c) (A : Symbol Γ H) :
    diagMean ((c:ℂ) • A) = c * diagMean A := by
  simp only [diagMean,coeff_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    ← mul_sum,mul_div_assoc]

theorem diagMean_sum {A : ι → Symbol Γ H} (I : Finset ι) :
    diagMean (∑ i ∈ I, A i) ≤ ∑ i ∈ I, diagMean (A i) := by
  simp only [diagMean,coeff_sum,← sum_div]
  rw [sum_comm (s:=I)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ => norm_sum_le _ _

variable [DecidableEq H]

theorem MeanCap.diag (h : MeanCap A d) (hd : 0 ≤ d) : diagMean A ≤ d := by
  unfold diagMean
  have hx : ∀ x, ‖coeff A 0 x x‖ ≤ d := fun x => by simpa using h x x
  calc
    _ ≤ (∑ _ : H, d)/(Fintype.card H:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun x _ => hx x) (by positivity)
    _ ≤ d := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right hd (div_self_le_one _)

def deleted (A : Symbol Γ H) (d : ℝ) :=
  univ.filter fun x => d < ‖coeff A 0 x x‖

omit [DecidableEq H] in
theorem deleted_bound (A : Symbol Γ H) {d ε : ℝ}
    (hd : 0 < d) (hb : diagMean A ≤ d * ε) :
    ((deleted A d).card:ℝ) ≤ ε * Fintype.card H := by
  by_cases hh : Fintype.card H = 0
  · have hcard : (deleted A d).card ≤ Fintype.card H := card_le_univ _
    simp [Nat.eq_zero_of_le_zero (hcard.trans hh.le),hh]
  have hc : (0:ℝ) < Fintype.card H := by exact_mod_cast Nat.pos_of_ne_zero hh
  apply le_of_mul_le_mul_left _ hd
  calc
    d * ((deleted A d).card:ℝ) = ∑ _ ∈ deleted A d, d := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ deleted A d, ‖coeff A 0 x x‖ :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x, ‖coeff A 0 x x‖ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
    _ ≤ d * (ε * Fintype.card H) := by
      rw [← mul_assoc]
      exact (div_le_iff₀ hc).mp hb

theorem gate_support {C : Finset H} (ha : gate Γ C * A = A) {x : H} (hx : x ∉ C)
    (g : Γ) (y : H) : coeff A g x y = 0 := by
  rw [← ha]
  simp [coeff,Fejer.synth,gate_mul_apply,hx]

theorem cap_after_selection (C : Finset H) (hA : gate Γ C * A = A)
    (hd : 0 ≤ d) (h : Major A B) (h' : Major B D) (hD : MeanCap D e)
    (hc : ∀ x ∈ C, x ∉ deleted B d) : MeanCap A d := by
  intro x y
  by_cases he : x = y
  · rw [he,ite_eq_left rfl]
    by_cases hy : y ∈ C
    · apply (h.entry 0 y y).trans
      exact le_of_not_gt fun he => hc y hy (mem_filter.mpr ⟨mem_univ _,he⟩)
    · simpa [gate_support hA hy] using hd
  · rw [ite_eq_right he]
    simpa [he] using (hD.of_major (h.trans h')) x y

theorem common_selection (I : Finset ι) (B : Finset H)
    (P : ι → Finset H → Symbol Γ H) (d ε : ι → ℝ)
    (hd : ∀ i ∈ I, 0 < d i)
    (hm : ∀ i ∈ I, diagMean (P i B) ≤ d i * ε i)
    (hmono : ∀ i ∈ I, ∀ C ⊆ B, Major (P i C) (P i B))
    (hgate : ∀ i ∈ I, ∀ C ⊆ B, gate Γ C * P i C = P i C)
    (hfull : ∀ i ∈ I, ∃ D e, Major (P i B) D ∧ MeanCap D e) :
    ∃ C ⊆ B, (((B \ C).card:ℝ) ≤ (∑ i ∈ I, ε i) * Fintype.card H) ∧
      ∀ i ∈ I, MeanCap (P i C) (d i) := by
  let F := I.biUnion fun i => deleted (P i B) (d i)
  let C := B \ F
  have hc : C ⊆ B := sdiff_subset
  refine ⟨C,hc,?_,?_⟩
  · have hs : B \ C ⊆ F := by
      intro x hx
      obtain ⟨hb,hc'⟩ := mem_sdiff.mp hx
      exact of_not_not fun h => hc' (mem_sdiff.mpr ⟨hb,h⟩)
    calc
      _ ≤ (F.card:ℝ) := by exact_mod_cast card_le_card hs
      _ ≤ ∑ i ∈ I, ((deleted (P i B) (d i)).card:ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => deleted_bound _ (hd i hi) (hm i hi)
  · intro i hi
    obtain ⟨D,e,hD,he'⟩ := hfull i hi
    refine cap_after_selection C (hgate i hi C hc) (hd i hi).le (hmono i hi C hc) hD he' ?_
    intro x hx hbad
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hbad⟩)

end
end Qrt2.Small

end

section

/-!
The positive polynomial used for the spectral truncation. The terms
with a long uncompressed interval are dominated by the corresponding
moments of the full symbol. The main term retains all the small-prime
tests at the visited sites.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators
noncomputable section

def exponent (k J : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => i+J

def lead (k : ℕ) (v : ℝ) : ℝ := ((k:ℝ)+1)/v^(2*k)

def tailWeight (k J : ℕ) (R : ℝ) (i : ℕ) := R^(2*(k-i))/R^(2*J)

def weight (k J : ℕ) (R v : ℝ) : ℕ → ℝ
  | 0 => lead k v
  | i+1 => lead k v * tailWeight k J R i

def cost (k J : ℕ) (R v f : ℝ) :=
  ∑ i ∈ range (k+1), weight k J R v i * f^(exponent k J i)

variable {k J n l i : ℕ} {R v : ℝ}

theorem lead_nn (k : ℕ) (hv : 0 ≤ v) : 0 ≤ lead k v := by unfold lead; positivity

theorem weight_nn (k J : ℕ) (hR : 0 ≤ R) (hv : 0 ≤ v) (i : ℕ) :
    0 ≤ weight k J R v i := by
  cases i
  · exact lead_nn _ hv
  · simp only [weight,tailWeight,lead]
    positivity

theorem exponent_le (hi : i ∈ range (k+1)) : exponent k J i ≤ k+J := by
  have hi' := mem_range.mp hi
  cases i <;> simp only [exponent] <;> omega

theorem cost_split (k J : ℕ) (R v f : ℝ) :
    cost k J R v f = lead k v * f^k +
      ∑ i ∈ range k, weight k J R v (i+1) * f^(i+J) := by
  rw [cost,sum_range_succ',add_comm]
  simp only [exponent,weight]

namespace Steps
variable {Γ H U : Type*} [AddCommGroup Γ] [AddCommGroup H]
  [DecidableEq H] [Fintype H] [Fintype U]
  (S : Steps Γ H U) {a : ℝ} {B C : Finset H}

def extra (a : ℝ) (B : Finset H) (i J : ℕ) : Symbol Γ H :=
  S.restrict a B ^ i * gate Γ B * S.full a ^ (2*J) * gate Γ B * S.restrict a B ^ i

def positive (a : ℝ) (B : Finset H) (k J : ℕ) (R v : ℝ) : Symbol Γ H :=
  (lead k v : ℂ) • S.restrict a B ^ (2*k) +
  ∑ i ∈ range k, (weight k J R v (i+1):ℂ) • S.extra a B i J

theorem gate_power (a : ℝ) (B : Finset H) (n : ℕ) (hn : 0 < n) :
    gate Γ B * S.restrict a B ^ n = S.restrict a B ^ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ', ← mul_assoc,gate_restrict]

theorem gate_extra (a : ℝ) (B : Finset H) (i J : ℕ) :
    gate Γ B * S.extra a B i J = S.extra a B i J := by
  rw [extra,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  cases i with
  | zero => simp only [pow_zero,one_mul,mul_one,gate_gate]
  | succ i => rw [S.gate_power a B _ (Nat.succ_pos i)]

theorem gate_positive (a : ℝ) (B : Finset H) (hk : 0 < k) (J : ℕ) (R v : ℝ) :
    gate Γ B * S.positive a B k J R v = S.positive a B k J R v := by
  rw [positive,mul_add,mul_smul_comm,gate_power _ _ _ _ (by omega),mul_sum]
  simp only [mul_smul_comm,S.gate_extra]

variable [Fintype Γ]

theorem extra_mono (ha : 0 ≤ a) (h : B ⊆ C) (i J : ℕ) :
    Major (S.extra a B i J) (S.extra a C i J) := by
  have hm := (S.restrict_major ha h).pow i
  exact ((((hm.mul (gate_major h)).mul ((S.full_major ha).pow (2*J))).mul (gate_major h))).mul hm

theorem extra_major (ha : 0 ≤ a) (B : Finset H) (i J : ℕ) :
    Major (S.extra a B i J) (S.full a ^ (2*(i+J))) := by
  have hh := S.extra_mono ha (subset_univ B) i J
  have he : i+2*J+i = 2*(i+J) := by omega
  simpa only [extra,restrict_univ,gate_univ,mul_one,← pow_add,he] using hh

theorem positive_mono (ha : 0 ≤ a) (h : B ⊆ C)
    (k J : ℕ) (hR : 0 ≤ R) (hv : 0 ≤ v) :
    Major (S.positive a B k J R v) (S.positive a C k J R v) := by
  apply Major.add
  · exact ((S.restrict_major ha h).pow _).scale (lead_nn k hv)
  apply Major.sum
  exact fun i _ => (S.extra_mono ha h i J).scale (weight_nn k J hR hv (i+1))

theorem positive_major (ha : 0 ≤ a) (B : Finset H)
    (k J : ℕ) (hR : 0 ≤ R) (hv : 0 ≤ v) :
    Major (S.positive a B k J R v) (blend (range (k+1)) (exponent k J) (weight k J R v) (S.full a)) := by
  rw [blend,sum_range_succ',add_comm]
  apply Major.add
  · exact ((S.restrict_le ha B).pow (2*k)).scale (lead_nn k hv)
  apply Major.sum
  exact fun i _ => (S.extra_major ha B i J).scale (weight_nn k J hR hv (i+1))

theorem positive_diag (ha : 0 ≤ a) (B : Finset H)
    (hR : 0 ≤ R) (hv : 0 ≤ v) {f r : ℝ} (hf : 0 ≤ f)
    (hc : diagMean (S.restrict a B ^ (2*k)) ≤ r)
    (hD : ∀ i ≤ k+J, MeanCap (S.full a ^ (2*i)) (f^i)) :
    diagMean (S.positive a B k J R v) ≤
      lead k v * r + ∑ i ∈ range k, weight k J R v (i+1) * f^(i+J) := by
  unfold positive
  apply (diagMean_add _ _).trans
  apply add_le_add
  · rw [diagMean_scale (lead_nn k hv)]
    exact mul_le_mul_of_nonneg_left hc (lead_nn k hv)
  apply (diagMean_sum _).trans
  apply sum_le_sum
  intro i hi
  have hnn := weight_nn k J hR hv (i+1)
  rw [diagMean_scale hnn]
  apply mul_le_mul_of_nonneg_left _ hnn
  have hi' := mem_range.mp hi
  exact ((hD (i+J) (by omega)).of_major (S.extra_major ha B i J)).diag (pow_nonneg hf _)

theorem mean_blend (k J : ℕ) (hR : 0 ≤ R) (hv : 0 ≤ v) {f : ℝ}
    (hD : ∀ i ≤ k+J, MeanCap (S.full a ^ (2*i)) (f^i)) :
    MeanCap (blend (range (k+1)) (exponent k J) (weight k J R v) (S.full a)) (cost k J R v f) := by
  apply MeanCap.sum
  exact fun i hi => (hD _ (exponent_le hi)).scale (weight_nn k J hR hv i)

variable [Nonempty U]

theorem positive_support (ha : 0 ≤ a) (hR : 0 ≤ R) (hv : 0 ≤ v)
    {g : Γ} {x y : H} (hc : coeff (S.positive a B k J R v) g x y ≠ 0) :
    ∃ n ≤ 2*(k+J), ∃ w : Fin n → U, S.freq (S.total w) = g := by
  have hb : coeff (blend (range (k+1)) (exponent k J) (weight k J R v) (S.full a)) g x y ≠ 0 := by
    intro h
    have hh := S.positive_major ha B k J hR hv g x y
    rw [h] at hh
    exact hc hh.eq_zero
  obtain ⟨i,hi,hi'⟩ := blend_support hb
  exact ⟨_,Nat.mul_le_mul_left 2 (exponent_le hi),S.full_support a hi'⟩

variable {ι : Type*} {t : Finset ι} {p : ι → AddChar Γ ℂ} {b : ι → ℝ}

theorem positive_line (ha : 0 ≤ a) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hb : ∑ i ∈ t, b i = 1)
    (h : ∀ m ≤ 2*(k+J), ∀ w : Fin m → U, S.freq (S.total w) ≠ 0 →
      multiplier t p b (S.freq (S.total w)) = 0)
    (B : Finset H) (ξ : AddChar Γ ℂ) :
    mix t p b (S.positive a B k J R v) ξ = 𝔼 ψ, S.positive a B k J R v ψ := by
  refine mix_eq_mean hb ?_ ξ
  intro g hg x y hc
  obtain ⟨m,hm,w,rfl⟩ := S.positive_support ha hR hv hc
  exact h m hm w hg

theorem positive_secondary (ha : 0 ≤ a) (hR : 0 ≤ R) (hv : 0 ≤ v)
    {d e f : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hD : ∀ i ≤ n*(k+J), MeanCap (S.full a ^ (2*i)) (f^i))
    (hA : MeanCap (S.positive a B k J R v) d)
    (hb : ∑ i ∈ t, b i = 1)
    (h : ∀ m ≤ 2*(k+J), ∀ w : Fin m → U, S.freq (S.total w) ≠ 0 →
      ‖multiplier t p b (S.freq (S.total w))‖ ≤ e) :
    MeanCap ((mix t p b (S.positive a B k J R v))^n) ((d + e * cost k J R v f)^n) := by
  refine secondary_estimate hD (fun i _ => weight_nn k J hR hv i)
    (fun _ hi => exponent_le hi) hd he hA (S.positive_major ha B k J hR hv) hb ?_
  intro i hi g hg x y hc
  obtain ⟨w,rfl⟩ := S.full_support a hc
  exact h _ (Nat.mul_le_mul_left 2 (exponent_le hi)) w hg

end Steps
end
end Qrt2.Small

end

section

/-!
A simultaneous choice of physical vertices for the real unit pool,
with fully explicit scalar budgets for the main and error terms.
-/

namespace Qrt2.Small
open Finset CubicCount
open scoped Classical BigOperators
noncomputable section

structure Test where
  k : ℕ
  J : ℕ
  R : ℝ
  v : ℝ
  pos : 0 < k
  radius : 0 ≤ R
  level : 0 ≤ v

namespace Test

def len (P : Test) := 2*(P.k+P.J)

def rate (P : Test) (N : ℕ) (a : ℝ) (r : ℕ) :=
  64 * a^2 * N * (((P.len*r:ℕ):ℝ)+1)

def main (P : Test) (N : ℕ) (a τ : ℝ) :=
  let n := 2 * P.k
  ((n:ℝ)+2)^2 * Alphabet.weightMax n τ * (Alphabet.decay n N a τ)^P.k

def traceCost (P : Test) (N : ℕ) (a τ : ℝ) :=
  lead P.k P.v * P.main N a τ +
    ∑ i ∈ range P.k, weight P.k P.J P.R P.v (i+1) * (P.rate N a 1)^(i+P.J)

def mixedCost (P : Test) (N : ℕ) (a : ℝ) (r : ℕ) :=
  cost P.k P.J P.R P.v (P.rate N a r)

theorem rate_nn (P : Test) (N : ℕ) (a : ℝ) (r : ℕ) :
    0 ≤ P.rate N a r := by unfold rate; positivity

end Test

namespace Steps

variable {Γ H U : Type*} [AddCommGroup Γ] [AddCommGroup H]
  [Fintype Γ] [DecidableEq H] [Fintype H] [Fintype U] [Nonempty U]
  (S : Steps Γ H U) {l q s m r : ℕ} {t a : ℝ}

omit [Fintype H] [DecidableEq H] [Fintype Γ] [Fintype U] [Nonempty U] in
theorem NoWrap.mono {S : Steps Γ H U} (h : S.NoWrap l) (he : r ≤ l) : S.NoWrap r :=
  fun _ hn => h _ (hn.trans he)

def test (a : ℝ) (P : Test) (B : Finset H) :=
  S.positive a B P.k P.J P.R P.v

theorem full_rate (ha : 0 ≤ a) (hw : S.NoWrap l)
    (hW : Word.Window t q S.val) (hg : Word.scaleGood t q)
    (hb : Word.Budget l q s (Fintype.card U)) (P : Test) (hP : P.len*r ≤ l) :
    ∀ i ≤ r*(P.k+P.J), MeanCap (S.full a ^ (2*i)) ((P.rate (Fintype.card U) a r)^i) := by
  intro i hi
  apply S.full_mean_up_to ha (hw.mono hP) hW hg (hb.mono hP)
  rw [Test.len,mul_assoc,mul_comm (P.k+P.J)]
  exact Nat.mul_le_mul_left 2 hi

theorem full_single (ha : 0 ≤ a) (hw : S.NoWrap l)
    (hW : Word.Window t q S.val) (hg : Word.scaleGood t q)
    (hb : Word.Budget l q s (Fintype.card U)) (P : Test) (hP : P.len ≤ l) :
    ∀ i ≤ P.k+P.J, MeanCap (S.full a ^ (2*i)) ((P.rate (Fintype.card U) a 1)^i) := by
  simpa only [one_mul] using S.full_rate ha hw hW hg hb P (r:=1) (by simpa using hP)

theorem test_secondary {ι : Type*} {I : Finset ι} {p : ι → AddChar Γ ℂ} {b : ι → ℝ}
    {B : Finset H} (ha : 0 ≤ a) (hw : S.NoWrap l)
    (hW : Word.Window t q S.val) (hg : Word.scaleGood t q)
    (hb : Word.Budget l q s (Fintype.card U)) (P : Test) (hP : P.len*r ≤ l)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hA : MeanCap (S.test a P B) d) (hs : ∑ i ∈ I, b i = 1)
    (h : ∀ n ≤ P.len, ∀ w : Fin n → U, S.freq (S.total w) ≠ 0 →
      ‖multiplier I p b (S.freq (S.total w))‖ ≤ e) :
    MeanCap ((mix I p b (S.test a P B))^r) ((d + e * P.mixedCost (Fintype.card U) a r)^r) :=
  S.positive_secondary ha P.radius P.level hd he (S.full_rate ha hw hW hg hb P hP) hA hs h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] {ρ : ∀ i, Word.Residue (K i)} {z u : Triple}
  (W : Steps Γ (∀ i, K i) U)

theorem test_diag (ha : 0 ≤ a) (hw : W.NoWrap l)
    (htag : ∀ x, W.tag (W.val x) = Word.tags ρ z W.val x)
    (hS : Word.Suitable W.val ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (P : Test) (hP : P.len ≤ l) :
    diagMean (W.test a P (safe K)) ≤
      P.traceCost (Fintype.card U) a (Real.exp (-(reciprocalSum K))) := by
  have hk : 2*P.k ≤ l := (Nat.mul_le_mul_left 2 (Nat.le_add_right P.k P.J)).trans hP
  have hk' : 0 < 2*P.k := Nat.mul_pos (by decide) P.pos
  exact W.positive_diag ha (safe K) P.radius P.level (P.rate_nn _ _ _)
    (W.compressed_mean ha hw htag hS hB hk hk' rfl)
    (W.full_single ha hw hS.window hS.good hS.budget P hP)

theorem select_tests {α : Type*} (I : Finset α) (P : α → Test) (d ε : α → ℝ)
    (ha : 0 ≤ a) (hw : W.NoWrap l)
    (htag : ∀ x, W.tag (W.val x) = Word.tags ρ z W.val x)
    (hS : Word.Suitable W.val ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hP : ∀ i ∈ I, (P i).len ≤ l) (hd : ∀ i ∈ I, 0 < d i)
    (hcost : ∀ i ∈ I, (P i).traceCost (Fintype.card U) a (Real.exp (-(reciprocalSum K))) ≤
        d i * ε i) :
    ∃ B ⊆ safe K,
      (((safe K \ B).card:ℝ) ≤ (∑ i ∈ I, ε i) * Fintype.card (∀ i, K i)) ∧
      ∀ i ∈ I, MeanCap (W.test a (P i) B) (d i) := by
  apply common_selection I _ (fun i => W.test a (P i)) d ε hd
  · exact fun i hi => (W.test_diag ha hw htag hS hB (P i) (hP i hi)).trans (hcost i hi)
  · exact fun i _ _ h => W.positive_mono ha h _ _ (P i).radius (P i).level
  · exact fun i _ C _ => W.gate_positive a C (P i).pos _ _ _
  intro i hi
  exact ⟨_,_,W.positive_major ha _ _ _ (P i).radius (P i).level,
    W.mean_blend _ _ (P i).radius (P i).level
      (W.full_single ha hw hS.window hS.good hS.budget (P i) (hP i hi))⟩

end Steps
end
end Qrt2.Small

end

section

/-!
Finite dimensional inequalities used to turn a scalar spectral cutoff
into a polynomial majorant of a compressed matrix.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

abbrev Mat (H : Type*) := Matrix H H ℂ

variable {H ι : Type*} [Fintype H] [DecidableEq H] {A B D E Q : Mat H} {r : ℝ}

omit [DecidableEq H] in
theorem sandwich_le (h : A ≤ B) (D : Mat H) :
    star D * A * D ≤ star D * B * D := by
  rw [← sub_nonneg,← sub_mul,← mul_sub]
  exact star_left_conjugate_nonneg (sub_nonneg.mpr h) _

omit [DecidableEq H] in
theorem sandwich_herm (h : A ≤ B) (hD : IsSelfAdjoint D) :
    D * A * D ≤ D * B * D := by
  simpa only [hD.star_eq] using sandwich_le h D

omit [DecidableEq H] in
theorem inner_bound (A B : Mat H) :
    star A * B + star B * A ≤ star A * A + star B * B := by
  rw [← sub_nonneg]
  have he : star A * A + star B * B - (star A * B + star B * A) =
      star (A-B) * (A-B) := by
    rw [star_sub]
    noncomm_ring
  rw [he]
  exact star_mul_self_nonneg _

omit [DecidableEq H] in
theorem square_sum_le (s : Finset ι) (X : ι → Mat H) :
    star (∑ i ∈ s, X i) * (∑ i ∈ s, X i) ≤
      (s.card:ℝ) • (∑ i ∈ s, star (X i) * X i) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, (star (X i) * X j + star (X j) * X i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, (star (X i) * X i + star (X j) * X j)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => inner_bound _ _
  simp only [sum_add_distrib,← mul_sum,← sum_mul,← star_sum,sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    mul_smul_comm,← smul_sum] at h
  have hh := smul_le_smul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ)⁻¹)
  simpa only [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using hh

theorem self_square (hA : IsSelfAdjoint A) (k : ℕ) :
    star (A^k) * A^k = A^(2*k) := by
  rw [star_pow,hA.star_eq,←pow_add,two_mul]

theorem square_power_bound (hA : IsSelfAdjoint A) (hr : 0 ≤ r) (h : A^2 ≤ r • (1 : Mat H))
    (n : ℕ) : A^(2*n) ≤ (r^n) • (1 : Mat H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = A * A^(2*n) * A := by
        rw [← pow_succ',← pow_succ]
        congr 1
      _ ≤ A * ((r^n) • (1 : Mat H)) * A := sandwich_herm ih hA
      _ = (r^n) • A^2 := by rw [mul_smul_comm,mul_one,smul_mul_assoc,pow_two]
      _ ≤ (r^n) • (r • (1 : Mat H)) := smul_le_smul_of_nonneg_left h (pow_nonneg hr _)
      _ = _ := by rw [smul_smul,pow_succ]

theorem projection_le (hQ : IsSelfAdjoint Q) (hq : Q*Q = Q) : Q ≤ 1 := by
  have h := star_mul_self_nonneg (1-Q)
  rw [star_sub,star_one,hQ.star_eq,sub_mul,one_mul,mul_sub,mul_one,hq,sub_self,sub_zero] at h
  exact sub_nonneg.mp h

theorem compressed_square (hQ : IsSelfAdjoint Q) (hq : Q*Q = Q) (hD : IsSelfAdjoint D) :
    (Q * D * Q)^2 ≤ Q * D^2 * Q := by
  have h := sandwich_le (projection_le hQ hq) (D*Q)
  rw [star_mul,hQ.star_eq,hD.star_eq,mul_one] at h
  have he : (Q*D*Q)^2 = Q * D * Q * (D*Q) := by
    rw [pow_two,← mul_assoc _ (Q*D) Q,← mul_assoc _ Q D,
      mul_assoc _ Q Q,hq,mul_assoc _ D Q]
  rw [he,pow_two]
  rw [mul_assoc _ D (D*Q),← mul_assoc D D Q] at h
  rwa [mul_assoc Q (D*D) Q]

theorem compressed_bound (hQ : IsSelfAdjoint Q) (hq : Q*Q = Q) (hD : IsSelfAdjoint D)
    (hr : 0 ≤ r) (h : D^2 ≤ r • (1 : Mat H)) :
    (Q*D*Q)^2 ≤ r • (1 : Mat H) := by
  apply (compressed_square hQ hq hD).trans
  apply (sandwich_herm h hQ).trans
  rw [mul_smul_comm,mul_one,smul_mul_assoc,hq]
  exact smul_le_smul_of_nonneg_left (projection_le hQ hq) hr

omit [DecidableEq H] in
theorem compressed_self (hQ : IsSelfAdjoint Q) (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (Q*D*Q) := by
  unfold IsSelfAdjoint
  rw [star_mul,star_mul,hQ.star_eq,hD.star_eq,mul_assoc]

theorem taper_sum (A B : Mat H) (k : ℕ) :
    A^k = B^k + ∑ i ∈ range k, A^(k-1-i) * (A-B) * B^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,sum_range_succ']
    have he : ∑ i ∈ range k, A^(k+1-1-(i+1)) * (A-B) * B^(i+1) =
        (∑ i ∈ range k, A^(k-1-i) * (A-B) * B^i) * B := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [show k+1-1-(i+1) = k-1-i by omega,pow_succ]
      simp only [mul_assoc]
    rw [he,show k+1-1-0=k by omega,pow_zero,mul_one,pow_succ]
    have h₀ : (∑ i ∈ range k, A^(k-1-i) * (A-B) * B^i) = A^k-B^k := by
      rw [ih]; abel
    rw [h₀]
    noncomm_ring

def errTerm (N M : Mat H) (k i : ℕ) :=
  N^(k-1-i) * (N-M) * M^i

def longTerm (M Q D : Mat H) (J i : ℕ) :=
  M^i * Q * D^(2*J) * Q * M^i

theorem taper_square (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (k : ℕ) :
    A^(2*k) ≤ ((k:ℝ)+1) •
      (B^(2*k) + ∑ i ∈ range k, star (errTerm A B k i) * errTerm A B k i) := by
  let X : ℕ → Mat H
    | 0 => B^k
    | i+1 => errTerm A B k i
  have h : ∑ i ∈ range (k+1), X i = A^k := by
    rw [sum_range_succ',add_comm]
    exact (taper_sum A B k).symm
  have hs := square_sum_le (range (k+1)) X
  rw [h,self_square hA,card_range,Nat.cast_add,Nat.cast_one,sum_range_succ',add_comm _ (star (X 0) * _)] at hs
  simp only [X,self_square hB] at hs
  exact hs

theorem errTerm_bound {k J i : ℕ} (hi : i < k) (hr : 0 < r)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : A^2 ≤ (r^2) • (1 : Mat H))
    (hd : (A-B)^2 ≤ (r^2 / r^(2*J)) • (Q * D^(2*J) * Q)) :
    star (errTerm A B k i) * errTerm A B k i ≤
      tailWeight k J r i • longTerm B Q D J i := by
  let V := (A-B)*B^i
  have hv : star V * V ≤ (r^2 / r^(2*J)) • longTerm B Q D J i := by
    have ha := sandwich_herm hd (hB.pow i)
    rw [mul_smul_comm,smul_mul_assoc] at ha
    have he : star V * V = B^i * (A-B)^2 * B^i := by
      simp only [V,star_mul,star_sub,star_pow,hB.star_eq,hA.star_eq,pow_two,mul_assoc]
    rw [he]
    simpa only [longTerm,mul_assoc] using ha
  let j := k-1-i
  have hn := square_power_bound hA (sq_nonneg r) h j
  calc
    _ = star V * A^(2*j) * V := by
      rw [← self_square hA j]
      simp only [V,j,errTerm,star_mul,mul_assoc]
    _ ≤ star V * ((r^2)^j • (1 : Mat H)) * V := sandwich_le hn V
    _ = (r^2)^j • (star V * V) := by rw [mul_smul_comm,mul_one,smul_mul_assoc]
    _ ≤ (r^2)^j • ((r^2 / r^(2*J)) • longTerm B Q D J i) :=
      smul_le_smul_of_nonneg_left hv (by positivity)
    _ = _ := by
      rw [smul_smul,← mul_div_assoc,← pow_succ,← pow_mul,show j+1=k-i by unfold j; omega]
      rfl

theorem polynomial_upper {k J : ℕ} {v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : A^2 ≤ (r^2) • (1 : Mat H))
    (hd : (A-B)^2 ≤ (r^2 / r^(2*J)) • (Q * D^(2*J) * Q))
    (hE : E^2 ≤ (v^(2*k))⁻¹ • A^(2*k)) :
    E^2 ≤ lead k v • B^(2*k) + ∑ i ∈ range k, weight k J r v (i+1) • longTerm B Q D J i := by
  apply hE.trans
  apply (smul_le_smul_of_nonneg_left (taper_square hA hB k) (by positivity : 0 ≤ (v^(2*k))⁻¹)).trans
  rw [smul_smul,mul_comm ((v^(2*k))⁻¹),← div_eq_mul_inv,← lead,smul_add,smul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i hi
  rw [weight,← smul_smul]
  exact smul_le_smul_of_nonneg_left (errTerm_bound (mem_range.mp hi) hr hA hB h hd)
    (lead_nn k hv.le)

end
end Qrt2.Small

end

section

/-!
A signed triangular cut and a continuous detector of a high absolute
eigenvalue. The estimates below use only the finite spectrum.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def clip (R x : ℝ) :=
  if x < -R then min 0 (-2*R-x) else if R < x then max 0 (2*R-x) else x

def trigger (v x : ℝ) := max 0 (min 1 ((|x|-v)/v))

variable {R v x : ℝ} {k J : ℕ}

theorem clip_mem (hx : |x| ≤ R) : clip R x = x := by
  obtain ⟨h,h'⟩ := abs_le.mp hx
  simp [clip,not_lt.mpr h,not_lt.mpr h']

theorem clip_radius (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  rw [abs_le,clip]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem clip_diff (hR : 0 ≤ R) (x : ℝ) : |clip R x - x| ≤ |x| := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  rw [abs_le,clip]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem clip_out (hR : 0 ≤ R) (hx : 2*R ≤ |x|) : clip R x = 0 := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h] at hx
    unfold clip
    split_ifs
    · linarith
    · exact max_eq_left (by linarith)
    · linarith
  · rw [abs_of_neg h] at hx
    unfold clip
    rw [ite_eq_left (by linarith),min_eq_left (by linarith)]

theorem clip_lip (hR : 0 ≤ R) (x y : ℝ) : |clip R x-clip R y| ≤ |x-y| := by
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  rw [abs_le,clip,clip]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem clip_sq (hR : 0 < R) (hJ : 0 < J) (x : ℝ) :
    (clip R x - x)^2 ≤ R^2 / R^(2*J) * x^(2*J) := by
  by_cases hx : |x| ≤ R
  · rw [clip_mem hx,sub_self,zero_pow (by decide),pow_mul x]
    positivity
  have hh : R^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hR.le (not_le.mp hx).le _
  apply le_trans (sq_le_sq.mpr (clip_diff hR.le x))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < R^(2*J))).mpr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  rw [pow_mul R,pow_mul x,pow_succ (R^2) m,pow_succ (x^2) m]
  have ht := pow_le_pow_left₀ (sq_nonneg R) hh m
  calc
    _ = R^2 * x^2 * (R^2)^m := by ring
    _ ≤ R^2 * x^2 * (x^2)^m := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem trigger_nonneg (v x : ℝ) : 0 ≤ trigger v x := le_max_left _ _
theorem trigger_le (v x : ℝ) : trigger v x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem trigger_off (hv : 0 < v) (hx : |x| ≤ v) : trigger v x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) hv.le))

theorem trigger_on (hv : 0 < v) (hx : 2*v ≤ |x|) : trigger v x = 1 := by
  have ht : 1 ≤ (|x|-v)/v := (le_div_iff₀ hv).mpr (by linarith)
  rw [trigger,min_eq_left ht,max_eq_right zero_le_one]

theorem trigger_sq (hv : 0 < v) (k : ℕ) (x : ℝ) :
    (trigger v x)^2 ≤ (v^(2*k))⁻¹ * x^(2*k) := by
  by_cases hx : |x| ≤ v
  · rw [trigger_off hv hx,zero_pow (by decide),pow_mul x]
    positivity
  apply le_trans (pow_le_one₀ (trigger_nonneg v x) (trigger_le v x))
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < v^(2*k)),one_mul]
  rw [pow_mul,pow_mul,← sq_abs x]
  exact pow_le_pow_left₀ (sq_nonneg v) (pow_le_pow_left₀ hv.le (not_le.mp hx).le 2) _

theorem trigger_lip (hv : 0 < v) (x y : ℝ) :
    |trigger v x-trigger v y| ≤ |x-y| / v := by
  unfold trigger
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le
  · rw [sub_self,abs_zero]; positivity
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  apply max_le
  · rw [sub_self,abs_zero]; positivity
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hv]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) hv.le

variable {H : Type*} [Fintype H] [DecidableEq H] {D Q : Mat H}

theorem mat_cont (hD : IsSelfAdjoint D) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ D) := by
  rw [hD.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn _

theorem clip_bound (hD : IsSelfAdjoint D) (hR : 0 ≤ R) :
    (cfc (clip R) D)^2 ≤ (R^2) • (1 : Mat H) := by
  have hh := cfc_mono (a:=D) (f:=fun x => (clip R x)^2) (g:=fun _ => R^2)
    (fun x _ => sq_le_sq.mpr ((clip_radius hR x).trans (le_abs_self _)))
    (mat_cont hD _) (mat_cont hD _)
  rw [cfc_pow _ _ D (mat_cont hD _) hD,cfc_const _ D hD,Algebra.algebraMap_eq_smul_one] at hh
  exact hh

theorem clip_error (hD : IsSelfAdjoint D) (hR : 0 < R) (hJ : 0 < J) :
    (cfc (clip R) D - D)^2 ≤ (R^2 / R^(2*J)) • D^(2*J) := by
  have hh := cfc_mono (a:=D) (f:=fun x => (clip R x-x)^2)
    (g:=fun x => R^2 / R^(2*J) * x^(2*J)) (fun x _ => clip_sq hR hJ x)
    (mat_cont hD _) (mat_cont hD _)
  rw [cfc_pow (fun x => clip R x-x) _ D (mat_cont hD _) hD,
    cfc_sub (clip R) (fun x => x) D (mat_cont hD _) (mat_cont hD _),
    cfc_id' ℝ D hD,cfc_const_mul _ _ D (mat_cont hD _),cfc_pow_id _ _ hD] at hh
  exact hh

theorem high_bound (hD : IsSelfAdjoint D) (hv : 0 < v) (k : ℕ) :
    (cfc (trigger v) D)^2 ≤ (v^(2*k))⁻¹ • D^(2*k) := by
  have hh := cfc_mono (a:=D) (f:=fun x => (trigger v x)^2)
    (g:=fun x => (v^(2*k))⁻¹ * x^(2*k)) (fun x _ => trigger_sq hv k x)
    (mat_cont hD _) (mat_cont hD _)
  rw [cfc_pow _ _ D (mat_cont hD _) hD,cfc_const_mul _ _ D (mat_cont hD _),
    cfc_pow_id _ _ hD] at hh
  exact hh

def cutMatrix (Q D : Mat H) (R : ℝ) := Q * cfc (clip R) D * Q

theorem cut_self (hQ : IsSelfAdjoint Q) (D : Mat H) (R : ℝ) :
    IsSelfAdjoint (cutMatrix Q D R) :=
  compressed_self hQ IsSelfAdjoint.cfc

theorem cut_error (hQ : IsSelfAdjoint Q) (hq : Q*Q = Q) (hD : IsSelfAdjoint D)
    (hR : 0 < R) (hJ : 0 < J) :
    (cutMatrix Q D R - Q*D*Q)^2 ≤ (R^2 / R^(2*J)) • (Q*D^(2*J)*Q) := by
  have h : IsSelfAdjoint (cfc (clip R) D - D) := IsSelfAdjoint.cfc.sub hD
  rw [cutMatrix,← sub_mul,← mul_sub]
  apply (compressed_square hQ hq h).trans
  have hh := sandwich_herm (clip_error hD hR hJ) hQ
  rwa [mul_smul_comm,smul_mul_assoc] at hh

theorem cut_polynomial (hQ : IsSelfAdjoint Q) (hq : Q*Q = Q) (hD : IsSelfAdjoint D)
    (hR : 0 < R) (hJ : 0 < J) (hv : 0 < v) (k : ℕ) :
    (cfc (trigger v) (cutMatrix Q D R))^2 ≤ lead k v • (Q*D*Q)^(2*k) +
      ∑ i ∈ range k, weight k J R v (i+1) • longTerm (Q*D*Q) Q D J i := by
  apply polynomial_upper hR hv (cut_self hQ D R) (compressed_self hQ hD)
  · exact compressed_bound hQ hq IsSelfAdjoint.cfc (sq_nonneg R) (clip_bound hD hR.le)
  · exact cut_error hQ hq hD hR hJ
  · exact high_bound (cut_self hQ D R) hv k

variable {Γ U : Type*} [AddCommGroup Γ] [Fintype U] [AddCommGroup H]
  (S : Steps Γ H U)

def Steps.trim (a : ℝ) (B : Finset H) (R : ℝ) : Symbol Γ H :=
  fun ξ => cutMatrix (gate Γ B ξ) (S.full a ξ) R

def Steps.detect (a : ℝ) (B : Finset H) (R v : ℝ) : Symbol Γ H :=
  fun ξ => cfc (trigger v) (S.trim a B R ξ)

omit [Fintype H] [DecidableEq H] [AddCommGroup H] in
theorem real_smul_eq (d : ℝ) (A : Mat H) : d • A = (d:ℂ) • A := by
  ext x y
  simp [Complex.real_smul]

theorem Steps.detect_square [Fintype Γ] (hS : S.Symmetric) (B : Finset H) (a : ℝ)
    (hR : 0 < R) (hJ : 0 < J) (hv : 0 < v) (k : ℕ) (ξ : AddChar Γ ℂ) :
    (S.detect a B R v ξ)^2 ≤ S.positive a B k J R v ξ := by
  have hq : gate Γ B ξ * gate Γ B ξ = gate Γ B ξ := congrFun (gate_gate (Γ:=Γ) B) ξ
  have h := cut_polynomial (gate_hermitian (Γ:=Γ) B ξ).isSelfAdjoint hq
    (S.full_hermitian hS a ξ).isSelfAdjoint hR hJ hv k
  simp only [Steps.detect,Steps.trim,Steps.positive,Steps.extra,Steps.restrict,Pi.add_apply,
    Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,Finset.sum_apply]
  simpa only [real_smul_eq,longTerm] using h

end
end Qrt2.Small

end

section

/-!
Order estimates for shifted matrix averages. We use the Loewner order,
so that these inequalities have no dependence on the dimension.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H ι Γ : Type*} [Fintype H] [DecidableEq H] [AddCommGroup Γ]
  {A B Q : Mat H} {d : ℝ}

structure UnitCap (A : Mat H) : Prop where
  nn : 0 ≤ A
  le : A ≤ 1

namespace UnitCap

omit [Fintype H] in
theorem self (h : UnitCap A) : IsSelfAdjoint A := (Matrix.nonneg_iff_posSemidef.mp h.nn).1.isSelfAdjoint

theorem sq_nn (h : UnitCap A) : 0 ≤ A^2 := by
  rw [pow_two]
  simpa only [h.self.star_eq] using star_mul_self_nonneg A

theorem sq_le (h : UnitCap A) : A^2 ≤ A := by
  have he : Commute A (1-A) := (Commute.one_right A).sub_right (Commute.refl A)
  have h' := Commute.mul_nonneg h.nn (sub_nonneg.mpr h.le) he
  rwa [mul_sub,mul_one,← pow_two,sub_nonneg] at h'

theorem sq (h : UnitCap A) : UnitCap (A^2) := ⟨h.sq_nn,h.sq_le.trans h.le⟩

omit [Fintype H] in
theorem compl (h : UnitCap A) : UnitCap (1-A) :=
  ⟨sub_nonneg.mpr h.le,sub_le_self _ h.nn⟩

theorem sand_le (h : UnitCap A) (k : UnitCap B) : B*A*B ≤ B^2 := by
  simpa only [mul_one,pow_two] using sandwich_herm h.le k.self

theorem sand (h : UnitCap A) (k : UnitCap B) : UnitCap (B*A*B) := by
  have hh := star_left_conjugate_nonneg h.nn B
  rw [k.self.star_eq] at hh
  exact ⟨hh,(h.sand_le k).trans k.sq.le⟩

theorem projection (hQ : IsSelfAdjoint Q) (hq : Q*Q = Q) : UnitCap Q := by
  have hh := star_mul_self_nonneg Q
  rw [hQ.star_eq,hq] at hh
  exact ⟨hh,projection_le hQ hq⟩

theorem spect (v : ℝ) (A : Mat H) : UnitCap (cfc (trigger v) A) := by
  exact ⟨cfc_nonneg (fun x _ => trigger_nonneg v x),
    cfc_le_one _ _ (fun x _ => trigger_le v x)⟩

theorem power_nonneg (h : UnitCap A) (n : ℕ) : 0 ≤ A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact Commute.mul_nonneg ih h.nn ((Commute.refl A).pow_left n)

end UnitCap

omit [Fintype H] [DecidableEq H] in
theorem hermitian_diag_im (h : IsSelfAdjoint A) (i : H) : (A i i).im = 0 := by
  have he := congrArg (fun X : Mat H => (X i i).im) h.star_eq
  simp only [Matrix.star_apply,Complex.star_def,Complex.conj_im] at he
  linarith

omit [Fintype H] [DecidableEq H] in
theorem hermitian_expect (s : Finset ι) {f : ι → Mat H}
    (h : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (𝔼 i ∈ s, f i) := by
  change star _ = _
  rw [expect,star_smul,star_trivial,star_sum]
  exact congrArg (_ • ·) (sum_congr rfl fun i hi => (h i hi).star_eq)

omit [Fintype H] in
theorem diag_le_eye (h : IsSelfAdjoint A)
    (hoff : ∀ x y, x ≠ y → A x y = 0)
    (hd : ∀ x, (A x x).re ≤ d) : A ≤ d • (1 : Mat H) := by
  let D := fun x => (d:ℂ) - A x x
  have he : d • (1 : Mat H) - A = Matrix.diagonal D := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [D,Complex.real_smul]
    · simp [hxy,hoff _ _ hxy]
  rw [Matrix.le_iff,he]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (d:ℂ) - A i i
  rw [Complex.nonneg_iff]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,hermitian_diag_im h,
    sub_zero,sub_nonneg]
  exact ⟨hd i,trivial⟩

variable [Fintype Γ] {F G : Symbol Γ H}

omit [Fintype H] in
theorem MeanCap.order (h : MeanCap F d) (hf : ∀ ξ, IsSelfAdjoint (F ξ)) :
    (𝔼 ξ, F ξ) ≤ d • (1 : Mat H) := by
  apply diag_le_eye (hermitian_expect _ (fun i _ => hf i))
  · intro x y hxy
    rw [← coeff_mean]
    exact norm_le_zero_iff.mp (by simpa [hxy] using h x y)
  · intro x
    rw [← coeff_mean]
    exact (Complex.re_le_norm _).trans (by simpa using h x x)

theorem square_order (h : MeanCap F d) (hG : ∀ ξ, UnitCap (G ξ))
    (hF : ∀ ξ, (G ξ)^2 ≤ F ξ) :
    (𝔼 ξ, (G ξ)^2) ≤ d • (1 : Mat H) := by
  apply (expect_le_expect fun ξ _ => hF ξ).trans
  exact h.order fun ξ => (Matrix.nonneg_iff_posSemidef.mp ((hG ξ).sq_nn.trans (hF ξ))).1.isSelfAdjoint

omit [Fintype Γ] in
theorem mix_order {p : ι → AddChar Γ ℂ} {w : ι → ℝ} {s : Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ ξ, F ξ ≤ G ξ) (ξ : AddChar Γ ℂ) :
    mix s p w F ξ ≤ mix s p w G ξ := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply,shift,← real_smul_eq]
  exact sum_le_sum fun i hi => smul_le_smul_of_nonneg_left (h _) (hw i hi)

omit [Fintype Γ] in
theorem mix_pos {p : ι → AddChar Γ ℂ} {w : ι → ℝ} {s : Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ ξ, 0 ≤ F ξ) (ξ : AddChar Γ ℂ) :
    0 ≤ mix s p w F ξ := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply,shift,← real_smul_eq]
  exact sum_nonneg fun i hi => smul_nonneg (hw i hi) (h _)

end
end Qrt2.Small

end

section

/-!
The large directions of a positive matrix are extracted with a Lipschitz
ramp. All estimates use the order of the original factors.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H : Type*} [Fintype H] [DecidableEq H]
  {A B Q : Mat H} {d : ℝ}

def screen (d : ℝ) (A : Mat H) : Mat H := cfc (trigger (d/2)) A

theorem screen_cap (d : ℝ) (A : Mat H) : UnitCap (screen d A) := UnitCap.spect _ _

omit [Fintype H] [DecidableEq H] in
theorem pos_self (ha : 0 ≤ A) : IsSelfAdjoint A :=
  (Matrix.nonneg_iff_posSemidef.mp ha).1.isSelfAdjoint

theorem norm_of_cap (ha : 0 ≤ A) (hd : 0 ≤ d) (h : A ≤ d • (1 : Mat H)) : ‖A‖ ≤ d := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A hd ha,Algebra.algebraMap_eq_smul_one]
  exact h

theorem UnitCap.norm_le (h : UnitCap A) : ‖A‖ ≤ 1 :=
  norm_of_cap h.nn zero_le_one (by simpa using h.le)

theorem screen_upper (ha : 0 ≤ A) (hd : 0 < d) (n : ℕ) :
    screen d A ≤ ((2/d)^n) • A^n := by
  have hs := pos_self ha
  have h : ∀ x ∈ spectrum ℝ A, trigger (d/2) x ≤ (2/d)^n * x^n := by
    intro x hx
    have h₀ := spectrum_nonneg_of_nonneg ha hx
    by_cases h' : |x| ≤ d/2
    · rw [trigger_off (by positivity) h']
      positivity
    rw [← mul_pow]
    apply (trigger_le _ _).trans
    apply one_le_pow₀
    rw [abs_of_nonneg h₀] at h'
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith
  have he := cfc_mono h (mat_cont hs _) (mat_cont hs _)
  rw [cfc_const_mul _ _ A (mat_cont hs _),cfc_pow_id _ _ hs] at he
  exact he

theorem screen_le (ha : 0 ≤ A) (hd : 0 < d) :
    screen d A ≤ (2/d) • A := by simpa only [pow_one] using screen_upper ha hd 1

theorem screen_low (ha : 0 ≤ A) (hd : 0 < d) (n : ℕ) :
    (1 - (screen d A)^n) * A * (1 - (screen d A)^n) ≤ d • (1 : Mat H) := by
  have hs := pos_self ha
  let f (x : ℝ) := 1 - (trigger (d/2) x)^n
  have he : cfc f A = 1 - (screen d A)^n := by
    unfold f screen
    rw [cfc_sub (fun _ : ℝ => 1) (fun x => (trigger (d/2) x)^n) A (mat_cont hs _) (mat_cont hs _),
      cfc_const_one ℝ A hs,cfc_pow _ _ _ (mat_cont hs _) hs]
  have h : ∀ x ∈ spectrum ℝ A, f x * x * f x ≤ d := by
    intro x hx
    have h₀ := spectrum_nonneg_of_nonneg ha hx
    by_cases h' : d ≤ x
    · have he' : trigger (d/2) x = 1 :=
        trigger_on (by positivity) (by rw [abs_of_nonneg h₀]; linarith)
      simpa [f,he'] using hd.le
    have hf : 0 ≤ f x := sub_nonneg.mpr (pow_le_one₀ (trigger_nonneg _ _) (trigger_le _ _))
    have hf' : f x ≤ 1 := sub_le_self _ (pow_nonneg (trigger_nonneg _ _) _)
    exact (mul_le_of_le_one_right (mul_nonneg hf h₀) hf').trans
      ((mul_le_of_le_one_left h₀ hf').trans (le_of_not_ge h'))
  have hh := cfc_mono (g:=fun _ => d) h (mat_cont hs _) (mat_cont hs _)
  rw [cfc_mul (fun x => f x*x) f A (mat_cont hs _) (mat_cont hs _),
    cfc_mul f (fun x => x) A (mat_cont hs _) (mat_cont hs _),he,cfc_id' ℝ A hs,
    cfc_const _ _ hs,Algebra.algebraMap_eq_smul_one] at hh
  exact hh

theorem screen_low_one (ha : 0 ≤ A) (hd : 0 < d) :
    (1 - screen d A) * A * (1 - screen d A) ≤ d • (1 : Mat H) := by
  simpa only [pow_one] using screen_low ha hd 1

theorem norm_sq_of_le (hd : 0 ≤ d) (h : A * star A ≤ d • (1 : Mat H)) :
    ‖A‖^2 ≤ d := by
  rw [pow_two,← CStarRing.norm_self_mul_star]
  exact norm_of_cap (mul_star_self_nonneg A) hd h

theorem norm_sq_of_star_le (hd : 0 ≤ d) (h : star A * A ≤ d • (1 : Mat H)) :
    ‖A‖^2 ≤ d := by
  rw [pow_two,← CStarRing.norm_star_mul_self]
  exact norm_of_cap (star_mul_self_nonneg A) hd h

theorem screen_error (ha : 0 ≤ A) (hb : UnitCap B) (hd : 0 < d) (h : B^2 ≤ A) :
    ‖(1 - screen d A) * B‖^2 ≤ d := by
  have hh := (screen_cap d A).compl.self
  apply norm_sq_of_le hd.le
  rw [star_mul,hh.star_eq,hb.self.star_eq]
  have he := (sandwich_herm h hh).trans (screen_low_one ha hd)
  simpa only [pow_two,mul_assoc] using he

theorem screen_bilateral (ha : 0 ≤ A) (hb : UnitCap B) (hq : UnitCap Q)
    (hd : 0 < d) (h : Q * B^2 * Q ≤ A) :
    ‖B * (Q * (1 - (screen d A)^2) * Q)‖^2 ≤ d := by
  let W := 1 - (screen d A)^2
  have hw : IsSelfAdjoint W := (screen_cap d A).sq.compl.self
  have he : W * (Q * B^2 * Q) * W ≤ d • (1 : Mat H) :=
    (sandwich_herm h hw).trans (screen_low ha hd 2)
  have he' : Q * (W * (Q * B^2 * Q) * W) * Q ≤ d • (1 : Mat H) := by
    apply (sandwich_herm he hq.self).trans
    rw [mul_smul_comm,mul_one,smul_mul_assoc,← pow_two]
    exact smul_le_smul_of_nonneg_left hq.sq.le hd.le
  apply norm_sq_of_star_le hd.le
  change star (B*(Q*W*Q)) * (B*(Q*W*Q)) ≤ _
  simpa only [star_mul,hw.star_eq,hb.self.star_eq,hq.self.star_eq,pow_two,mul_assoc] using he'

end
end Qrt2.Small

end

section

/-!
Trace comparison for the secondary operator. The real part of the
unnormalized trace is used throughout this module.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H Γ ι : Type*} [Fintype H] [AddCommGroup Γ]
  {A B : Mat H} {d : ℝ}

def trR (A : Mat H) := (Matrix.trace A).re

theorem trR_eq (A : Mat H) : trR A = ∑ x, (A x x).re := by
  simp [trR,Matrix.trace,Complex.re_sum]

theorem trR_mono (h : A ≤ B) : trR A ≤ trR B := by
  have ht := (Matrix.le_iff.mp h).trace_nonneg
  rw [Matrix.trace_sub,Complex.nonneg_iff,Complex.sub_re,sub_nonneg] at ht
  exact ht.1

theorem trR_swap (A B : Mat H) : trR (A * B) = trR (B * A) := by
  unfold trR
  rw [Matrix.trace_mul_comm]

theorem trR_smul (r : ℝ) (A : Mat H) : trR (r • A) = r * trR A := by
  rw [trR,trR,Matrix.trace_smul,Complex.real_smul]
  simp

theorem trR_mean (I : Finset ι) (F : ι → Mat H) :
    trR (𝔼 i ∈ I, F i) = 𝔼 i ∈ I, trR (F i) := by
  simp only [trR_eq,mean_apply,expect_sum_comm]
  apply sum_congr rfl
  intro x _
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum]

variable [DecidableEq H]

theorem trR_eye (d : ℝ) : trR (d • (1 : Mat H)) = d * Fintype.card H := by
  simp [trR]

theorem trR_sand (h : UnitCap A) (hb : 0 ≤ B) : trR (A*B*A) ≤ trR B := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  calc
    _ = trR (X*A^2*star X) := by
      rw [← mul_assoc,mul_assoc _ X A,trR_swap]
      simp only [pow_two,mul_assoc]
    _ ≤ trR (X*1*star X) := trR_mono (by
      simpa only [star_star] using sandwich_le h.sq.le (star X))
    _ = _ := by rw [mul_one,trR_swap]

variable [Fintype Γ] {T : Symbol Γ H}

omit [DecidableEq H] in
theorem diagMean_eq_trR (h : ∀ ξ, 0 ≤ T ξ) :
    diagMean T = trR (𝔼 ξ, T ξ) / Fintype.card H := by
  rw [diagMean,trR_eq]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [coeff_mean]
  have hn : 0 ≤ 𝔼 ξ, T ξ := by
    have hh := expect_le_expect (s:=univ) (f:=fun _ => (0 : Mat H)) (g:=T)
      (fun ξ _ => h ξ)
    simpa using hh
  have hd := (Matrix.nonneg_iff_posSemidef.mp hn).diag_nonneg (i:=x)
  obtain ⟨h₁,h₂⟩ := Complex.nonneg_iff.mp hd
  have he : (((𝔼 ξ, T ξ) x x).re:ℂ) = (𝔼 ξ, T ξ) x x := by
    apply Complex.ext
    · rfl
    · exact h₂
  have hh := congrArg norm he
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁,eq_comm] at hh

omit [DecidableEq H] in
theorem diag_average_le (h : ∀ ξ, 0 ≤ T ξ)
    (ht : trR (𝔼 ξ, T ξ) ≤ d * Fintype.card H) (hd : 0 ≤ d) :
    diagMean T ≤ d := by
  rw [diagMean_eq_trR h]
  apply (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)).trans
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hd (div_self_le_one _)

end
end Qrt2.Small

end

section

/-!
Physical-coordinate covariance under small-prime frequency shifts.
The twists are star algebra homomorphisms, hence persist after the
spectral truncation and after each of the matrix screens.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [AddCommGroup H] [Fintype H] [DecidableEq H]

def twist (w : AddChar H ℂ) (A : Mat H) : Mat H :=
  Matrix.of fun x y => w (y-x) * A x y

omit [Fintype H] [DecidableEq H] in
theorem twist_entry (w : AddChar H ℂ) (A : Mat H) (x y : H) :
    twist w A x y = w (y-x) * A x y := rfl

def twistHom (w : AddChar H ℂ) : Mat H →⋆ₐ[ℂ] Mat H where
  toFun := twist w
  map_add' A B := by ext x y; simp [twist_entry,mul_add]
  map_zero' := by ext x y; simp [twist_entry]
  map_mul' A B := by
    ext x y
    simp only [twist_entry,Matrix.mul_apply,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [mul_mul_mul_comm (w (z-x)),← AddChar.map_add_eq_mul,
      show z-x+(y-z)=y-x by abel]
  map_one' := by
    ext x y
    by_cases h : x = y
    · subst y; simp [twist_entry]
    · simp [twist_entry,h]
  commutes' c := by
    ext x y
    rw [twist_entry,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply]
    by_cases h : x = y
    · subst y; simp
    · simp [h]
  map_star' A := by
    ext x y
    rw [twist_entry,Matrix.star_apply,Matrix.star_apply,twist_entry,star_mul,
      Complex.star_def,← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,neg_sub,mul_comm]

theorem twistHom_apply (w : AddChar H ℂ) (A : Mat H) (x y : H) :
    twistHom w A x y = w (y-x) * A x y := rfl

theorem twist_cfc (w : AddChar H ℂ) (f : ℝ → ℝ) {A : Mat H} (h : IsSelfAdjoint A) :
    twistHom w (cfc f A) = cfc f (twistHom w A) :=
  (twistHom w).map_cfc f A (mat_cont h _)
    ((twistHom w).toLinearMap.continuous_of_finiteDimensional) h (h.map (twistHom w))

variable {τ : AddChar H ℂ → AddChar Γ ℂ} {A B : Symbol Γ H}

def Covariant (τ : AddChar H ℂ → AddChar Γ ℂ) (A : Symbol Γ H) :=
  ∀ ξ w, A (ξ+τ w) = twistHom w (A ξ)

namespace Covariant

theorem id : Covariant τ (1 : Symbol Γ H) := by
  intro ξ w
  simp

theorem mul (hA : Covariant τ A) (hB : Covariant τ B) : Covariant τ (A*B) := by
  intro ξ w
  rw [Pi.mul_apply,Pi.mul_apply,hA,hB,map_mul]

theorem add (hA : Covariant τ A) (hB : Covariant τ B) : Covariant τ (A+B) := by
  intro ξ w
  rw [Pi.add_apply,Pi.add_apply,hA,hB,map_add]

theorem sub (hA : Covariant τ A) (hB : Covariant τ B) : Covariant τ (A-B) := by
  intro ξ w
  rw [Pi.sub_apply,Pi.sub_apply,hA,hB,map_sub]

theorem pow (hA : Covariant τ A) (n : ℕ) : Covariant τ (A^n) := by
  intro ξ w
  rw [Pi.pow_apply,Pi.pow_apply,hA,map_pow]

theorem scale (hA : Covariant τ A) (c : ℂ) : Covariant τ (c • A) := by
  intro ξ w
  rw [Pi.smul_apply,Pi.smul_apply,hA,map_smul]

theorem sum {s : Finset ι} {F : ι → Symbol Γ H} (h : ∀ i ∈ s, Covariant τ (F i)) :
    Covariant τ (∑ i ∈ s, F i) := by
  intro ξ w
  rw [Finset.sum_apply,Finset.sum_apply,map_sum]
  exact sum_congr rfl fun i hi => h i hi _ _

theorem shift (hA : Covariant τ A) (δ : AddChar Γ ℂ) :
    Covariant τ (Small.shift δ A) := by
  intro ξ w
  simp only [Small.shift,add_right_comm ξ _ δ]
  exact hA _ w

theorem mix (hA : Covariant τ A) (s : Finset ι) (p : ι → AddChar Γ ℂ) (a : ι → ℝ) :
    Covariant τ (Small.mix s p a A) :=
  sum fun i _ => (hA.shift (p i)).scale (a i)

theorem spectral (hA : Covariant τ A) (hs : ∀ ξ, IsSelfAdjoint (A ξ)) (f : ℝ → ℝ) :
    Covariant τ (fun ξ => cfc f (A ξ)) := by
  intro ξ w
  change cfc f (A (ξ+τ w)) = twistHom w (cfc f (A ξ))
  rw [hA ξ w,twist_cfc w f (hs ξ)]

theorem gate (B : Finset H) : Covariant τ (Small.gate Γ B) := by
  intro ξ w
  apply Matrix.ext
  intro x y
  rw [twistHom_apply]
  by_cases h : x = y
  · subst y; simp [Small.gate]
  · simp [Small.gate,h]

end Covariant

variable [Fintype Γ]

omit [Fintype H] [DecidableEq H] [AddCommGroup H] in
theorem mean_shift (δ : AddChar Γ ℂ) (A : Symbol Γ H) :
    (𝔼 ξ, A (ξ+δ)) = 𝔼 ξ, A ξ := by
  rw [expect,expect]
  exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.addRight δ) A)

theorem Covariant.offdiag (hA : Covariant τ A) {x y : H} (hxy : x ≠ y) :
    (𝔼 ξ, A ξ) x y = 0 := by
  obtain ⟨w,hw⟩ := (AddChar.exists_apply_ne_zero (a:=y-x)).mpr (sub_ne_zero.mpr hxy.symm)
  have he : w (y-x) * (𝔼 ξ, A ξ) x y = (𝔼 ξ, A ξ) x y := by
    calc
      _ = (𝔼 ξ, A (ξ+τ w)) x y := by
        simp only [mean_apply,hA _ w,twistHom_apply,mul_expect]
      _ = _ := by rw [mean_shift]
  by_contra hn
  exact hw ((mul_eq_right₀ hn).mp he)

theorem Covariant.selected (hA : Covariant τ A) (ha : ∀ ξ, 0 ≤ A ξ)
    {C : Finset H} {d : ℝ} (hd : 0 ≤ d) (hc : ∀ x ∈ C, x ∉ deleted A d) :
    (𝔼 ξ, Small.gate Γ C ξ * A ξ * Small.gate Γ C ξ) ≤ d • (1 : Mat H) := by
  let F := Small.gate Γ C * A * Small.gate Γ C
  have hF : Covariant τ F := ((Covariant.gate _).mul hA).mul (Covariant.gate _)
  change (𝔼 ξ, F ξ) ≤ _
  have hp (ξ : AddChar Γ ℂ) : IsSelfAdjoint (F ξ) :=
    compressed_self (gate_hermitian C ξ).isSelfAdjoint (pos_self (ha ξ))
  apply diag_le_eye (hermitian_expect _ (fun i _ => hp i))
  · exact fun _ _ h => hF.offdiag h
  intro x
  by_cases hx : x ∈ C
  · have he : (𝔼 ξ, F ξ) x x = coeff A 0 x x := by
      rw [coeff_mean]
      simp only [F,mean_apply,mul_gate_apply,gate_mul_apply,ite_eq_left hx]
    rw [he]
    apply (Complex.re_le_norm _).trans
    exact le_of_not_gt fun h => hc _ hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  · have he : (𝔼 ξ, F ξ) x x = 0 := by
      simp only [F,mean_apply,mul_gate_apply,ite_eq_right hx,expect_const univ_nonempty]
    simpa [he] using hd

namespace Steps

variable {U : Type*} [Fintype U] (S : Steps Γ H U)

def Compatible (S : Steps Γ H U) (τ : AddChar H ℂ → AddChar Γ ℂ) :=
  ∀ w u, (τ w) (S.freq (S.val u)) = w (S.tag (S.val u))

omit [Fintype Γ] in
theorem full_covariant (h : S.Compatible τ) (a : ℝ) : Covariant τ (S.full a) := by
  intro ξ w
  apply Matrix.ext
  intro x y
  rw [twistHom_apply,full_apply,full_apply,mul_sum]
  apply sum_congr rfl
  intro u _
  split_ifs with he
  · rw [AddChar.add_apply,h w u,← he,add_sub_cancel_left]
    ring
  · rw [mul_zero]

omit [Fintype Γ] in
theorem restrict_covariant (h : S.Compatible τ) (a : ℝ) (B : Finset H) :
    Covariant τ (S.restrict a B) :=
  ((Covariant.gate _).mul (S.full_covariant h a)).mul (Covariant.gate _)

omit [Fintype Γ] in
theorem extra_covariant (h : S.Compatible τ) (a : ℝ) (B : Finset H) (i J : ℕ) :
    Covariant τ (S.extra a B i J) := by
  have hM := (S.restrict_covariant h a B).pow i
  have hD := (S.full_covariant h a).pow (2*J)
  exact ((((hM.mul (Covariant.gate _)).mul hD).mul (Covariant.gate _))).mul hM

omit [Fintype Γ] in
theorem positive_covariant (h : S.Compatible τ) (a : ℝ) (B : Finset H) (k J : ℕ) (R v : ℝ) :
    Covariant τ (S.positive a B k J R v) := by
  apply Covariant.add
  · exact ((S.restrict_covariant h a B).pow _).scale _
  · exact Covariant.sum fun i _ => (S.extra_covariant h a B i J).scale _

theorem detect_covariant (h : S.Compatible τ) (hs : S.Symmetric) (a : ℝ) (B : Finset H)
    (R v : ℝ) : Covariant τ (S.detect a B R v) := by
  have ht : Covariant τ (S.trim a B R) := by
    have hD := (S.full_covariant h a).spectral
      (fun ξ => (S.full_hermitian hs a ξ).isSelfAdjoint) (clip R)
    exact ((Covariant.gate B).mul hD).mul (Covariant.gate _)
  exact ht.spectral (fun ξ => cut_self (gate_hermitian B ξ).isSelfAdjoint _ _) (trigger v)

end Steps

end
end Qrt2.Small

end

section

/-!
Large-direction extraction for the mean of the short polynomial.
The secondary operator is supported on vertices selected by a trace
bound, while the primary operator is small in the marked directions.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype H] [DecidableEq H]
  {S E A B : Symbol Γ H} {d a b : ℝ} {L : Finset ι} {p : ι → AddChar Γ ℂ}

def mask (d : ℝ) (S : Symbol Γ H) : Symbol Γ H := fun ξ => screen d (S ξ)

def spread (L : Finset ι) (p : ι → AddChar Γ ℂ) (A : Symbol Γ H) : Symbol Γ H :=
  ∑ i ∈ L, shift (p i) (A^2)

theorem spread_apply (L : Finset ι) (p : ι → AddChar Γ ℂ) (A : Symbol Γ H)
    (ξ : AddChar Γ ℂ) :
    spread L p A ξ = ∑ i ∈ L, (A (ξ+p i))^2 := by
  simp only [spread,Finset.sum_apply,shift,Pi.pow_apply]

theorem spread_pos (L : Finset ι) (p : ι → AddChar Γ ℂ)
    (hA : ∀ ξ, UnitCap (A ξ)) (ξ : AddChar Γ ℂ) :
    0 ≤ spread L p A ξ := by
  rw [spread_apply]
  exact sum_nonneg fun i _ => (hA _).sq_nn

theorem spread_ge (p : ι → AddChar Γ ℂ) (hA : ∀ ξ, UnitCap (A ξ))
    {i : ι} (hi : i ∈ L) (ξ : AddChar Γ ℂ) :
    (A (ξ+p i))^2 ≤ spread L p A ξ := by
  rw [spread_apply]
  exact single_le_sum (f:=fun i => (A (ξ+p i))^2) (fun _ _ => (hA _).sq_nn) hi

theorem mask_cap (d : ℝ) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    UnitCap (mask d S ξ) := screen_cap d (S ξ)

theorem mask_error (p : ι → AddChar Γ ℂ) (hA : ∀ ξ, UnitCap (A ξ)) (hd : 0 < d)
    {i : ι} (hi : i ∈ L) (ξ : AddChar Γ ℂ) :
    ‖(1-mask d (spread L p A) ξ) * A (ξ+p i)‖^2 ≤ d :=
  screen_error (spread_pos L p hA ξ) (hA _) hd (spread_ge p hA hi ξ)

section mean

variable [Fintype Γ]

theorem screen_average (hS : ∀ ξ, 0 ≤ S ξ) (hd : 0 < d) {n : ℕ}
    (h : (𝔼 ξ, (S ξ)^n) ≤ a • (1 : Mat H)) :
    (𝔼 ξ, (mask d S ξ)^2) ≤ ((2/d)^n * a) • (1 : Mat H) := by
  have he : ∀ ξ, (mask d S ξ)^2 ≤ (2/d)^n • (S ξ)^n :=
    fun ξ => (mask_cap d S ξ).sq_le.trans (screen_upper (hS ξ) hd n)
  apply (expect_le_expect fun i _ => he i).trans
  rw [← smul_expect,← smul_smul]
  exact smul_le_smul_of_nonneg_left h (by positivity)

theorem spread_average (L : Finset ι) (p : ι → AddChar Γ ℂ)
    (h : (𝔼 ξ, (A ξ)^2) ≤ a • (1 : Mat H)) :
    (𝔼 ξ, spread L p A ξ) ≤ ((L.card : ℝ)*a) • (1 : Mat H) := by
  simp only [spread_apply,expect_sum_comm]
  have hh (i : ι) : (𝔼 ξ, (A (ξ+p i))^2) ≤ a • (1 : Mat H) := by
    rw [mean_shift (p i) (fun ξ => (A ξ)^2)]
    exact h
  apply (sum_le_sum (s:=L) fun i _ => hh i).trans
  rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

theorem mask_rare (L : Finset ι) (p : ι → AddChar Γ ℂ)
    (hA : ∀ ξ, UnitCap (A ξ)) (hd : 0 < d)
    (h : (𝔼 ξ, (A ξ)^2) ≤ a • (1 : Mat H)) (ha : 0 ≤ a) :
    ‖𝔼 ξ, mask d (spread L p A) ξ ^ 4‖ ≤ (2/d) * ((L.card:ℝ)*a) := by
  let Z := spread L p A
  have hn (ξ) : 0 ≤ mask d Z ξ ^ 4 := (mask_cap d Z ξ).power_nonneg 4
  have hp : 0 ≤ 𝔼 ξ, mask d Z ξ ^ 4 := by
    simpa using expect_le_expect (s:=univ) (f:=fun _ => (0:Mat H)) (fun i _ => hn i)
  apply norm_of_cap hp (by positivity)
  have hh := screen_average (spread_pos L p hA) hd (n:=1) (a:=(L.card:ℝ)*a)
    (by simpa only [pow_one] using spread_average L p h)
  rw [pow_one] at hh
  apply le_trans _ hh
  apply expect_le_expect
  intro ξ _
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  exact (mask_cap d Z ξ).sq.sq_le

end mean

def aggregate (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ) (E S : Symbol Γ H) : Symbol Γ H :=
  E * spread L p (mask d S) * E

def guardOp (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ) (E S : Symbol Γ H) : Symbol Γ H :=
  mask d (aggregate L p d E S)

def primary (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ) (E S : Symbol Γ H) : Symbol Γ H :=
  E * (1 - (guardOp L p d E S)^2) * E

def released (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ) (E S : Symbol Γ H) : Symbol Γ H :=
  E * (guardOp L p d E S)^2 * E

def secondary (C : Finset H) (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (E S : Symbol Γ H) : Symbol Γ H :=
  gate Γ C * released L p d E S * gate Γ C

theorem primary_add (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ) (E S : Symbol Γ H) :
    primary L p d E S + released L p d E S = E^2 := by
  rw [primary,released,mul_sub,mul_one,sub_mul,sub_add_cancel,← pow_two]

theorem aggregate_pos (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    0 ≤ aggregate L p d E S ξ := by
  have h := star_left_conjugate_nonneg (spread_pos L p (mask_cap d S) ξ) (E ξ)
  rw [(hE ξ).self.star_eq] at h
  exact h

theorem guard_cap (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (E S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    UnitCap (guardOp L p d E S ξ) := mask_cap d _ ξ

theorem primary_cap (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    UnitCap (primary L p d E S ξ) :=
  (guard_cap L p d E S ξ).sq.compl.sand (hE ξ)

theorem released_cap (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    UnitCap (released L p d E S ξ) :=
  (guard_cap L p d E S ξ).sq.sand (hE ξ)

theorem gate_cap (B : Finset H) (ξ : AddChar Γ ℂ) : UnitCap (gate Γ B ξ) :=
  UnitCap.projection (gate_hermitian B ξ).isSelfAdjoint (congrFun (gate_gate B) ξ)

theorem secondary_cap (C : Finset H) (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    UnitCap (secondary C L p d E S ξ) :=
  (released_cap L p d hE S ξ).sand (gate_cap C ξ)

theorem primary_le (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    (primary L p d E S ξ)^2 ≤ (E ξ)^2 :=
  (primary_cap L p d hE S ξ).sq_le.trans ((guard_cap L p d E S ξ).sq.compl.sand_le (hE ξ))

theorem secondary_le (C : Finset H) (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    (secondary C L p d E S ξ)^2 ≤ gate Γ C ξ * (E ξ)^2 * gate Γ C ξ := by
  apply (secondary_cap C L p d hE S ξ).sq_le.trans
  exact sandwich_herm ((guard_cap L p d E S ξ).sq.sand_le (hE ξ)) (gate_cap C ξ).self

theorem primary_mark (p : ι → AddChar Γ ℂ) (hd : 0 < d)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) {i : ι} (hi : i ∈ L) (ξ : AddChar Γ ℂ) :
    ‖mask d S (ξ+p i) * primary L p d E S ξ‖^2 ≤ d :=
  screen_bilateral (aggregate_pos L p d hE S ξ) (mask_cap d S _) (hE ξ) hd
    (sandwich_herm (spread_ge p (mask_cap d S) hi ξ) (hE ξ).self)

end
end Qrt2.Small

end

section

/-!
The second selection uses only a normalized trace estimate. Covariance
turns it into an operator bound on all retained physical coordinates.
-/

namespace Qrt2.Small
open Finset
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype H] [DecidableEq H]
  {S E A B : Symbol Γ H} {d a b : ℝ} {L : Finset ι} {p : ι → AddChar Γ ℂ}

theorem released_trace (L : Finset ι) (p : ι → AddChar Γ ℂ) (hd : 0 < d)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    trR (released L p d E S ξ) ≤ (2/d) * trR (spread L p (mask d S) ξ) := by
  have ha := aggregate_pos L p d hE S ξ
  have hs := spread_pos L p (mask_cap d S) ξ
  have hh := (guard_cap L p d E S ξ).sq_le.trans (screen_le ha hd)
  apply (trR_sand (hE ξ) (guard_cap L p d E S ξ).sq_nn).trans
  apply (trR_mono hh).trans
  rw [trR_smul]
  exact mul_le_mul_of_nonneg_left (trR_sand (hE ξ) hs) (by positivity)

section mean

variable [Fintype Γ]

def releasedCost (s n : ℕ) (d a : ℝ) := (2/d) * ((s:ℝ) * ((2/d)^n * a))

theorem released_mean (L : Finset ι) (p : ι → AddChar Γ ℂ)
    (hd : 0 < d) (ha : 0 ≤ a) (hE : ∀ ξ, UnitCap (E ξ)) (hS : ∀ ξ, 0 ≤ S ξ)
    {n : ℕ} (hn : (𝔼 ξ, (S ξ)^n) ≤ a • (1 : Mat H)) :
    diagMean (released L p d E S) ≤ releasedCost L.card n d a := by
  apply diag_average_le (fun ξ => (released_cap L p d hE S ξ).nn)
  · rw [trR_mean]
    apply (expect_le_expect (fun ξ _ => released_trace L p hd hE S ξ)).trans
    rw [← mul_expect,← trR_mean,releasedCost,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := trR_mono (spread_average L p (screen_average hS hd hn))
    rwa [trR_eye] at hh
  · unfold releasedCost
    positivity

theorem primary_mean (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H) (ha : (𝔼 ξ, (E ξ)^2) ≤ a • (1 : Mat H)) :
    (𝔼 ξ, (primary L p d E S ξ)^2) ≤ a • (1 : Mat H) :=
  (expect_le_expect fun ξ _ => primary_le L p d hE S ξ).trans ha

theorem secondary_mean (C : Finset H) (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (S : Symbol Γ H)
    (ha : (𝔼 ξ, gate Γ C ξ * released L p d E S ξ * gate Γ C ξ) ≤ a • (1 : Mat H)) :
    (𝔼 ξ, (secondary C L p d E S ξ)^2) ≤ a • (1 : Mat H) :=
  (expect_le_expect fun ξ _ => (secondary_cap C L p d hE S ξ).sq_le).trans ha

end mean

variable [AddCommGroup H] {τ : AddChar H ℂ → AddChar Γ ℂ}

theorem Covariant.mask (hS : Covariant τ S) (h : ∀ ξ, 0 ≤ S ξ) (d : ℝ) :
    Covariant τ (Small.mask d S) :=
  hS.spectral (fun ξ => pos_self (h ξ)) _

theorem Covariant.spread (hS : Covariant τ S) (L : Finset ι) (p : ι → AddChar Γ ℂ) :
    Covariant τ (Small.spread L p S) :=
  Covariant.sum fun i _ => (hS.pow 2).shift (p i)

theorem released_covariant (L : Finset ι) (p : ι → AddChar Γ ℂ) (d : ℝ)
    (hE : ∀ ξ, UnitCap (E ξ)) (hS : ∀ ξ, 0 ≤ S ξ)
    (he : Covariant τ E) (hs : Covariant τ S) :
    Covariant τ (released L p d E S) := by
  have hy : Covariant τ (aggregate L p d E S) :=
    (he.mul ((hs.mask hS d).spread L p)).mul he
  have hh := hy.mask (aggregate_pos L p d hE S) d
  exact (he.mul (hh.pow 2)).mul he

variable [Fintype Γ]

theorem select_secondary {α : Type*} (I : Finset α) (B : Finset H)
    (A : α → Symbol Γ H) (d ε : α → ℝ)
    (hd : ∀ i ∈ I, 0 < d i)
    (hm : ∀ i ∈ I, diagMean (A i) ≤ d i * ε i)
    (hcov : ∀ i ∈ I, Covariant τ (A i))
    (hpos : ∀ i ∈ I, ∀ ξ, 0 ≤ A i ξ) :
    ∃ C ⊆ B, (((B \ C).card:ℝ) ≤ (∑ i ∈ I, ε i) * Fintype.card H) ∧
      ∀ i ∈ I, (𝔼 ξ, gate Γ C ξ * A i ξ * gate Γ C ξ) ≤ d i • (1 : Mat H) := by
  let F := I.biUnion fun i => deleted (A i) (d i)
  let C := B \ F
  refine ⟨C,sdiff_subset,?_,?_⟩
  · have hs : B \ C ⊆ F := by
      intro x hx
      obtain ⟨hb,hc'⟩ := mem_sdiff.mp hx
      exact of_not_not fun h => hc' (mem_sdiff.mpr ⟨hb,h⟩)
    calc
      _ ≤ (F.card:ℝ) := by exact_mod_cast card_le_card hs
      _ ≤ ∑ i ∈ I, ((deleted (A i) (d i)).card:ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => deleted_bound _ (hd i hi) (hm i hi)
  · intro i hi
    apply (hcov i hi).selected (hpos i hi) (hd i hi).le
    intro x hx hbad
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hbad⟩)

end
end Qrt2.Small

end

section

/-!
We use the nonzero-character amplitudes of Seven.Part004
(@zhengjieji, Apache-2.0). Their masses sum to one. At a nonzero
frequency the small extra term in sieve_character_bound is absorbed
by the same divisor estimate. The secondary lines still use the
complete additive character group.
-/

namespace Qrt2.Small
open Finset Seven
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ H P ι : Type*} [AddCommGroup Γ] [Fintype H] [DecidableEq H]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
  (π : ∀ p, Γ →+ F p)

def amp (i : SieveLabel F) := ‖sieveAmplitude F i‖^2

def smix (A : Symbol Γ H) : Symbol Γ H :=
  mix univ (sieveLift F π) (amp F) A

omit [Fintype H] [DecidableEq H] in
theorem amp_nn (i : SieveLabel F) : 0 ≤ amp F i := sq_nonneg _

theorem smix_pos {A : Symbol Γ H} (ha : ∀ ξ, 0 ≤ A ξ) (ξ : AddChar Γ ℂ) :
    0 ≤ smix F π A ξ := mix_pos (fun i _ => amp_nn F i) ha _

theorem smix_order {A B : Symbol Γ H} (h : ∀ ξ, A ξ ≤ B ξ) (ξ : AddChar Γ ℂ) :
    smix F π A ξ ≤ smix F π B ξ := mix_order (fun i _ => amp_nn F i) h _

omit [Fintype H] [DecidableEq H] in
theorem unif_mix [Fintype ι] (p : ι → AddChar Γ ℂ) (A : Symbol Γ H) (ξ : AddChar Γ ℂ) :
    mix univ p (fun _ => (Fintype.card ι:ℝ)⁻¹) A ξ = 𝔼 i, A (ξ+p i) := by
  ext x y
  simp only [mix,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,shift,mean_apply,Complex.ofReal_inv,Complex.ofReal_natCast,
    expect_eq_sum_div_card,card_univ,← mul_sum,div_eq_inv_mul]

omit [Fintype H] [DecidableEq H] in
theorem unif_mass [Fintype ι] [Nonempty ι] :
    (∑ _ : ι, (Fintype.card ι:ℝ)⁻¹) = 1 := by
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

omit [Fintype H] [DecidableEq H] [Fintype P] in
theorem unif_multiplier (p : P) (g : Γ) (hg : π p g ≠ 0) :
    multiplier univ (fun χ : AddChar (F p) ℂ => χ.compAddMonoidHom (π p))
      (fun _ => (Fintype.card (AddChar (F p) ℂ):ℝ)⁻¹) g = 0 := by
  simp only [multiplier,AddChar.compAddMonoidHom_apply,← mul_sum,AddChar.sum_apply_eq_ite,
    ite_eq_right hg,mul_zero]

def line (p : P) (A : Symbol Γ H) (ξ : AddChar Γ ℂ) :=
  𝔼 χ : AddChar (F p) ℂ, A (ξ + χ.compAddMonoidHom (π p))

variable [Fintype Γ] [AddCommGroup H] {U : Type*} [Fintype U] [Nonempty U]
  (S : Steps Γ H U) {T : Test} {B : Finset H} {a : ℝ}

omit [Fintype P] in
theorem Steps.test_line (ha : 0 ≤ a) (p : P)
    (h : ∀ n ≤ T.len, ∀ w : Fin n → U, S.freq (S.total w) ≠ 0 →
      π p (S.freq (S.total w)) ≠ 0) (B : Finset H) (ξ : AddChar Γ ℂ) :
    line F π p (S.test a T B) ξ = 𝔼 ψ, S.test a T B ψ := by
  rw [line,← unif_mix]
  exact S.positive_line ha T.radius T.level unif_mass
    (fun n hn w hw => unif_multiplier F π p _ (h n hn w hw)) _ _

omit [Fintype P] in
theorem Steps.line_cap {d : ℝ} (ha : 0 ≤ a) (p : P)
    (h : ∀ n ≤ T.len, ∀ w : Fin n → U, S.freq (S.total w) ≠ 0 →
      π p (S.freq (S.total w)) ≠ 0)
    (hs : S.Symmetric) (hR : 0 < T.R) (hJ : 0 < T.J) (hv : 0 < T.v)
    (hd : MeanCap (S.test a T B) d) (ξ : AddChar Γ ℂ) :
    line F π p ((S.detect a B T.R T.v)^2) ξ ≤ d • (1 : Mat H) := by
  have hh (β : AddChar Γ ℂ) : (S.detect a B T.R T.v β)^2 ≤ S.test a T B β :=
    S.detect_square hs B a hR hJ hv T.k β
  apply le_trans _ ((S.test_line F π ha p h B ξ).le.trans
    (hd.order fun β => pos_self ((UnitCap.spect _ _).sq_nn.trans (hh β))))
  exact expect_le_expect fun i _ => hh _

variable [∀ p, Nontrivial (F p)]

theorem Steps.smix_cap {l q s r : ℕ} {t d R N : ℝ} (ha : 0 ≤ a) (hw : S.NoWrap l)
    (hW : Word.Window t q S.val) (hg : Word.scaleGood t q)
    (hbud : Word.Budget l q s (Fintype.card U)) (hT : T.len*r ≤ l)
    (hs : S.Symmetric) (hR : 0 < T.R) (hJ : 0 < T.J) (hv : 0 < T.v)
    (hd : 0 ≤ d) (hA : MeanCap (S.test a T B) d) (hB : 0 < sieveB F)
    (hR' : 0 ≤ R) (hN : 0 ≤ N) (hW' : ∀ p, sieveW F p ≤ R)
    (hdiv : ∀ n ≤ T.len, ∀ w : Fin n → U, S.freq (S.total w) ≠ 0 →
      ((sieveBad F π (S.freq (S.total w))).card:ℝ) ≤ N) :
    (𝔼 ξ, smix F π (S.test a T B) ξ ^ r) ≤
      ((d + ((N*R + R*sieveB F) / sieveB F) * T.mixedCost (Fintype.card U) a r)^r) •
        (1 : Mat H) := by
  have hp (ξ : AddChar Γ ℂ) : 0 ≤ S.test a T B ξ :=
    (UnitCap.spect _ _).sq_nn.trans (S.detect_square hs B a hR hJ hv T.k ξ)
  have hh : MeanCap ((smix F π (S.test a T B))^r)
      ((d + ((N*R + R*sieveB F) / sieveB F) * T.mixedCost (Fintype.card U) a r)^r) := by
    refine S.test_secondary ha hw hW hg hbud T hT hd (by positivity) hA
      (sieve_amplitude_norm F hB) ?_
    intro n hn w hw'
    apply (sieve_character_bound F π _ hB hW').trans
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right (hdiv n hn w hw') hR') le_rfl) hB.le
  exact hh.order fun ξ => (pos_self (smix_pos F π hp ξ)).pow r

end
end Qrt2.Small

end

section

/-!
For the principal band we control the weighted sum of squared symbols
directly as a matrix. This retains the estimate after the arbitrary
polarizations needed for the creation operators. The nonzero labels
and their weights are those of Seven.Part004 (@zhengjieji, Apache-2.0).
-/

namespace Qrt2.Small
open Finset Seven
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ H P ι : Type*} [AddCommGroup Γ] [Fintype H] [DecidableEq H]
  {A B J : Mat H} {d b : ℝ}

theorem cap_of_norm (ha : 0 ≤ A) (hd : 0 ≤ d) (h : ‖A‖ ≤ d) : A ≤ d • (1 : Mat H) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (CStarAlgebra.norm_le_iff_le_algebraMap A hd ha).mp h

theorem square_of_mark (ha : UnitCap A) (hj : UnitCap J) (hd : 0 ≤ d)
    (h : ‖J*A‖^2 ≤ d) : J*A^2*J ≤ d • (1 : Mat H) := by
  have he : J*A^2*J = J*A * star (J*A) := by
    rw [star_mul,hj.self.star_eq,ha.self.star_eq,pow_two,mul_assoc,mul_assoc,mul_assoc]
  rw [he]
  apply cap_of_norm (mul_star_self_nonneg (J*A)) hd
  rwa [CStarRing.norm_self_mul_star,← sq]

theorem sand_split (ha : UnitCap A) (hj : UnitCap J) :
    A^2 ≤ (2:ℝ) • ((1-J)*A^2*(1-J) + J*A^2*J) := by
  let X := A * (1-J)
  let Y := A * J
  have he : X + Y = A := by simp [X,Y,mul_sub]
  have hx : star X * X = (1-J)*A^2*(1-J) := by
    simp only [X,star_mul,hj.compl.self.star_eq,ha.self.star_eq,pow_two,mul_assoc]
  have hy : star Y * Y = J*A^2*J := by
    simp only [Y,star_mul,hj.self.star_eq,ha.self.star_eq,pow_two,mul_assoc]
  rw [← hx,← hy,two_smul ℝ]
  calc
    _ = star (X+Y) * (X+Y) := by rw [he,ha.self.star_eq,pow_two]
    _ = star X * X + star Y * Y + (star X * Y + star Y * X) := by
      rw [star_add]; noncomm_ring
    _ ≤ _ := add_le_add le_rfl (inner_bound _ _)

theorem mark_average {s : Finset ι} {w : ι → ℝ} {U : ι → Mat H}
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (hu : ∀ i, UnitCap (U i)) (hd : 0 < d) (ha : 0 ≤ A)
    (h : (∑ i ∈ s, w i • (U i)^2) ≤ A)
    (he : ∀ i, ‖screen d A * U i‖^2 ≤ d) :
    (∑ i ∈ s, w i • (U i)^2) ≤ (4*d) • (1 : Mat H) := by
  let Z := screen d A
  have hz : UnitCap Z := screen_cap d _
  have h₁ : (∑ i ∈ s, w i • ((1-Z)*(U i)^2*(1-Z))) ≤ d • (1 : Mat H) := by
    have hh := (sandwich_herm h hz.compl.self).trans (screen_low_one ha hd)
    simpa only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc] using hh
  have h₂ : (∑ i ∈ s, w i • (Z*(U i)^2*Z)) ≤ d • (1 : Mat H) := by
    apply (sum_le_sum fun i _ => smul_le_smul_of_nonneg_left
      (square_of_mark (hu i) hz hd.le (he i)) (hw i)).trans
    rw [← sum_smul,hm,one_smul]
  have hh := smul_le_smul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : 0 ≤ (2:ℝ))
  rw [← sum_add_distrib,← add_smul,smul_smul,show 2*(d+d)=4*d by ring] at hh
  apply le_trans _ hh
  rw [smul_sum]
  apply sum_le_sum
  intro i _
  rw [← smul_add,smul_comm (2:ℝ)]
  exact smul_le_smul_of_nonneg_left (sand_split (hu i) hz) (hw i)

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
  (π : ∀ p, Γ →+ F p) {T E S : Symbol Γ H}

def Thin (T : Symbol Γ H) (d : ℝ) : Prop :=
  ∀ ξ, (∑ v : SieveLabel F, (sieveW F v.1)^2 • (T (ξ+sieveLift F π v))^2) ≤
    d • (1 : Mat H)

variable [∀ p, Nontrivial (F p)]

theorem primary_thin (hB : 0 < sieveB F) (hd : 0 < d) (hE : ∀ ξ, UnitCap (E ξ))
    (h : ∀ ξ, smix F π (E^2) ξ ≤ S ξ) :
    Thin F π (primary univ (fun v => -sieveLift F π v) d E S) (sieveB F * (4*d)) := by
  let g := fun v => -sieveLift F π v
  let U := primary univ g d E S
  intro ξ
  have hh : smix F π (U^2) ξ ≤ S ξ := by
    apply le_trans _ (h ξ)
    exact smix_order F π (fun ψ => primary_le univ g d hE S ψ) ξ
  have hp : 0 ≤ S ξ :=
    (smix_pos F π (fun ψ => (hE ψ).sq_nn) ξ).trans (h ξ)
  have hm (i : SieveLabel F) : ‖screen d (S ξ) * U (ξ+sieveLift F π i)‖^2 ≤ d := by
    simpa only [g,add_neg_cancel_right,mask] using
      primary_mark g hd hE S (mem_univ i) (ξ+sieveLift F π i)
  simp only [smix,mix,Finset.sum_apply,Pi.smul_apply,shift,← real_smul_eq,Pi.pow_apply] at hh
  have he := mark_average (s:=univ) (U:=fun v => U (ξ+sieveLift F π v)) (amp_nn F)
    (sieve_amplitude_norm F hB) (fun _ => primary_cap univ g d hE S _) hd hp hh hm
  have he' := smul_le_smul_of_nonneg_left he hB.le
  rw [smul_sum,smul_smul] at he'
  simpa only [amp,sieve_amplitude_sq F hB,smul_smul,mul_div_cancel₀ _ hB.ne'] using he'

omit [Fintype P] in
theorem cap_one_line (p : P) (hd : 0 ≤ d) (ht : ∀ ψ, UnitCap (T ψ))
    (ξ : AddChar Γ ℂ) (hh : line F π p (T^2) ξ ≤ d • (1 : Mat H)) :
    (∑ χ : {v : AddChar (F p) ℂ // v ≠ 0}, (sieveW F p)^2 •
      (T (ξ + χ.val.compAddMonoidHom (π p)))^2) ≤
      (sieveW F p * (2*d)) • (1 : Mat H) := by
  let U := fun χ : AddChar (F p) ℂ => (T (ξ + χ.compAddMonoidHom (π p)))^2
  let Q := Fintype.card (F p)
  have h₁ : (∑ χ : {v : AddChar (F p) ℂ // v ≠ 0}, U χ.val) ≤
      (Q:ℝ) • (d • (1 : Mat H)) := by
    rw [← sum_subtype (p:=fun v : AddChar (F p) ℂ => v ≠ 0)
      (F:=inferInstance) (univ.erase 0) (by simp) U]
    apply (sum_le_sum_of_subset_of_nonneg (erase_subset 0 univ) (fun _ _ _ => (ht _).sq_nn)).trans
    rw [← Fintype.card_smul_expect, AddChar.card_eq,← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_le_smul_of_nonneg_left hh (by positivity)
  have h₂ : (sieveW F p)^2 * (Q:ℝ) ≤ 2*sieveW F p := by
    have hx : (2:ℝ) ≤ Q := by exact_mod_cast Fintype.one_lt_card (α:=F p)
    rw [mul_comm]
    calc
      _ ≤ (2*((Q:ℝ)-1))*(sieveW F p)^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 2*sieveW F p := by rw [mul_assoc,sieve_weight_id]
  rw [← smul_sum]
  apply (smul_le_smul_of_nonneg_left h₁ (sq_nonneg (sieveW F p))).trans
  rw [smul_smul,smul_smul,← mul_assoc,mul_comm (sieveW F p) 2]
  exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hd) zero_le_one

theorem thin_of_line (hd : 0 ≤ d) (ht : ∀ ψ, UnitCap (T ψ))
    (hh : ∀ p ξ, line F π p (T^2) ξ ≤ d • (1 : Mat H)) :
    Thin F π T (sieveB F * (2*d)) := by
  intro ξ
  rw [Fintype.sum_sigma]
  apply (sum_le_sum (fun p _ => cap_one_line F π p hd ht ξ (hh p ξ))).trans
  rw [← sum_smul,← sum_mul]; exact le_rfl

theorem secondary_thin {L : Finset ι} (g : ι → AddChar Γ ℂ)
    (C : Finset H) (b : ℝ) (hE : ∀ ψ, UnitCap (E ψ)) (hd : 0 ≤ d)
    (hh : ∀ p ξ, line F π p (E^2) ξ ≤ d • (1 : Mat H)) :
    Thin F π (secondary C L g b E S) (sieveB F * (2*d)) := by
  refine thin_of_line F π hd (secondary_cap C L g b hE S) ?_
  intro p ξ
  let Q := gate Γ C ξ
  have hQ : UnitCap Q := gate_cap C ξ
  apply le_trans _ ((sandwich_herm (hh p ξ) hQ.self).trans ?_)
  · rw [line,line,Pi.pow_def,Pi.pow_def,mul_expect,expect_mul]
    exact expect_le_expect fun i _ => secondary_le C L g b hE S _
  · rw [mul_smul_comm,mul_one,smul_mul_assoc,← pow_two]
    exact smul_le_smul_of_nonneg_left hQ.sq.le hd

end
end Qrt2.Small

end

section

/-!
Masks for a whole creation path and a full fibre. The labels of the
short shifts are those of Seven.Part004 (@zhengjieji, Apache-2.0).
-/

namespace Qrt2.Small
open Finset Seven
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ H P : Type*} [AddCommGroup Γ] [Fintype H] [DecidableEq H]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
  (π : ∀ p, Γ →+ F p) {d a : ℝ} {T : Symbol Γ H}

def ballLine (j : ℕ) (p : P) : Finset (AddChar Γ ℂ × AddChar (F p) ℂ) :=
  shiftBall F π j ×ˢ univ

def along (p : P) (v : AddChar Γ ℂ × AddChar (F p) ℂ) : AddChar Γ ℂ :=
  v.1 + v.2.compAddMonoidHom (π p)

def fibreSum (j : ℕ) (T : Symbol Γ H) (p : P) : Symbol Γ H :=
  spread (ballLine F π j p) (along F π p) T

def fibreMask (j : ℕ) (d : ℝ) (T : Symbol Γ H) (p : P) : Symbol Γ H :=
  mask d (fibreSum F π j T p)

theorem ballLine_size (j : ℕ) (p : P) :
    (ballLine F π j p).card ≤ (Fintype.card (SieveLabel F) + 1)^j * Fintype.card (F p) := by
  rw [ballLine,card_product,card_univ,AddChar.card_eq]
  exact Nat.mul_le_mul_right _ (shiftBall_size F π j)

theorem fibreSum_apply (j : ℕ) (p : P) (ξ : AddChar Γ ℂ) :
    fibreSum F π j T p ξ =
      ∑ δ ∈ shiftBall F π j, ∑ χ : AddChar (F p) ℂ,
        T (ξ + (δ + χ.compAddMonoidHom (π p))) ^ 2 := by
  rw [fibreSum,spread_apply,ballLine,sum_product]
  rfl

theorem fibreSum_fixed (j : ℕ) (T : Symbol Γ H) (p : P) (ξ : AddChar Γ ℂ)
    (v : AddChar (F p) ℂ) :
    fibreSum F π j T p (ξ + v.compAddMonoidHom (π p)) = fibreSum F π j T p ξ := by
  rw [fibreSum_apply,fibreSum_apply]
  apply sum_congr rfl
  intro δ _
  refine Fintype.sum_equiv (Equiv.addLeft v) _ _ ?_
  intro χ
  have he : (v+χ).compAddMonoidHom (π p) =
      v.compAddMonoidHom (π p) + χ.compAddMonoidHom (π p) := rfl
  rw [show Equiv.addLeft v χ = v+χ by rfl,he]
  congr 2
  abel

theorem fibreMask_fixed (j : ℕ) (d : ℝ) (T : Symbol Γ H) :
    Fock.Fixed F π (fibreMask F π j d T) := by
  intro p ξ v
  simp only [fibreMask,mask,fibreSum_fixed]

theorem fibreMask_cap (j : ℕ) (d : ℝ) (T : Symbol Γ H) (p : P) (ξ : AddChar Γ ℂ) :
    UnitCap (fibreMask F π j d T p ξ) := mask_cap _ _ _

theorem fibreMask_error (j : ℕ) (hd : 0 < d) (ht : ∀ ξ, UnitCap (T ξ)) (p : P)
    (ξ : AddChar Γ ℂ) {δ : AddChar Γ ℂ} (hδ : δ ∈ shiftBall F π j) :
    ‖(1 - fibreMask F π j d T p ξ)*T (ξ+δ)‖^2 ≤ d := by
  have hm : (δ,0) ∈ ballLine F π j p := mem_product.mpr ⟨hδ,mem_univ _⟩
  have he : along F π p (δ,0) = δ := by
    change δ + (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = δ
    rw [show (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = 0 by ext; rfl,add_zero]
  have hh := mask_error (along F π p) ht hd hm ξ
  rw [he] at hh
  exact hh

theorem fibreMask_rare [Fintype Γ] (j : ℕ) (hd : 0 < d) (ht : ∀ ξ, UnitCap (T ξ))
    (ha : 0 ≤ a) (hh : (𝔼 ξ, (T ξ)^2) ≤ a • (1 : Mat H)) (p : P) :
    ‖𝔼 ξ, fibreMask F π j d T p ξ ^ 4‖ ≤
      (2/d) * (((Fintype.card (SieveLabel F) : ℝ) + 1)^j * (Fintype.card (F p):ℝ) * a) := by
  apply (mask_rare (ballLine F π j p) (along F π p) ht hd hh ha).trans
  gcongr
  exact_mod_cast ballLine_size F π j p

end
end Qrt2.Small

end

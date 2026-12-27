import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

/- The CM form conventions and two Hecke arguments are adapted from
the Serre uniformity archive. The original notices are in Lattices. -/

section
/-!
Real classes of forms of discriminant -pq.  The only modular input is that the
label separates SL₂(ℤ)-orbits.  We keep the two elementary changes of variables
as hypotheses so the argument can be used directly with the CM form library.
-/

open UpperHalfPlane
open Matrix hiding J
open scoped MatrixGroups ComplexConjugate

noncomputable section
namespace HqqTwin.TwinReal

structure Model (n : ℕ) where
  j : ℍ → ℂ
  form : ℍ → ℤ → ℤ → ℤ → Prop
  point : ℤ → ℍ
  formPoint : ∀ {a c : ℤ}, 0 < a → 4*a*c = a^2 + n → form (point a) a a c
  orbit : ∀ {z w : ℍ}, j z = j w ↔ ∃ g : SL(2, ℤ), g • z = w
  pos : ∀ {z a b c}, form z a b c → 0 < a
  disc : ∀ {z a b c}, form z a b c → 4*a*c = b^2 + n
  root : ∀ {z a b c}, form z a b c →
    2 * (a : ℂ) * z + b = Complex.I * ↑(Real.sqrt n)
  shear : ∀ {z a b c}, form z a b c → ∀ k : ℤ,
    ∃ w : ℍ, form w a (b + 2*a*k) (a*k^2 + b*k + c) ∧ j z = j w
  swap : ∀ {z a b c}, form z a b c →
    ∃ w : ℍ, form w c (-b) a ∧ j z = j w

variable {n p q : ℕ} {z w : ℍ} {a b c : ℤ}

/-- Reflection in the imaginary axis induces an involution on orbit labels. -/
theorem reflect_eq (M : Model n) (e : M.j z = M.j w) :
    M.j (J • z) = M.j (J • w) := by
  obtain ⟨g, rfl⟩ := M.orbit.mp e
  let g' : SL(2, ℤ) := ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have hd := g.property
    rw [det_fin_two] at hd
    simpa [det_fin_two] using hd⟩
  refine M.orbit.mpr ⟨g', ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_J_smul z, coe_J_smul, coe_specialLinearGroup_apply]
  simp [g', div_eq_mul_inv]
  ring

def Fixed (M : Model n) (z : ℍ) : Prop := M.j z = M.j (J • z)

theorem fixed_iff (M : Model n) (e : M.j z = M.j w) : Fixed M z ↔ Fixed M w := by
  unfold Fixed
  rw [e, reflect_eq M e]

/-- Reduce the middle coefficient first, then recurse only if swapping
strictly decreases the leading coefficient. -/
theorem reduce (M : Model n) (hf : M.form z a b c) :
    ∃ (u : ℍ) (A B C : ℤ), M.form u A B C ∧ M.j z = M.j u ∧ -A < B ∧ B ≤ A ∧ A ≤ C := by
  generalize e : a.toNat = i
  induction i using Nat.strong_induction_on generalizing z a b c with
  | ind i ih =>
    have ha := M.pos hf
    let k := (a - b) / (2*a)
    let r := b + 2*a*k
    let t := a*k^2 + b*k + c
    obtain ⟨u, hu, eu⟩ := M.shear hf k
    change M.form u a r t at hu
    by_cases ht : a ≤ t
    · refine ⟨u,a,r,t,hu,eu,?_⟩
      have hrem := Int.emod_add_mul_ediv (a-b) (2*a)
      have h₁ := Int.emod_nonneg (a-b) (show 2*a ≠ 0 by omega)
      have h₂ := Int.emod_lt_of_pos (a-b) (by omega : 0 < 2*a)
      unfold r k
      omega
    obtain ⟨v, hv, ev⟩ := M.swap hu
    obtain ⟨w,A,B,C,hw,ew,bounds⟩ := ih t.toNat (by omega) hv rfl
    exact ⟨w,A,B,C,hw,eu.trans (ev.trans ew),bounds⟩

private theorem real_part (M : Model n) (hf : M.form z a b c) :
    2 * (a : ℝ) * z.re + b = 0 := by
  simpa using congrArg Complex.re (M.root hf)

private theorem interior (M : Model n) (hf : M.form z a b c)
    (hl : -a < b) (hr : b < a) (hc : a < c) : z ∈ ModularGroup.fdo := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast M.pos hf
  have hx := real_part M hf
  constructor
  · have hy : 2 * (a : ℝ) * z.im = Real.sqrt n := by
      simpa using congrArg Complex.im (M.root hf)
    have h₁ := congrArg (fun x : ℝ => x^2) (eq_neg_of_add_eq_zero_left hx)
    have h₂ := (congrArg (fun x : ℝ => x^2) hy).trans (Real.sq_sqrt (by positivity))
    have hd : 4 * (a : ℝ) * c = (b : ℝ)^2 + n := by exact_mod_cast M.disc hf
    have hnorm : (a : ℝ) * Complex.normSq (z : ℂ) = c := by
      rw [Complex.normSq_apply, coe_re, coe_im]
      apply mul_left_cancel₀ (show 4 * (a : ℝ) ≠ 0 by positivity)
      linear_combination h₁ + h₂ - hd
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [mul_one, hnorm]
    exact_mod_cast hc
  · have hl' : -(a : ℝ) < b := by exact_mod_cast hl
    have hr' : (b : ℝ) < a := by exact_mod_cast hr
    rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_right₀ ha).mp <;> linarith

private theorem boundary (M : Model n) (hn : n % 2 = 1) (hf : M.form z a b c)
    (hz : Fixed M z) (hl : -a < b) (hr : b ≤ a) (hc : a ≤ c) :
    b = a ∨ a = c := by
  by_contra! h
  have hi := interior M hf hl (lt_of_le_of_ne hr h.1) (lt_of_le_of_ne hc h.2)
  unfold Fixed at hz
  obtain ⟨g, hg⟩ := M.orbit.mp hz
  have hi' : g • z ∈ ModularGroup.fdo := by
    rw [hg]
    change 1 < Complex.normSq ((J • z : ℍ) : ℂ) ∧ |(J • z : ℍ).re| < (1 : ℝ) / 2
    rw [← coe_re, coe_J_smul, Complex.normSq_neg, Complex.normSq_conj,
      Complex.neg_re, Complex.conj_re, abs_neg, coe_re]
    exact hi
  have eq := (ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo hi hi').trans hg
  have er := congrArg (fun u : ℍ => (u : ℂ).re) eq
  simp only [coe_J_smul, Complex.neg_re, Complex.conj_re, coe_re] at er
  have hb := real_part M hf
  rw [show z.re = 0 by linarith, mul_zero, zero_add] at hb
  have hb' : b = 0 := by exact_mod_cast hb
  have hd := M.disc hf
  rw [hb', zero_pow (by decide : 2 ≠ 0), zero_add, mul_assoc] at hd
  omega

/-- On the circular boundary the substitution z ↦ -1/(z+1) gives
a form with its first two coefficients equal. -/
theorem diagonalize (M : Model n) (hn : n % 2 = 1) (hf : M.form z a b c)
    (hz : Fixed M z) : ∃ (u : ℍ) (k t : ℤ), M.form u k k t ∧ M.j z = M.j u := by
  obtain ⟨u,A,B,C,hu,eu,hl,hr,hc⟩ := reduce M hf
  rcases boundary M hn hu ((fixed_iff M eu).mp hz) hl hr hc with h | h
  · subst B
    exact ⟨u,A,C,hu,eu⟩
  · subst C
    obtain ⟨v,hv,ev⟩ := M.shear hu (-1)
    obtain ⟨w,hw,ew⟩ := M.swap hv
    rw [show A * (-1)^2 + B * (-1) + A = 2*A-B by ring,
      show -(B + 2*A*(-1)) = 2*A-B by ring] at hw
    exact ⟨w,2*A-B,A,hw,eu.trans (ev.trans ew)⟩

/-- The root for which the first two coefficients both equal k. -/
def Center (n k : ℕ) (z : ℍ) : Prop :=
  (k : ℂ) * (2 * (z : ℂ) + 1) = Complex.I * ↑(Real.sqrt n)

private theorem center_unique {k : ℕ} (hk : 0 < k)
    (hz : Center n k z) (hw : Center n k w) : z = w := by
  apply UpperHalfPlane.ext
  apply mul_left_cancel₀ (show 2 * (k : ℂ) ≠ 0 by simp [hk.ne'])
  unfold Center at hz hw
  linear_combination hz - hw

theorem center_fixed (M : Model n) {k : ℕ} (hk : 0 < k) (hz : Center n k z) :
    Fixed M z := by
  unfold Fixed
  refine M.orbit.mpr ⟨ModularGroup.T, ?_⟩
  apply UpperHalfPlane.ext
  rw [modular_T_smul, coe_vadd, coe_J_smul, Complex.ofReal_one]
  unfold Center at hz
  have hc := congrArg (starRingEnd ℂ) hz
  simp only [map_mul, map_add, map_ofNat, map_natCast, map_one, Complex.conj_I,
    Complex.conj_ofReal] at hc
  apply mul_left_cancel₀ (show 2 * (k : ℂ) ≠ 0 by simp [hk.ne'])
  linear_combination hz + hc

/-- The determinant-one matrix [-1,-1;2,1] exchanges the two complementary
divisors. In the coordinate 2z+1 it acts by negative inversion. -/
theorem complement (M : Model n) {k l : ℕ} (hn : 0 < n) (e : k*l = n)
    (hz : Center n k z) (hw : Center n l w) : M.j z = M.j w := by
  have hprod : (2 * (z : ℂ) + 1) * (2 * (w : ℂ) + 1) = -1 := by
    apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 by simp [hn.ne'])
    calc
      _ = ((k : ℂ) * (2 * (z : ℂ) + 1)) * ((l : ℂ) * (2 * (w : ℂ) + 1)) := by
        rw [← e, Nat.cast_mul]
        ring
      _ = (Complex.I * ↑(Real.sqrt n))^2 := by rw [hz, hw, sq]
      _ = (n : ℂ) * -1 := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        simp
  have hne : 2 * (z : ℂ) + 1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hprod
    norm_num at hprod
  let g : SL(2, ℤ) := ⟨!![-1,-1;2,1], by norm_num [det_fin_two]⟩
  refine M.orbit.mpr ⟨g, ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp [g]
  rw [div_eq_iff hne]
  linear_combination -hprod / 2

private theorem divisors (h : Pair p q) {k : ℕ} (hk : k ∣ p*q) :
    k = 1 ∨ k = q ∨ k = p ∨ k = p*q := by
  by_cases hp : p ∣ k
  · obtain ⟨t,rfl⟩ := hp
    have ht := (Nat.mul_dvd_mul_iff_left h.pp.pos).mp hk
    rcases (Nat.dvd_prime h.qp).mp ht with rfl | rfl
    · exact .inr (.inr (.inl (mul_one p)))
    · exact .inr (.inr (.inr rfl))
  · have hc := (h.pp.coprime_iff_not_dvd.mpr hp).symm
    exact ((Nat.dvd_prime h.qp).mp (hc.dvd_of_dvd_mul_left hk)).imp_right Or.inl

/-- Both indicated roots occur among forms of discriminant -pq. -/
theorem representatives (M : Model (p*q)) (h : Pair p q) :
    M.form (M.point 1) 1 1 ((1 + ↑(p*q)) / 4) ∧
    M.form (M.point q) q q (((p : ℤ) + q) / 4) := by
  have hp : p % 4 = 1 := by have := h.p8; omega
  have hq : q % 4 = 3 := by have := h.q8; omega
  have hn : (p*q) % 4 = 3 := by rw [Nat.mul_mod, hp, hq]
  constructor
  · refine M.formPoint (by decide) ?_
    rw [one_pow, mul_one]
    omega
  · refine M.formPoint (by exact_mod_cast h.qp.pos) ?_
    have he : 4 * (((p : ℤ) + q) / 4) = (p : ℤ) + q := by omega
    rw [Nat.cast_mul]
    linear_combination (q : ℤ) * he

private theorem center_of_form (M : Model n) {k : ℕ} (hu : M.form z k k c) :
    Center n k z := by
  have er := M.root hu
  rw [Int.cast_natCast] at er
  unfold Center
  linear_combination er

theorem classify (M : Model (p*q)) (h : Pair p q)
    (hf : M.form z a b c) (hw : (w : ℂ) = -star (z : ℂ)) :
    M.j z = M.j w ↔ M.j z = M.j (M.point 1) ∨ M.j z = M.j (M.point q) := by
  obtain ⟨h₁,hq⟩ := representatives M h
  have hx : Center (p*q) 1 (M.point 1) :=
    center_of_form M (k := 1) (c := (1 + ↑(p*q)) / 4) (by simpa using h₁)
  have hy := center_of_form M (k := q) hq
  have ew : w = J • z := by
    apply UpperHalfPlane.ext
    rw [coe_J_smul]
    exact hw
  rw [ew]
  change Fixed M z ↔ _
  constructor
  · intro hz
    have hodd : (p*q) % 2 = 1 := by
      rw [Nat.mul_mod, show p % 2 = 1 by have := h.p8; omega,
        show q % 2 = 1 by have := h.q8; omega]
    obtain ⟨u,k,t,hu,eu⟩ := diagonalize M hodd hf hz
    have hk := M.pos hu
    lift k to ℕ using hk.le
    have hd : (k : ℤ) ∣ ↑(p*q) := by
      refine ⟨4*t-k, ?_⟩
      linear_combination -(M.disc hu)
    have hku := center_of_form M (k := k) hu
    have hn := Nat.mul_pos h.pp.pos h.qp.pos
    rw [eu]
    rcases divisors h (show k ∣ p*q by exact_mod_cast hd) with e | e | e | e <;> subst k
    · exact Or.inl (congrArg M.j (center_unique Nat.one_pos hku hx))
    · exact Or.inr (congrArg M.j (center_unique h.qp.pos hku hy))
    · exact Or.inr (complement M hn rfl hku hy)
    · exact Or.inl (complement M hn (mul_one _) hku hx)
  · rintro (e | e)
    · exact (fixed_iff M e).mpr (center_fixed M Nat.one_pos hx)
    · exact (fixed_iff M e).mpr (center_fixed M h.qp.pos hy)

end HqqTwin.TwinReal
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
The quadratic form conventions and point construction follow
Conjectures.PaperProblems.SerreTorsionUniform.CMQuadratic and CMOrbit.
Original notice:
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.

Changes: parameterize by an arbitrary orbit label, implement the two
substitutions using the Mathlib generators, and use TwinReal.reduce to
bound the set of labels.
-/

open UpperHalfPlane
open scoped MatrixGroups

noncomputable section
namespace HqqTwin.TwinReal

def Form (d : ℕ) (z : ℍ) (a b c : ℤ) : Prop :=
  0 < a ∧ 4*a*c = b^2 + (d : ℤ) ∧
  2 * (a : ℂ) * z + b = Complex.I * ↑(Real.sqrt d)

def point (d : ℕ) (a : ℤ) : ℍ :=
  UpperHalfPlane.ofComplex ((Complex.I * ↑(Real.sqrt d) - a) / (2 * (a : ℂ)))

def Orbits (j : ℍ → ℂ) : Prop :=
  ∀ {z w : ℍ}, j z = j w ↔ ∃ g : SL(2, ℤ), g • z = w

variable {j : ℍ → ℂ} {d : ℕ} {z : ℍ} {a b c : ℤ}

private theorem form_point (hd : 0 < d) (ha : 0 < a) (he : 4*a*c = a^2 + (d : ℤ)) :
    Form d (point d a) a a c := by
  refine ⟨ha, he, ?_⟩
  have him : 0 < ((Complex.I * ↑(Real.sqrt d) - a) / (2 * (a : ℂ))).im := by
    simp [Complex.div_im]
    positivity
  have hn : 2 * (a : ℂ) ≠ 0 := by simp [ha.ne']
  rw [point, ofComplex_apply_of_im_pos him, mul_div_cancel₀ _ hn, sub_add_cancel]

private theorem translated (hf : Form d z a b c) (k : ℤ) :
    Form d (ModularGroup.T ^ (-k) • z) a (b + 2*a*k) (a*k^2 + b*k + c) := by
  obtain ⟨ha, he, hr⟩ := hf
  refine ⟨ha, ?_, ?_⟩
  · linear_combination he
  · rw [ModularGroup.coe_T_zpow_smul_eq]
    push_cast
    linear_combination hr

/-- Multiplying the root identity by the conjugate factor eliminates the
square root and gives the root identity after inversion. -/
private theorem inverted (hd : 0 < d) (hf : Form d z a b c) :
    Form d (ModularGroup.S • z) c (-b) a := by
  obtain ⟨ha, he, hr⟩ := hf
  have hc : 0 < c := by
    have hpos : 0 < 4*a*c := by rw [he]; positivity
    exact pos_of_mul_pos_right hpos (by positivity)
  refine ⟨hc, ?_, ?_⟩
  · linear_combination he
  have he' : 4 * (a : ℂ) * c = (b : ℂ)^2 + d := by exact_mod_cast he
  have hs : (Complex.I * ↑(Real.sqrt d))^2 = -(d : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  have hmul : (Complex.I * ↑(Real.sqrt d) + b) * (z : ℂ) = -2 * c := by
    apply mul_left_cancel₀ (show 2 * (a : ℂ) ≠ 0 by simp [ha.ne'])
    linear_combination (Complex.I * ↑(Real.sqrt d) + (b : ℂ)) * hr + he' + hs
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) * z = -1 := by
    rw [modular_S_smul, coe_mk, inv_neg, neg_mul, inv_mul_cancel₀ z.ne_zero]
  rw [Int.cast_neg]
  apply mul_right_cancel₀ z.ne_zero
  linear_combination 2 * (c : ℂ) * hS - hmul

def make (hd : 0 < d) (ho : Orbits j) : Model d where
  j := j
  form := Form d
  point := point d
  formPoint := fun {_a _c} ha he => form_point hd ha he
  orbit := ho
  pos := fun {_z _a _b _c} hf => hf.1
  disc := fun {_z _a _b _c} hf => hf.2.1
  root := fun {_z _a _b _c} hf => hf.2.2
  shear := by
    intro u A B C hu k
    unfold Orbits at ho
    exact ⟨_, translated hu k, ho.mpr ⟨ModularGroup.T ^ (-k), rfl⟩⟩
  swap := by
    intro u A B C hu
    unfold Orbits at ho
    exact ⟨_, inverted hd hu, ho.mpr ⟨ModularGroup.S, rfl⟩⟩

/-- Every reduced form satisfies 3a² ≤ d, since |b| ≤ a ≤ c. -/
private theorem leading_bound (hf : Form d z a b c) (hl : -a < b) (hr : b ≤ a)
    (hc : a ≤ c) : a ≤ (d : ℤ) := by
  have ha := hf.1
  have hsq : 3*a^2 ≤ (d : ℤ) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ a+b by omega)
    have h₂ := mul_nonneg ha.le (sub_nonneg.mpr hc)
    linear_combination h₁ + 4 * h₂ + hf.2.1
  nlinarith [show 1 ≤ a by omega]

theorem finite (hd : 0 < d) (ho : Orbits j) :
    {x : ℂ | ∃ z a b c, Form d z a b c ∧ j z = x}.Finite := by
  let label (v : ℤ × ℤ) :=
    j (ofComplex ((Complex.I * ↑(Real.sqrt d) - v.2) / (2 * (v.1 : ℂ))))
  have hs := Set.finite_Icc ((1, -(d : ℤ)) : ℤ × ℤ) ((d : ℤ), (d : ℤ))
  apply (hs.image label).subset
  rintro _ ⟨z, a, b, c, hf, rfl⟩
  obtain ⟨u, A, B, C, hu, ej, hl, hr, hc⟩ := reduce (make hd ho) hf
  change Form d u A B C at hu
  change j z = j u at ej
  have ha := hu.1
  have hA := leading_bound hu hl hr hc
  refine ⟨(A,B), ?_, ?_⟩
  · change (1 ≤ A ∧ -(d : ℤ) ≤ B) ∧ (A ≤ (d : ℤ) ∧ B ≤ (d : ℤ))
    omega
  · have eq : (Complex.I * ↑(Real.sqrt d) - B) / (2 * (A : ℂ)) = (u : ℂ) := by
      rw [div_eq_iff (show 2 * (A : ℂ) ≠ 0 by simp [ha.ne'])]
      linear_combination -hu.2.2
    dsimp only [label]
    rw [eq, ofComplex_apply, ej]

end HqqTwin.TwinReal
end
end

section
open UpperHalfPlane

namespace HqqTwin

private theorem unequal_square_factors {p q m A K : ℕ} (h : Pair p q)
    (hm : 0 < m) (hlt : m < p) (ha : 0 < A) :
    p*q*K^2 ≠ m*A^2 := by
  intro he
  have hpos : 0 < p*q*K^2 := he.symm ▸ (mul_pos hm (pow_pos ha 2))
  have hk : K^2 ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hpq : ¬ p ∣ q := by
    intro hd
    have heq := (Nat.dvd_prime h.qp).mp hd
    have hp := h.lp
    have hp8 := h.p8
    have hq8 := h.q8
    omega
  have hv := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul (Nat.mul_pos h.pp.pos h.qp.pos).ne' hk,
    Nat.factorization_mul h.pp.ne_zero h.qp.ne_zero,
    Nat.factorization_mul hm.ne' (pow_ne_zero 2 ha.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h.pp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hpq, Nat.factorization_eq_zero_of_lt hlt] at hv
  omega

/-- Neither exceptional elliptic point can be an integral linear combination of z and 1. -/
theorem denom_exclude {p q : ℕ} (h : Pair p q) {z : ℍ} {a b : ℤ}
    (ha : 0 < a) (hr : 2 * (a : ℂ) * z + b = Complex.I * ↑(Real.sqrt (p*q : ℕ)))
    (k l : ℤ) :
    (k : ℂ)*z + l ≠ Complex.I ∧ (k : ℂ)*z + l ≠ (UpperHalfPlane.ρ : ℂ) := by
  have hi : 2 * (a : ℝ) * z.im = Real.sqrt (p*q : ℕ) := by
    simpa using congrArg Complex.im hr
  have avoid (u : ℂ) (m : ℕ) (hm : 0 < m) (hlt : m < p)
      (hu : (2 * u.im)^2 = m) : (k : ℂ)*z + l ≠ u := by
    intro he
    have hk : (k : ℝ) * z.im = u.im := by simpa using congrArg Complex.im he
    have hs : (↑(p*q : ℕ) : ℝ) * (k : ℝ)^2 = (m : ℝ) * (a : ℝ)^2 := by
      calc
        _ = (Real.sqrt (p*q : ℕ))^2 * (k : ℝ)^2 := by rw [Real.sq_sqrt (by positivity)]
        _ = (2 * u.im)^2 * (a : ℝ)^2 := by rw [← hi, ← hk]; ring
        _ = _ := by rw [hu]
    have hz : (↑(p*q : ℕ) : ℤ) * k^2 = (m : ℤ) * a^2 := by exact_mod_cast hs
    have hn := congrArg Int.natAbs hz
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn
    exact unequal_square_factors h hm hlt (show 0 < a.natAbs by omega) hn
  have hp := h.lp
  constructor
  · exact avoid Complex.I 4 (by decide) (by omega) (by norm_num)
  · refine avoid (UpperHalfPlane.ρ : ℂ) 3 (by decide) (by omega) ?_
    change (2 * (Real.sqrt 3 / 2))^2 = (↑(3 : ℕ) : ℝ)
    rw [show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]
    norm_num

end HqqTwin
end

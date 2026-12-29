import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Height

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from nero-oss, sub_2851c817f28b1d2167001ed8166a90f7.
-- Rebased the imports to incorporate the family in the quantitative result.

/- Adapted from the proof by kent234535, Left to Solve PR 396532.
   https://github.com/lefttosolve2/open-math-agents/pull/396532
   Revision eb8d500bdd6cbdc9129d2c4b7875a22bc0e632b9.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Model declarations from google-deepmind/formal-conjectures,
   Copyright 2025 The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE in the repository root.
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for Goldbach by nero-oss: split modules, isolate the model,
   retain the integral scaling witness and use the frozen pair statement. -/

open scoped nonZeroDivisors NumberField
open EllipticCurveRank WeierstrassCurve Polynomial
namespace Family22


/- Section 4: Explicit mod-p 2-descent homomorphisms via O_K -> ZMod p -/

section ModPDescent

variable (E : RatEllipticCurve) [hirr : Fact (Irreducible (cubicRat E.A E.B))]

def discInt (E : RatEllipticCurve) : ℤ :=
  -(4 * E.A ^ 3 + 27 * E.B ^ 2)

lemma pbK_repr_of_coords (c₀ c₁ c₂ : ℚ) :
    let z : KField E := (c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2
    (pbK E).basis.repr z ⟨0, by rw [pbK_dim]; omega⟩ = c₀ ∧
    (pbK E).basis.repr z ⟨1, by rw [pbK_dim]; omega⟩ = c₁ ∧
    (pbK E).basis.repr z ⟨2, by rw [pbK_dim]; omega⟩ = c₂ := by
  intro z
  have hdim : (pbK E).dim = 3 := pbK_dim E
  let b := (pbK E).basis
  let c := b.repr z
  have hsum := b.sum_repr z
  have h3 : (∑ i : Fin (pbK E).dim, c i • b i) =
      c ⟨0, by omega⟩ • b ⟨0, by omega⟩ +
      c ⟨1, by omega⟩ • b ⟨1, by omega⟩ +
      c ⟨2, by omega⟩ • b ⟨2, by omega⟩ := by
    have heq : (Finset.univ : Finset (Fin (pbK E).dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
        true_iff]
      omega
    rw [heq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp
    · simp
  rw [h3] at hsum
  simp only [b, PowerBasis.coe_basis, pbK_gen, pow_zero, pow_one, Algebra.smul_def,
    eq_ratCast, mul_one] at hsum
  exact KField_basis_inj E hsum

lemma trace_KField_eq (c₀ c₁ c₂ : ℚ) :
    Algebra.trace ℚ (KField E)
      ((c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2) =
      3 * c₀ - 2 * (E.A : ℚ) * c₂ := by
  set z : KField E := (c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2
  have hdim : (pbK E).dim = 3 := pbK_dim E
  rw [Algebra.trace_eq_matrix_trace (pbK E).basis, Matrix.trace]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have heq : (Finset.univ : Finset (Fin (pbK E).dim)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
    omega
  rw [heq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have hth := theta_cube E
    rw [Rat.cast_intCast, Rat.cast_intCast] at hth
    have h0 : z * (pbK E).basis ⟨0, by omega⟩ =
        (c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2 := by
      simp only [PowerBasis.coe_basis, pbK_gen, pow_zero, mul_one, z]
    have h1 : z * (pbK E).basis ⟨1, by omega⟩ =
        ((-(E.B : ℚ) * c₂ : ℚ) : KField E) + ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E +
          (c₁ : KField E) * theta E ^ 2 := by
      simp only [PowerBasis.coe_basis, pbK_gen, pow_one, z]
      push_cast
      linear_combination (c₂ : KField E) * hth
    have h2 : z * (pbK E).basis ⟨2, by omega⟩ =
        ((-(E.B : ℚ) * c₁ : ℚ) : KField E) +
          ((-(E.A : ℚ) * c₁ - (E.B : ℚ) * c₂ : ℚ) : KField E) * theta E +
          ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E ^ 2 := by
      simp only [PowerBasis.coe_basis, pbK_gen, z]
      push_cast
      linear_combination ((c₁ : KField E) + (c₂ : KField E) * theta E) * hth
    have hr0 := (pbK_repr_of_coords E c₀ c₁ c₂).1
    have hr1 := (pbK_repr_of_coords E (-(E.B : ℚ) * c₂) (c₀ - (E.A : ℚ) * c₂) c₁).2.1
    have hr2 := (pbK_repr_of_coords E (-(E.B : ℚ) * c₁) (-(E.A : ℚ) * c₁ - (E.B : ℚ) * c₂)
      (c₀ - (E.A : ℚ) * c₂)).2.2
    rw [h0, h1, h2, hr0, hr1, hr2]
    ring
  · simp
  · simp

noncomputable def intT0 (α : 𝓞 (KField E)) : ℤ :=
  Algebra.trace ℤ (𝓞 (KField E)) α

noncomputable def intT1 (α : 𝓞 (KField E)) : ℤ :=
  Algebra.trace ℤ (𝓞 (KField E)) (α * thetaInt E)

noncomputable def intT2 (α : 𝓞 (KField E)) : ℤ :=
  Algebra.trace ℤ (𝓞 (KField E)) (α * thetaInt E ^ 2)

noncomputable def coordN0 (α : 𝓞 (KField E)) : ℤ :=
  -(4 * E.A ^ 3 + 9 * E.B ^ 2) * intT0 E α + 6 * E.A * E.B * intT1 E α -
    4 * E.A ^ 2 * intT2 E α

noncomputable def coordN1 (α : 𝓞 (KField E)) : ℤ :=
  6 * E.A * E.B * intT0 E α + 2 * E.A ^ 2 * intT1 E α + 9 * E.B * intT2 E α

noncomputable def coordN2 (α : 𝓞 (KField E)) : ℤ :=
  -4 * E.A ^ 2 * intT0 E α + 9 * E.B * intT1 E α - 6 * E.A * intT2 E α

lemma disc_mul_eq_coords (α : 𝓞 (KField E)) :
    ((discInt E : ℤ) : KField E) * (α : KField E) =
      (coordN0 E α : KField E) + (coordN1 E α : KField E) * theta E +
        (coordN2 E α : KField E) * theta E ^ 2 := by
  obtain ⟨c₀, c₁, c₂, hα⟩ := KField_basis_repr E (α : KField E)
  have hth := theta_cube E
  rw [Rat.cast_intCast, Rat.cast_intCast] at hth
  have ht0 : (intT0 E α : ℚ) = 3 * c₀ - 2 * (E.A : ℚ) * c₂ := by
    rw [intT0, Algebra.coe_trace_int, hα, trace_KField_eq]
  have ht1 : (intT1 E α : ℚ) = -2 * (E.A : ℚ) * c₁ - 3 * (E.B : ℚ) * c₂ := by
    have hmul : ((α * thetaInt E : 𝓞 (KField E)) : KField E) =
        ((-(E.B : ℚ) * c₂ : ℚ) : KField E) + ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E +
          (c₁ : KField E) * theta E ^ 2 := by
      change algebraMap (𝓞 (KField E)) (KField E) (α * thetaInt E) = _
      rw [map_mul]
      change (α : KField E) * theta E = _
      rw [hα]
      push_cast
      linear_combination (c₂ : KField E) * hth
    rw [intT1, Algebra.coe_trace_int, hmul, trace_KField_eq]
    ring
  have ht2 : (intT2 E α : ℚ) = -2 * (E.A : ℚ) * c₀ - 3 * (E.B : ℚ) * c₁ +
      2 * (E.A : ℚ) ^ 2 * c₂ := by
    have hmul : ((α * thetaInt E ^ 2 : 𝓞 (KField E)) : KField E) =
        ((-(E.B : ℚ) * c₁ : ℚ) : KField E) +
          ((-(E.A : ℚ) * c₁ - (E.B : ℚ) * c₂ : ℚ) : KField E) * theta E +
          ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E ^ 2 := by
      change algebraMap (𝓞 (KField E)) (KField E) (α * thetaInt E ^ 2) = _
      rw [map_mul, map_pow]
      change (α : KField E) * theta E ^ 2 = _
      rw [hα]
      push_cast
      linear_combination ((c₁ : KField E) + (c₂ : KField E) * theta E) * hth
    rw [intT2, Algebra.coe_trace_int, hmul, trace_KField_eq]
    ring
  have hq0 : (coordN0 E α : ℚ) = (discInt E : ℚ) * c₀ := by
    simp only [coordN0, discInt]; push_cast; rw [ht0, ht1, ht2]; ring
  have hq1 : (coordN1 E α : ℚ) = (discInt E : ℚ) * c₁ := by
    simp only [coordN1, discInt]; push_cast; rw [ht0, ht1, ht2]; ring
  have hq2 : (coordN2 E α : ℚ) = (discInt E : ℚ) * c₂ := by
    simp only [coordN2, discInt]; push_cast; rw [ht0, ht1, ht2]; ring
  have hK0 : (coordN0 E α : KField E) = ((discInt E : ℤ) : KField E) * (c₀ : KField E) := by
    exact_mod_cast hq0
  have hK1 : (coordN1 E α : KField E) = ((discInt E : ℤ) : KField E) * (c₁ : KField E) := by
    exact_mod_cast hq1
  have hK2 : (coordN2 E α : KField E) = ((discInt E : ℤ) : KField E) * (c₂ : KField E) := by
    exact_mod_cast hq2
  rw [hK0, hK1, hK2, hα]
  ring

lemma coordN_add (α β : 𝓞 (KField E)) :
    coordN0 E (α + β) = coordN0 E α + coordN0 E β ∧
    coordN1 E (α + β) = coordN1 E α + coordN1 E β ∧
    coordN2 E (α + β) = coordN2 E α + coordN2 E β := by
  have h0 : intT0 E (α + β) = intT0 E α + intT0 E β := map_add _ _ _
  have h1 : intT1 E (α + β) = intT1 E α + intT1 E β := by
    simp only [intT1, add_mul, map_add]
  have h2 : intT2 E (α + β) = intT2 E α + intT2 E β := by
    simp only [intT2, add_mul, map_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [coordN0, h0, h1, h2]; ring
  · simp only [coordN1, h0, h1, h2]; ring
  · simp only [coordN2, h0, h1, h2]; ring

/-- Explicit ring homomorphism `O_K ->+* ZMod p` sending `theta` to a root `r` of `X^3 + A X + B`
mod `p`, when `p` does not divide `-(4 A^3 + 27 B^2)`. -/
noncomputable def evMod {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    𝓞 (KField E) →+* ZMod p where
  toFun α :=
    (discInt E : ZMod p)⁻¹ *
      ((coordN0 E α : ZMod p) + (coordN1 E α : ZMod p) * r + (coordN2 E α : ZMod p) * r ^ 2)
  map_one' := by
    have h1 := disc_mul_eq_coords E 1
    have hone : ((1 : 𝓞 (KField E)) : KField E) = 1 :=
      map_one (algebraMap (𝓞 (KField E)) (KField E))
    rw [hone, mul_one] at h1
    have hlin : ((discInt E : ℚ) : KField E) + ((0 : ℚ) : KField E) * theta E +
        ((0 : ℚ) : KField E) * theta E ^ 2 =
        ((coordN0 E 1 : ℚ) : KField E) + ((coordN1 E 1 : ℚ) : KField E) * theta E +
          ((coordN2 E 1 : ℚ) : KField E) * theta E ^ 2 := by
      push_cast
      linear_combination h1
    obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hlin
    have h0z : coordN0 E 1 = discInt E := by exact_mod_cast hc0.symm
    have h1z : coordN1 E 1 = 0 := by exact_mod_cast hc1.symm
    have h2z : coordN2 E 1 = 0 := by exact_mod_cast hc2.symm
    rw [h0z, h1z, h2z]
    simp only [Int.cast_zero, zero_mul, add_zero, inv_mul_cancel₀ hD]
  map_mul' α β := by
    let a0 := coordN0 E α; let a1 := coordN1 E α; let a2 := coordN2 E α
    let b0 := coordN0 E β; let b1 := coordN1 E β; let b2 := coordN2 E β
    let q0 : ℤ := a0 * b0 - E.B * (a1 * b2 + a2 * b1)
    let q1 : ℤ := a0 * b1 + a1 * b0 - E.A * (a1 * b2 + a2 * b1) - E.B * (a2 * b2)
    let q2 : ℤ := a0 * b2 + a1 * b1 + a2 * b0 - E.A * (a2 * b2)
    have hα := disc_mul_eq_coords E α
    have hβ := disc_mul_eq_coords E β
    have hαβ := disc_mul_eq_coords E (α * β)
    have hth := theta_cube E
    rw [Rat.cast_intCast, Rat.cast_intCast] at hth
    have hprod_K : (q0 : KField E) + (q1 : KField E) * theta E + (q2 : KField E) * theta E ^ 2 =
        ((discInt E * coordN0 E (α * β) : ℤ) : KField E) +
          ((discInt E * coordN1 E (α * β) : ℤ) : KField E) * theta E +
          ((discInt E * coordN2 E (α * β) : ℤ) : KField E) * theta E ^ 2 := by
      have hmul_ab : ((α * β : 𝓞 (KField E)) : KField E) = (α : KField E) * (β : KField E) := by
        change algebraMap (𝓞 (KField E)) (KField E) (α * β) = _
        rw [map_mul]
      rw [hmul_ab] at hαβ
      simp only [q0, q1, q2]
      push_cast
      linear_combination -((a1 : KField E) * (b2 : KField E) + (a2 : KField E) * (b1 : KField E) +
          (a2 : KField E) * (b2 : KField E) * theta E) * hth -
        ((a0 : KField E) + (a1 : KField E) * theta E + (a2 : KField E) * theta E ^ 2) * hβ -
        ((discInt E : KField E) * (β : KField E)) * hα +
        (discInt E : KField E) * hαβ
    have hlin : ((q0 : ℚ) : KField E) + ((q1 : ℚ) : KField E) * theta E +
        ((q2 : ℚ) : KField E) * theta E ^ 2 =
        (((discInt E * coordN0 E (α * β) : ℤ) : ℚ) : KField E) +
          (((discInt E * coordN1 E (α * β) : ℤ) : ℚ) : KField E) * theta E +
          (((discInt E * coordN2 E (α * β) : ℤ) : ℚ) : KField E) * theta E ^ 2 := by
      simpa only [Rat.cast_intCast] using hprod_K
    obtain ⟨hq0, hq1, hq2⟩ := KField_basis_inj E hlin
    have hq0z : q0 = discInt E * coordN0 E (α * β) := by exact_mod_cast hq0
    have hq1z : q1 = discInt E * coordN1 E (α * β) := by exact_mod_cast hq1
    have hq2z : q2 = discInt E * coordN2 E (α * β) := by exact_mod_cast hq2
    have hmod_poly : ((a0 : ZMod p) + (a1 : ZMod p) * r + (a2 : ZMod p) * r ^ 2) *
        ((b0 : ZMod p) + (b1 : ZMod p) * r + (b2 : ZMod p) * r ^ 2) =
        (q0 : ZMod p) + (q1 : ZMod p) * r + (q2 : ZMod p) * r ^ 2 := by
      simp only [q0, q1, q2]
      push_cast
      linear_combination ((a1 : ZMod p) * (b2 : ZMod p) + (a2 : ZMod p) * (b1 : ZMod p) +
          (a2 : ZMod p) * (b2 : ZMod p) * r) * hr
    have hq_mod : (q0 : ZMod p) + (q1 : ZMod p) * r + (q2 : ZMod p) * r ^ 2 =
        (discInt E : ZMod p) *
          ((coordN0 E (α * β) : ZMod p) + (coordN1 E (α * β) : ZMod p) * r +
            (coordN2 E (α * β) : ZMod p) * r ^ 2) := by
      rw [hq0z, hq1z, hq2z]
      push_cast
      ring
    have hmul_mod : ((a0 : ZMod p) + (a1 : ZMod p) * r + (a2 : ZMod p) * r ^ 2) *
        ((b0 : ZMod p) + (b1 : ZMod p) * r + (b2 : ZMod p) * r ^ 2) =
        (discInt E : ZMod p) *
          ((coordN0 E (α * β) : ZMod p) + (coordN1 E (α * β) : ZMod p) * r +
            (coordN2 E (α * β) : ZMod p) * r ^ 2) :=
      hmod_poly.trans hq_mod
    change (discInt E : ZMod p)⁻¹ *
        ((coordN0 E (α * β) : ZMod p) + (coordN1 E (α * β) : ZMod p) * r +
          (coordN2 E (α * β) : ZMod p) * r ^ 2) =
      ((discInt E : ZMod p)⁻¹ *
        ((a0 : ZMod p) + (a1 : ZMod p) * r + (a2 : ZMod p) * r ^ 2)) *
      ((discInt E : ZMod p)⁻¹ *
        ((b0 : ZMod p) + (b1 : ZMod p) * r + (b2 : ZMod p) * r ^ 2))
    rw [mul_mul_mul_comm, hmul_mod]
    field_simp [hD]
  map_zero' := by
    have h0 := disc_mul_eq_coords E 0
    have hzero : ((0 : 𝓞 (KField E)) : KField E) = 0 :=
      map_zero (algebraMap (𝓞 (KField E)) (KField E))
    rw [hzero, mul_zero] at h0
    have hlin : ((0 : ℚ) : KField E) + ((0 : ℚ) : KField E) * theta E +
        ((0 : ℚ) : KField E) * theta E ^ 2 =
        ((coordN0 E 0 : ℚ) : KField E) + ((coordN1 E 0 : ℚ) : KField E) * theta E +
          ((coordN2 E 0 : ℚ) : KField E) * theta E ^ 2 := by
      push_cast
      linear_combination h0
    obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hlin
    have h0z : coordN0 E 0 = 0 := by exact_mod_cast hc0.symm
    have h1z : coordN1 E 0 = 0 := by exact_mod_cast hc1.symm
    have h2z : coordN2 E 0 = 0 := by exact_mod_cast hc2.symm
    rw [h0z, h1z, h2z]
    simp
  map_add' α β := by
    obtain ⟨h0, h1, h2⟩ := coordN_add E α β
    rw [h0, h1, h2]
    push_cast
    ring

lemma evMod_thetaInt {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    evMod E r hr hD (thetaInt E) = r := by
  have h1 := disc_mul_eq_coords E (thetaInt E)
  have hlin : ((0 : ℚ) : KField E) + ((discInt E : ℚ) : KField E) * theta E +
      ((0 : ℚ) : KField E) * theta E ^ 2 =
      ((coordN0 E (thetaInt E) : ℚ) : KField E) +
        ((coordN1 E (thetaInt E) : ℚ) : KField E) * theta E +
        ((coordN2 E (thetaInt E) : ℚ) : KField E) * theta E ^ 2 := by
    push_cast
    simpa only [thetaInt_coe, zero_add, zero_mul, add_zero] using h1
  obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hlin
  have h0z : coordN0 E (thetaInt E) = 0 := by exact_mod_cast hc0.symm
  have h1z : coordN1 E (thetaInt E) = discInt E := by exact_mod_cast hc1.symm
  have h2z : coordN2 E (thetaInt E) = 0 := by exact_mod_cast hc2.symm
  change (discInt E : ZMod p)⁻¹ *
      ((coordN0 E (thetaInt E) : ZMod p) + (coordN1 E (thetaInt E) : ZMod p) * r +
        (coordN2 E (thetaInt E) : ZMod p) * r ^ 2) = r
  rw [h0z, h1z, h2z]
  simp only [Int.cast_zero, zero_add, zero_mul, add_zero, inv_mul_cancel_left₀ hD]

/-- The height-1 prime ideal `ker(evMod)` of `O_K`. -/
noncomputable def primeOfRoot {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)) where
  asIdeal := RingHom.ker (evMod E r hr hD)
  isPrime := RingHom.ker_isPrime (evMod E r hr hD)
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 (KField E)) ∈ RingHom.ker (evMod E r hr hD) := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : (p : ℕ) = 0 := by exact_mod_cast hp_mem
    exact (Fact.out : p.Prime).ne_zero hp0

/-- Quadratic character `(ZMod p)ˣ ->* Multiplicative (ZMod 2)` via Euler's criterion. -/
def quadChar (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (ZMod p)ˣ →* Multiplicative (ZMod 2) where
  toFun u := if (u : ZMod p) ^ ((p - 1) / 2) = 1 then Multiplicative.ofAdd 0
    else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    have hodd : 2 * ((p - 1) / 2) = p - 1 := by
      have hp_odd := hp.out.odd_of_ne_two hp2
      obtain ⟨k, hk⟩ := hp_odd
      omega
    have hpm : ∀ w : (ZMod p)ˣ,
        (w : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (w : ZMod p) ^ ((p - 1) / 2) = -1 := by
      intro w
      have hsq : ((w : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, hodd]
        exact ZMod.pow_card_sub_one_eq_one w.ne_zero
      exact sq_eq_one_iff.mp hsq
    have hne : (1 : ZMod p) ≠ -1 := by
      intro h
      have h2 : (2 : ZMod p) = 0 := by linear_combination h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ p := hp.out.two_le
      omega
    rw [Units.val_mul, mul_pow]
    rcases hpm u with hu | hu <;> rcases hpm v with hv | hv
    · simp only [hu, hv, mul_one, ↓reduceIte]; rfl
    · simp only [hu, hv, one_mul, ↓reduceIte, hne.symm]; rfl
    · simp only [hu, hv, mul_one, ↓reduceIte, hne.symm]; rfl
    · simp only [hu, hv, neg_mul_neg, mul_one, ↓reduceIte, hne.symm]
      change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 + 1 : ZMod 2)
      congr 1

lemma quadChar_sq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
    quadChar p hp2 (u ^ 2) = 1 := by
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
    omega
  change (if ((u ^ 2 : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 then _ else _) = _
  rw [Units.val_pow_eq_pow_val, ← pow_mul, hodd, ZMod.pow_card_sub_one_eq_one u.ne_zero]
  simp only [↓reduceIte]
  rfl

/-- Helper: any `w ∈ KField E` with `v.valuation w = 1` equals `a / b` with `a, b ∈ O_K \ v`. -/
lemma exists_coprime_rep_of_val_eq_one
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) {w : KField E}
    (hw : v.valuation (KField E) w = 1) :
    ∃ a b : 𝓞 (KField E), a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
      w * (b : KField E) = (a : KField E) := by
  have hmem : w ∈ v.valuationSubringAtPrime (KField E) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    change v.valuation (KField E) w ≤ 1
    exact le_of_eq hw
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj v.asIdeal.primeCompl
    (⟨w, hmem⟩ : v.valuationSubringAtPrime (KField E))
  have habK : w * (b : KField E) = (a : KField E) := by
    have := congr_arg Subtype.val hab
    exact this
  have hb_not : b ∉ v.asIdeal := hb
  have ha_not : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := KField E)]
    change v.valuation (KField E) (a : KField E) = 1
    rw [← habK, map_mul, hw, one_mul]
    exact v.valuation_eq_one_iff_notMem.mpr hb_not
  exact ⟨a, b, ha_not, hb_not, habK⟩

/-- The local residue homomorphism `(KField E)ˣ ->* (ZMod p)ˣ` obtained by removing the power of a
fixed uniformizer `π` at `v = ker(evMod)` and reducing modulo `v`. -/
noncomputable def localResHom {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    (KField E)ˣ →* (ZMod p)ˣ := by
  let v := primeOfRoot E r hr hD
  let ev := evMod E r hr hD
  let π : KField E := Classical.choose (v.valuation_exists_uniformizer (KField E))
  have hπ_val : v.valuation (KField E) π = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec (v.valuation_exists_uniformizer (KField E))
  have hπ_ne : π ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hπ_val]; exact WithZero.coe_ne_zero)
  have hw_val : ∀ u : (KField E)ˣ,
      v.valuation (KField E) ((u : KField E) * π ^ (-(ordVal E v u))) = 1 := by
    intro u
    rw [map_mul, map_zpow₀, valuation_eq_exp_neg_ordVal, hπ_val, ← WithZero.exp_zsmul]
    rw [← WithZero.exp_add]
    have hexp : -(ordVal E v u) + (-(ordVal E v u)) • (-1 : ℤ) = 0 := by
      simp only [smul_eq_mul]; ring
    rw [hexp, WithZero.exp_zero]
  have hrep : ∀ u : (KField E)ˣ,
      ∃ a b : 𝓞 (KField E), a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
        ((u : KField E) * π ^ (-(ordVal E v u))) * (b : KField E) = (a : KField E) :=
    fun u => exists_coprime_rep_of_val_eq_one E v (hw_val u)
  have hev_eq : ∀ {w : KField E} {a₁ b₁ a₂ b₂ : 𝓞 (KField E)},
      b₁ ∉ v.asIdeal → b₂ ∉ v.asIdeal →
      w * (b₁ : KField E) = (a₁ : KField E) → w * (b₂ : KField E) = (a₂ : KField E) →
      ev a₁ / ev b₁ = ev a₂ / ev b₂ := by
    intro w a₁ b₁ a₂ b₂ hb₁ hb₂ h₁ h₂
    have heqK : ((a₁ * b₂ : 𝓞 (KField E)) : KField E) = ((a₂ * b₁ : 𝓞 (KField E)) : KField E) := by
      change algebraMap (𝓞 (KField E)) (KField E) (a₁ * b₂) =
        algebraMap (𝓞 (KField E)) (KField E) (a₂ * b₁)
      rw [map_mul, map_mul]
      change (a₁ : KField E) * (b₂ : KField E) = (a₂ : KField E) * (b₁ : KField E)
      rw [← h₁, ← h₂]
      ring
    have heqO : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective (𝓞 (KField E)) (KField E) heqK
    have heqZ : ev a₁ * ev b₂ = ev a₂ * ev b₁ := by
      rw [← map_mul, ← map_mul, heqO]
    have hb₁' : ev b₁ ≠ 0 := hb₁
    have hb₂' : ev b₂ ≠ 0 := hb₂
    rw [div_eq_div_iff hb₁' hb₂']
    exact heqZ
  refine
    { toFun := fun u =>
        let a := (hrep u).choose
        let b := (hrep u).choose_spec.choose
        have ha : ev a ≠ 0 := (hrep u).choose_spec.choose_spec.1
        have hb : ev b ≠ 0 := (hrep u).choose_spec.choose_spec.2.1
        Units.mk0 (ev a / ev b) (div_ne_zero ha hb)
      map_one' := by
        ext
        simp only [Units.val_mk0, Units.val_one]
        have h1 := (hrep 1).choose_spec.choose_spec
        have h1_rep : ((1 : (KField E)ˣ) * π ^ (-(ordVal E v 1))) * (1 : 𝓞 (KField E)) =
            ((1 : 𝓞 (KField E)) : KField E) := by
          simp [ordVal_one]
        have hnot1 : (1 : 𝓞 (KField E)) ∉ v.asIdeal := by
          intro hm
          have h0 : ev 1 = 0 := hm
          rw [map_one] at h0
          exact one_ne_zero h0
        have heq := hev_eq h1.2.1 hnot1 h1.2.2 h1_rep
        simpa [map_one] using heq
      map_mul' := fun u₁ u₂ => by
        ext
        simp only [Units.val_mk0, Units.val_mul]
        set a₁ := (hrep u₁).choose
        set b₁ := (hrep u₁).choose_spec.choose
        set a₂ := (hrep u₂).choose
        set b₂ := (hrep u₂).choose_spec.choose
        set a₁₂ := (hrep (u₁ * u₂)).choose
        set b₁₂ := (hrep (u₁ * u₂)).choose_spec.choose
        have h1 := (hrep u₁).choose_spec.choose_spec
        have h2 := (hrep u₂).choose_spec.choose_spec
        have h12 := (hrep (u₁ * u₂)).choose_spec.choose_spec
        have hb_prod : b₁ * b₂ ∉ v.asIdeal := fun hm =>
          (v.isPrime.mem_or_mem hm).elim h1.2.1 h2.2.1
        have hprod_rep : (((u₁ * u₂ : (KField E)ˣ) : KField E) * π ^ (-(ordVal E v (u₁ * u₂)))) *
            ((b₁ * b₂ : 𝓞 (KField E)) : KField E) = ((a₁ * a₂ : 𝓞 (KField E)) : KField E) := by
          rw [Units.val_mul, ordVal_mul, neg_add, zpow_add₀ hπ_ne]
          have hcb : ((b₁ * b₂ : 𝓞 (KField E)) : KField E) = (b₁ : KField E) * (b₂ : KField E) :=
            map_mul (algebraMap (𝓞 (KField E)) (KField E)) b₁ b₂
          have hca : ((a₁ * a₂ : 𝓞 (KField E)) : KField E) = (a₁ : KField E) * (a₂ : KField E) :=
            map_mul (algebraMap (𝓞 (KField E)) (KField E)) a₁ a₂
          rw [hcb, hca]
          calc ((u₁ : KField E) * (u₂ : KField E)) *
                (π ^ (-ordVal E v u₁) * π ^ (-ordVal E v u₂)) *
                ((b₁ : KField E) * (b₂ : KField E))
              = ((u₁ : KField E) * π ^ (-ordVal E v u₁) * (b₁ : KField E)) *
                ((u₂ : KField E) * π ^ (-ordVal E v u₂) * (b₂ : KField E)) := by ring
            _ = (a₁ : KField E) * (a₂ : KField E) := by rw [h1.2.2, h2.2.2]
        have heq := hev_eq h12.2.1 hb_prod h12.2.2 hprod_rep
        rw [heq, map_mul, map_mul, mul_div_mul_comm] }

lemma localResHom_of_int {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0)
    {a : 𝓞 (KField E)} (ha : evMod E r hr hD a ≠ 0) :
    ((localResHom E r hr hD (Units.mk0 (a : KField E) (by
      intro h0
      have ha0 : a = 0 := IsFractionRing.injective (𝓞 (KField E)) (KField E) (by simpa using h0)
      exact ha (by rw [ha0, map_zero]))) : (ZMod p)ˣ) : ZMod p) = evMod E r hr hD a := by
  let v := primeOfRoot E r hr hD
  let ev := evMod E r hr hD
  have ha_not : a ∉ v.asIdeal := ha
  have ha0 : a ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
  have hord0 : ordVal E v (Units.mk0 (a : KField E) (by exact_mod_cast ha0)) = 0 :=
    ordVal_eq_zero_of_notMem E v ha_not
  dsimp only [localResHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
  generalize_proofs _ _ pf_pi pf_a0 pf_ex pf_b _
  set a' := pf_ex.choose
  set b' := pf_b.choose
  have hspec := pf_b.choose_spec
  have heqK : ((a' : 𝓞 (KField E)) : KField E) = ((a * b' : 𝓞 (KField E)) : KField E) := by
    have h1 : (a : KField E) * Classical.choose pf_pi ^
        (-ordVal E v (Units.mk0 (a : KField E) pf_a0)) * (b' : KField E) = (a' : KField E) :=
      hspec.2.2
    have hpow1 : Classical.choose pf_pi ^ (-ordVal E v (Units.mk0 (a : KField E) pf_a0)) = 1 := by
      have hord0' : ordVal E v (Units.mk0 (a : KField E) pf_a0) = 0 := hord0
      rw [hord0', neg_zero, zpow_zero]
    rw [hpow1, mul_one] at h1
    change (a' : KField E) = algebraMap (𝓞 (KField E)) (KField E) (a * b')
    rw [map_mul]
    exact h1.symm
  have heqO : a' = a * b' := IsFractionRing.injective (𝓞 (KField E)) (KField E) heqK
  have heqZ : ev a' = ev a * ev b' := by rw [heqO, map_mul]
  have hb' : ev b' ≠ 0 := hspec.2.1
  rw [Units.val_mk0]
  change ev a' / ev b' = ev a
  rw [heqZ, mul_div_cancel_right₀ _ hb']

/-- The mod-p 2-descent group homomorphism `E(Q) ->+ ZMod 2` attached to a root `r` of
`X^3 + A X + B mod p` (with `p` odd prime, `p ∤ discInt E`). -/
noncomputable def mod2Descent {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    E.toWeierstrass.Point →+ ZMod 2 := by
  let χraw : (KField E)ˣ →* Multiplicative (ZMod 2) :=
    (quadChar p hp2).comp (localResHom E r hr hD)
  let χquot : ((KField E)ˣ ⧸ sqSubgroup (KField E)) →* Multiplicative (ZMod 2) :=
    QuotientGroup.lift (sqSubgroup (KField E)) χraw (by
      rintro _ ⟨w, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      change quadChar p hp2 (localResHom E r hr hD (w ^ 2)) = 1
      rw [map_pow]
      exact quadChar_sq p hp2 _)
  exact
    { toFun := fun P => Multiplicative.toAdd (χquot (Additive.toMul (phi E P)))
      map_zero' := by
        change Multiplicative.toAdd (χquot 1) = 0
        rw [map_one]; rfl
      map_add' := fun P Q => by
        rw [map_add]
        change Multiplicative.toAdd (χquot (Additive.toMul (phi E P) * Additive.toMul (phi E Q))) =
          Multiplicative.toAdd (χquot (Additive.toMul (phi E P))) +
          Multiplicative.toAdd (χquot (Additive.toMul (phi E Q)))
        rw [map_mul]; rfl }

lemma scaled_calc {K : Type} [Field K] [CharZero K] (u X : ℤ) (z : K) (hu : (u : K) ≠ 0) :
    (X : K) - (u : K)^2 * z = (((((X : ℚ) / (u : ℚ)^2) : ℚ) : K) - z) * (u : K)^2 := by
  push_cast
  rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hu), mul_comm z]

lemma res_value {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0)
    (w : (KField E)ˣ) (a : 𝓞 (KField E)) (ha : (a : KField E) = w.val)
    (hne : evMod E r hr hD a ≠ 0) :
    ((localResHom E r hr hD w : (ZMod p)ˣ) : ZMod p) = evMod E r hr hD a := by
  have ha0 : (a : KField E) ≠ 0 := by rw [ha]; exact w.ne_zero
  have hunit : w = Units.mk0 (a : KField E) ha0 := Units.ext ha.symm
  rw [hunit, localResHom_of_int E r hr hD hne]

lemma descent_value {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0)
    {x y : ℚ} (hns : E.toWeierstrass.Nonsingular x y)
    (v : (KField E)ˣ) (d : ZMod p)
    (hres : ((localResHom E r hr hD
      (Units.mk0 ((x : KField E) - theta E) (x_sub_theta_ne_zero E x) * v^2) :
      (ZMod p)ˣ) : ZMod p) = d) :
    mod2Descent E hp2 r hr hD (.some _ _ hns) =
      if d ^ ((p - 1) / 2) = 1 then 0 else 1 := by
  let w := Units.mk0 ((x : KField E) - theta E) (x_sub_theta_ne_zero E x)
  change ((localResHom E r hr hD (w * v^2) : (ZMod p)ˣ) : ZMod p) = d at hres
  change Multiplicative.toAdd (quadChar p hp2 (localResHom E r hr hD w)) = _
  have hsq : quadChar p hp2 (localResHom E r hr hD (w * v^2)) =
      quadChar p hp2 (localResHom E r hr hD w) := by
    rw [map_mul, map_pow, map_mul, quadChar_sq, mul_one]
  rw [← hsq]
  change Multiplicative.toAdd (if ((localResHom E r hr hD (w * v^2) : (ZMod p)ˣ) : ZMod p) ^
      ((p - 1) / 2) = 1 then Multiplicative.ofAdd (0 : ZMod 2)
    else Multiplicative.ofAdd (1 : ZMod 2)) = _
  rw [hres]
  split_ifs <;> rfl

lemma mod2_scaled {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0)
    (u X : ℤ) (hu : u ≠ 0) {y : ℚ}
    (hns : E.toWeierstrass.Nonsingular ((X : ℚ) / (u : ℚ)^2) y)
    (hne : (X : ZMod p) - (u : ZMod p)^2 * r ≠ 0) :
    mod2Descent E hp2 r hr hD (.some _ _ hns) =
      if ((X : ZMod p) - (u : ZMod p)^2 * r) ^ ((p - 1) / 2) = 1 then 0 else 1 := by
  let a : 𝓞 (KField E) := (X : 𝓞 (KField E)) - (u : 𝓞 (KField E))^2 * thetaInt E
  have hev : evMod E r hr hD a = (X : ZMod p) - (u : ZMod p)^2 * r := by
    simp only [a, map_sub, map_mul, map_pow, map_intCast, evMod_thetaInt]
  have hne' : evMod E r hr hD a ≠ 0 := by rwa [hev]
  let x := (X : ℚ) / (u : ℚ)^2
  have hu' : (u : KField E) ≠ 0 := by exact_mod_cast hu
  let v := Units.mk0 (u : KField E) hu'
  let w := Units.mk0 ((x : KField E) - theta E) (x_sub_theta_ne_zero E x)
  have ha : (a : KField E) = ↑(w * v^2) := by
    change algebraMap (𝓞 (KField E)) (KField E) ((X : 𝓞 (KField E)) -
      (u : 𝓞 (KField E))^2 * thetaInt E) = _
    rw [map_sub, map_mul, map_pow, map_intCast, map_intCast, Units.val_mul, Units.val_pow_eq_pow_val]
    change (X : KField E) - (u : KField E)^2 * theta E =
      (((((X : ℚ) / (u : ℚ)^2) : ℚ) : KField E) - theta E) * (u : KField E)^2
    exact scaled_calc u X (theta E) hu'
  apply descent_value E hp2 r hr hD hns v
  exact (res_value E r hr hD (w * v^2) a ha hne').trans hev

end ModPDescent

end Family22

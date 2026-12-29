import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenCharFI
-- SPDX-License-Identifier: Apache-2.0

/-!
# Core Definitions for `GaussianNormPrimeAngleMinorTransfer`

Collects the exact frozen definitions from the target statement together with
the Hecke-twisted prime exponential sums `heckePrimeSum` and Fejér-Fourier
coefficients `fourierCoeff` used across Stages 1–5.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset

noncomputable section

/-- Angular window width `δ(X) = X^(-1/100)`. -/
def delta (X : ℕ) : ℝ :=
  Real.rpow (X : ℝ) (-(1 / 100 : ℝ))

/-- Tent / Fejér bump `bump(t) = max 0 (1 - |t|)`. -/
def bump (t : ℝ) : ℝ :=
  max 0 (1 - |t|)

/-- Prime logarithmic weight `w(p) = log p`. -/
def pWeight (p : ℕ) : ℝ :=
  Real.log (p : ℝ)

/-- Split primes `p ∈ [2, 2X]` with `p ≡ 1 (mod 4)`. -/
def PSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 1)

/-- Angular bump weight over ordered two-square representations `a^2 + b^2 = p`, `1 ≤ b < a`. -/
def aWeight (X p : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 p, ∑ b ∈ (Finset.Icc 1 a).filter
    (fun b => b < a ∧ a ^ (2 : ℕ) + b ^ (2 : ℕ) = p),
      bump ((Real.arctan ((b : ℝ) / (a : ℝ)) - Real.pi / 8) / delta X)

/-- Additive phase `e(α p) = exp(2 π i α p)`. -/
def phase (α : ℝ) (p : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (p : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Major arcs `q ≤ ⌊X^(1/50)⌋₊`, `‖α - a / q‖_𝕋 ≤ X^(-49/50) / q`. -/
def major (X : ℕ) (α : ℝ) : Prop :=
  ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊Real.rpow (X : ℝ) (1 / 50 : ℝ)⌋₊ ∧
    a < q ∧ Nat.Coprime a q ∧
    min |α - (a : ℝ) / (q : ℝ)| (1 - |α - (a : ℝ) / (q : ℝ)|) ≤
      Real.rpow (X : ℝ) (-49 / 50 : ℝ) / (q : ℝ)

/-- Target exponential sum over split primes `p ∈ PSet X`. -/
def targetSum (X : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ PSet X,
    ((pWeight p * (aWeight X p - (4 / Real.pi) * delta X) : ℝ) : ℂ) * phase α p

/-- Fourier coefficient `c_k(δ) = (4 / π) * δ * (sin(4 k δ) / (4 k δ))^2` for `k ≥ 1`. -/
def bumpFourierCoeff (δ : ℝ) (k : ℕ) : ℝ :=
  (4 / Real.pi) * δ * (Real.sin (4 * (k : ℝ) * δ) / (4 * (k : ℝ) * δ)) ^ 2

/-- Truncation cutoff `K(X) = ⌊X^(1/25)⌋₊` for the Fourier expansion. -/
def fourierCutoff (X : ℕ) : ℕ :=
  ⌊Real.rpow (X : ℝ) (1 / 25 : ℝ)⌋₊

/-- Cosine-harmonic Hecke prime sum
`S_k(X, α) = (1/2) * ∑_{z ∈ gPrimaryPrimes (2X), gnorm z ∈ PSet X} log(gnorm z) * gAngChar (2k) z * phase α (gnorm z)`.
In `TwoSquaresUnique` we prove this equals `∑_{p ∈ PSet X} log p * cos(8 k θ_p) * e(α p)`. -/
def heckePrimeSum (k X : ℕ) (α : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) *
    ∑ z ∈ (GaussianChen.gPrimaryPrimes (2 * X)).filter (fun z => GaussianChen.gnorm z ∈ PSet X),
      ((Real.log (GaussianChen.gnorm z : ℝ) : ℝ) : ℂ) *
        Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.gAngChar (2 * (k : ℤ)) z *
        phase α (GaussianChen.gnorm z)

lemma delta_pos {X : ℕ} (hX : 1 ≤ X) : 0 < delta X := by
  unfold delta
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < X)) _

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  le_max_left _ _

lemma bump_le_one (t : ℝ) : bump t ≤ 1 := by
  unfold bump
  exact max_le zero_le_one (by linarith [abs_nonneg t])

lemma bump_neg (t : ℝ) : bump (-t) = bump t := by
  simp [bump]

lemma bump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  unfold bump
  exact max_eq_left (by linarith)

lemma norm_phase (α : ℝ) (p : ℕ) : ‖phase α p‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

lemma phase_add (α β : ℝ) (p : ℕ) : phase (α + β) p = phase α p * phase β p := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_mul_nat (α : ℝ) (m n : ℕ) : phase α (m * n) = phase (α * (m : ℝ)) n := by
  unfold phase
  congr 1
  push_cast
  ring

lemma phase_int_shift (α : ℝ) (m : ℤ) (p : ℕ) : phase (α + (m : ℝ)) p = phase α p := by
  unfold phase
  have h : (((2 * Real.pi * (α + (m : ℝ)) * (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * α * (p : ℝ) : ℝ) : ℂ) * Complex.I) +
        (((m * (p : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma sum_pWeight_PSet_le (X : ℕ) :
    ∑ p ∈ PSet X, pWeight p ≤ 4 * (X : ℝ) := by
  have hsub : PSet X ⊆ (Finset.Iic (2 * X)).filter Nat.Prime := by
    intro p hp
    simp only [PSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.2, hp.2.1⟩
  have hle1 : ∑ p ∈ PSet X, pWeight p ≤
      ∑ p ∈ (Finset.Iic (2 * X)).filter Nat.Prime, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hth : ∑ p ∈ (Finset.Iic (2 * X)).filter Nat.Prime, Real.log (p : ℝ) =
      Chebyshev.theta ((2 * X : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc, Nat.floor_natCast]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨hp2.pos, hp1⟩, hp2⟩
    · rintro ⟨⟨_, hp1⟩, hp2⟩
      exact ⟨hp1, hp2⟩
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
      _ = 2 := Real.log_exp 2
  have hch := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ((2 * X : ℕ) : ℝ) by positivity)
  rw [hth] at hle1
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  push_cast at hch hle1
  nlinarith [hle1, hch, hlog4, hXnn]

end

end GaussianNormMinor

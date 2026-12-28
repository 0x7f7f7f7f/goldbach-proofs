import Mathlib

/-! The physical translation estimate for a long column, after separating
one small common divisor. The factor sets and coefficients are arbitrary.
The window is on the product, in integer coordinates. -/
namespace AdjacentPair.Long
open Finset Filter
open scoped Classical
noncomputable section

def box (X : ℕ) (u : ℝ) (R : Finset ℕ) : Prop :=
  ∀ r ∈ R, (X : ℝ) ^ u ≤ r ∧ (r : ℝ) ≤ 2 * (X : ℝ) ^ u

def coarse (X : ℕ) (s : ℝ) (R : Finset ℕ) : Prop :=
  ∀ r ∈ R, ∀ p : ℕ, p.Prime → p ∣ r → (X : ℝ) ^ s < p

def expense (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ) (n : ℤ) : ℝ :=
  ∑ r ∈ R, ∑ l ∈ V, if ((q * r * l : ℕ) : ℤ) ∣ n then b r * c l else 0

def mainValue (R V : Finset ℕ) (b c : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R, ∑ l ∈ V, (b r * c l) / ((r : ℝ) * l)

def error (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ) (lo hi n : ℤ) : ℝ :=
  if lo ≤ n ∧ n ≤ hi then
    expense q R V b c n - if (q : ℤ) ∣ n then mainValue R V b c else 0
  else 0

def domain (δ u v : ℝ) : Prop :=
  5/9 + δ ≤ u+v ∧ u+v ≤ 23/36-δ ∧ v ≤ 11/36-δ ∧
  δ ≤ v - (2*(u+v)-1) ∧ v - (2*(u+v)-1) ≤ 1/6 + δ/100 ∧
  2*(u+v)-1 + 3*v ≤ 10/9-δ

/-- Allow any fixed positive slack in the geometric conditions.
The saving and the permitted length of the small multiplier are uniform. -/
def Translation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1/9 ∧
  ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (u v : ℝ) (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ)
        (lo hi : ℤ) (S : Finset ℤ),
      domain δ u v →
      0 < q → (q : ℝ) ≤ (X : ℝ) ^ σ →
      box X u R → box X v V →
      coarse X κ₀ R → coarse X κ₀ V →
      coarse X (v - (2*(u+v)-1) + δ) V →
      (∀ l ∈ V, Squarefree l) →
      (∀ r ∈ R, |b r| ≤ 625) → (∀ l ∈ V, |c l| ≤ 625) →
      (X : ℤ) ≤ 16 * lo → hi ≤ 4 * (X : ℤ) →
      (X : ℝ) ^ κ ≤ S.card →
      (∀ d ∈ S, (|d| : ℝ) ≤ (X : ℝ) ^ (1-ξ)) →
        (∑ x ∈ Icc (-(6 * (X : ℤ))) (6 * (X : ℤ)),
          ((∑ d ∈ S, error q R V b c lo hi (x-d)) / (S.card : ℝ))^2)
               ≤ (X : ℝ) ^ (1 - σ)

end
end AdjacentPair.Long

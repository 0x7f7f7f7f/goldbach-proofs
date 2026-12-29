import Conjectures.LonelyRunner.GeneralTentFourierHeightBound

-- Uses tiphereth-a's FiniteSpeed framework.
noncomputable section
open FiniteSpeed
namespace SGrid

def spec (B : ℕ) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (c : I → ℝ),
    (∀ i, (a i).natAbs ≤ B) ∧ (∀ i, 0 ≤ c i) ∧
    (∃ i, a i = 0 ∧ r ≤ c i) ∧
    ∀ x : ℝ, (f x : ℂ) = ∑ i, (c i : ℂ) * wave (a i * x)

def y {n : ℕ} (v : Fin n → ℕ) (x : Fin n → ℝ) (Q j : ℕ) (i : Fin n) :=
  (v i : ℝ) * ((j : ℝ) / (Q : ℝ)) - x i

def annih {n : ℕ} (v : Fin n → ℕ) (B : ℕ) (x : Fin n → ℝ) :=
  ∀ a : Fin n → ℤ, rel v B a → (∑ i, (a i : ℝ) * x i) = 0

end SGrid

import Mathlib

/-! Matrix coordinates for the constant pinned form of Liu, Theorem 6.2. -/
noncomputable section
open scoped Matrix
namespace PW

variable {k G : Type} [Field k] [Group G] {n : ℕ}

def ev (f : MvPolynomial (Fin n × Fin n) k) (x : Matrix (Fin n) (Fin n) k) : k :=
  MvPolynomial.eval (fun j => x j.1 j.2) f

variable (A : G →* Matrix (Fin n) (Fin n) k)

def van (Y : Set G) (f : MvPolynomial (Fin n × Fin n) k) : Prop :=
  ∀ y ∈ Y, ev f (A y) = 0

def zar (Y : Set G) : Set G := {x : G | ∀ f, van A Y f → ev f (A x) = 0}

def red (Y : Set G) : Prop :=
  ∀ H : Subgroup G,
    (∀ x ∈ H, x ∈ zar A Y ∧ (A x - 1) ^ n = 0 ∧
        ∀ g ∈ Y, g * x * g⁻¹ ∈ H) → ∀ x ∈ H, x = 1

def co (K : Subgroup G) (P : Matrix (Fin n) (Fin n) k) (w : Fin n → ℤ) : Prop :=
  IsUnit P ∧ ∀ a : kˣ, ∃ x ∈ K, A x * P = P * Matrix.diagonal (fun j => ((a ^ w j : kˣ) : k))

def par (P : Matrix (Fin n) (Fin n) k) (w : Fin n → ℤ) (g : G) : Prop :=
  ∀ i j, w i < w j → (P⁻¹ * A g * P) i j = 0

end PW

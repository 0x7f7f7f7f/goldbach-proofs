import Mathlib

namespace AdjacentPair.Walk
open Finset Filter
noncomputable section

/-- Endpoints are written in integer coordinates on either side of a reflection. -/
def grid (W : ℕ) (a l r : ℤ) : Finset ℤ :=
  (Icc l r).filter fun x => x ≡ a [ZMOD (W : ℤ)]

def Endpoints (X W : ℕ) (a l r : ℤ) : Prop :=
  (X : ℤ) ≤ 4 * l ∧ 4 * r ≤ 7 * (X : ℤ) ∧ (X : ℤ) ≤ 5 * (r - l) ∧ Int.gcd a W = 1

def avg {ι : Type*} (I : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ x ∈ I, f x) / (I.card : ℝ)

def primeCol (X W : ℕ) (x : ℤ) : ℝ :=
  if x.natAbs.Prime then (W.totient : ℝ) / W * Real.log X else 0

def Shifts (X W D : ℕ) (κ : ℝ) (S : Finset ℤ) : Prop :=
  (X : ℝ) ^ κ ≤ (S.card : ℝ) ∧ ∀ d ∈ S, |d| ≤ (D : ℤ) ∧ (W : ℤ) ∣ d

def O2 (X W D : ℕ) (κ γ ε : ℝ) (V : ℤ → ℝ) : Prop :=
  ∀ a l r : ℤ, Endpoints X W a l r →
    ∀ S : Finset ℤ, Shifts X W D κ S →
      avg (grid W a l r) (fun x => |avg S (fun d => V (x - d)) - γ|) ≤ ε

def O5 (X W : ℕ) (η γ ε : ℝ) (V : ℤ → ℝ) : Prop :=
  ∀ a l r : ℤ, Endpoints X W a l r →
    |avg (grid W a l r) (primeCol X W) - 1| ≤ ε ∧
    |avg (grid W a l r) V - γ| ≤ ε ∧
    avg (grid W a l r) (fun x => |V x - primeCol X W x|) ≤ 1 - η

def RoughCol (X W : ℕ) (s C : ℝ) (V : ℤ → ℝ) : Prop :=
  ∀ x : ℤ, (X : ℤ) ≤ 8 * x → x ≤ 2 * (X : ℤ) →
    |V x| ≤ C * ((W.totient : ℝ) / W * Real.log X) ∧
    (V x ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (X : ℝ) ^ s → ¬ (p : ℤ) ∣ x)

/-- A single set of constants works at every accuracy, after increasing X. -/
def Ordinary (wheel : ℕ → ℕ) : Prop :=
  ∃ κ s C η γ ξ : ℝ, 0 < κ ∧ κ < 1 / 9 ∧ 0 < s ∧ 0 < C ∧ 0 < η ∧ 0 < γ ∧
    0 < ξ ∧ κ + 2 * ξ < 1 / 9 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, D * (wheel X)^10000 ≤ X →
      (D : ℝ) ≤ (X : ℝ) ^ (1 - ξ) →
      ∃ V : ℤ → ℝ, RoughCol X (wheel X) s C V ∧
        O2 X (wheel X) D κ γ ε V ∧ O5 X (wheel X) η γ ε V

end
end AdjacentPair.Walk

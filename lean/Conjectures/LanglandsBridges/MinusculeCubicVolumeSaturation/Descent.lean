import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Coordinate

noncomputable section
open scoped Classical
namespace MCV

def Descends (R₀ : Subalgebra ℚ P) (p : P) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : P →ₐ[ℚ] K),
    f gen.det ≠ 0 → g gen.det ≠ 0 → (∀ x ∈ R₀, f x = g x) → f p = g p

def LinearDen (R₀ : Subalgebra ℚ P) : Prop :=
  ∃ q ∈ R₀, q ≠ (0 : P) ∧ ∀ (n : ℕ) (p : P),
    p.totalDegree ≤ n → Descends R₀ p → q^n * p ∈ R₀

def detF : Func := fun A => A.det

def Denom (c : Cub ℚ) (q : Func) : Prop :=
  ∀ (n : ℕ) (p : P), p.totalDegree ≤ n → Descends (R c) p →
    (fun A => (q A)^n * ev A p) ∈ cubicAlg c

def Saturates (c : Cub ℚ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ (n : ℕ) (p : P), p.totalDegree ≤ n → Descends (R c) p →
    (fun A => A.det ^ (B*n) * ev A p) ∈ cubicAlg c

end MCV

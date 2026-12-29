import Conjectures.Collatz.InverseUniformGrowth.G016
import Conjectures.Collatz.InverseUniformGrowth.G032
section
 

noncomputable section
namespace MathFind.Bridge

open Finset Real
open scoped Classical

def VisibleBound (d H₀ : ℕ) (ε σ F C : ℝ) : Prop :=
  ∀ H, H₀ ≤ H →
    ∃ U : ℕ × ℕ → ℝ, Summable U ∧ (∀ p, 0 ≤ U p) ∧
    ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
      (∀ w : Word, w.length = (h+1)*d → |z w| ≤ 1) →
      (∀ u v : Word, u.length = (h+1)*d → v.length = (h+1)*d →
        visible d ((h+1)*d) u v → z u = z v) →
      ∃ bins : Finset ℕ, (∀ m ∈ bins, (sizeLog d (j-1) h)^2 ≤ C*m) ∧
        |avg ((h+1)*d) (fun w => z w * flag d j h x w)| ≤
          U (j,h) + ∑ m ∈ bins, exp (F*m) * avg ((h+1)*d)
            (fun w => |z w| * mark (σ*m ≤ cover d H ((h+1)*d) ε w))

end MathFind.Bridge
end
end

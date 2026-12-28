import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitStageScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section


/-- Translate the first real parameter of a spread. -/
def shiftedSpread (F : Spread) (y : ℝ) : Spread :=
  fun u μ x H v w => F (y+u) μ x H v w

/-- The parameter y has no influence on the cost of the local derivatives. -/
def CenterFee (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {T τ ν p t a A : ℝ} {w₁ w₂ ψ : ℝ → ℂ}, RowBox T τ ν → Cut k A w₁ → Cut k A w₂ →
    (∀ z, Jet k ψ z A) → 1 ≤ A → |p| ≤ A → |t| ≤ A → |a| ≤ A →
    ∀ y : ℝ, SpreadJet k (shiftedSpread (spread T τ ν w₁ w₂ ψ p t a) y) A (C A)

namespace Stage

def field (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) : Spread :=
  spread t.T₁ (t.τ q) (t.ν q) (t.w₁ q) (t.w₂ q) (t.ψ q)
    (g.loc b.1) (g.loc b.2.1) (g.loc b.2.2)

def qeff (q : Duo) (i : ℤ) : ℕ := if i = 0 then 1 else q.1

def beamSum (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (W : ℝ) :=
  ∑ m ∈ t.I, ∑ i ∈ retain q.1 t.T₁ (W/2), t.a m •
    beams (t.field g b q) t.s t.B W (i*t.T₁/q.1) (m/t.U) (qeff q i) m
      (shiftAt q.1 q.2 t.d₀ i)

end Stage

end
end AdjacentPair.Projective

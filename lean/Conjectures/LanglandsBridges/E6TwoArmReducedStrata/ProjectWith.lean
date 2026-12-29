import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Whole

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k]

def projectWith (l m : D → ℕ) (u v w : List D) (x : Coord k) (ri : J) : k :=
  let r := ri.1
  let j := ri.2
  let part := ∑ p ∈ u.toFinset, ∑ q ∈ w.toFinset,
    if r ∈ v ∧ p + q = r then (jet m x p - jet l x p) * jet l x q else 0
  if j < l r then x ri + part.coeff j else 0

theorem projectWith_eq (a b : ℕ) (τ : Fin 6 → ℕ) :
    projectWith (k := k) (short a b) (full a b τ) xs ws zs = proj a b τ := by
  unfold projectWith proj corr
  rfl

end ETS

import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Dual

noncomputable section
open scoped Classical
namespace ACG

variable {A K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Module.Basis A K V)

def ax (X : Set V) (i : A) (x : ↥X) := B.repr x.val i

def Rep {n : ℕ} (f : W K V n) (g : List A → K) : Prop :=
  deg n g ∧ ∀ u : Fin n → A, g (List.ofFn u) = f (B ∘ u)

def adj0 (X : Set V) {n : ℕ} (f : W K V (n+2)) : Prop :=
  ∀ (x : ↥X) (u : Fin n → V), f (Fin.cons x.val (Fin.cons x.val u)) = 0

def head0 {X₀ : Type} [Fintype A] (q : A → X₀ → K) (g : List A → K) : Prop :=
  ∀ r : List A, formAt q g [] r = 0

end ACG

import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type} (K : Type) [Field K] (N : A → A → Prop)

def GraphFns (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | deg n f ∧ graph N f}

def GraphTrace (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | deg n f ∧ graph N f ∧ sing n f}

def Cocycle (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | deg n f ∧ tail N f ∧ cycsum K n f}

variable [DecidableEq A]
def CoreTrace (S : Finset A) (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | exactSupport n S f ∧ graph N f ∧ sing n f}

def FullCocycle (S : Finset A) (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧ deg n f ∧ tail N f ∧ cycsum K n f}

end ACG

import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Spaces

noncomputable section
open scoped Classical
namespace ACG

variable {A K X : Type} [Field K]

def costW (b : A → ℕ) (w : List A) := (w.map b).sum
def mon (q : A → X → K) (w : List A) (v : X) := (w.map fun i => q i v).prod
def standards (N : A → A → Prop) (n : ℕ) := {w : List A // w.length = n ∧ standard N w}

def Straighten (N : A → A → Prop) (b : A → ℕ) (q : A → X → K) : Prop :=
  ∀ i j, ¬ N i j → ¬ N j i → mon q [i,j] ∈
    Submodule.span K {f | ∃ u v : A, b i + b j < b u + b v ∧ f = mon q [u,v]}

def BasisOK (N : A → A → Prop) (b : A → ℕ) (q : A → X → K) : Prop :=
  (∀ n, LinearIndependent K (fun w : standards N n => mon q w.val)) ∧
  ∀ w : List A, mon q w ∈ Submodule.span K
    {f | ∃ u : List A, u.length = w.length ∧ standard N u ∧
      (costW b w < costW b u ∨ w.Perm u) ∧ f = mon q u}

def Projections (N : A → A → Prop) (b : A → ℕ) (q : A → X → K)
    (d : List A → Module.Dual K (X → K)) : Prop :=
  (∀ u, standard N u → d u (mon q u) = 1) ∧
  (∀ u v, standard N u → standard N v → u.length = v.length → u ≠ v → d u (mon q v) = 0) ∧
  (∀ u v, standard N u → u.length = v.length → d u (mon q v) ≠ 0 →
    costW b v < costW b u ∨ v.Perm u)

variable [Fintype A]

def formAt (q : A → X → K) (f : List A → K) (l r : List A) : X → K :=
  ∑ i : A, ∑ j : A, f (l ++ i :: j :: r) • mon q [i,j]

def good (q : A → X → K) (f : List A → K) :=
  ∀ l r, formAt q f l r = 0

def DefFns (q : A → X → K) (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | deg n f ∧ good q f}

def DefTrace (q : A → X → K) (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | deg n f ∧ good q f ∧ sing n f}

def DefCocycle (q : A → X → K) (n : ℕ) : Submodule K (List A → K) :=
  Submodule.span K {f | deg n f ∧ (∀ x, good q (fun w => f (x :: w))) ∧ cycsum K n f}

def row (q : A → X → K) (d : List A → Module.Dual K (X → K))
    (f : List A → K) (l : List A) (i j : A) (r : List A) :=
  d [i,j] (formAt q f l r)

def LowerRank (b : A → ℕ) (r : List A → ℕ) (v w : List A) :=
  costW b v < costW b w ∨ (costW b v = costW b w ∧ r v < r w)

def Ranking (N : A → A → Prop) (r : List A → ℕ) :=
  ∀ (l : List A) (i j : A) (t : List A), N i j → i ≠ j →
    r (l ++ j :: i :: t) < r (l ++ i :: j :: t)

def Done (N : A → A → Prop) (b : A → ℕ) (q : A → X → K)
    (d : List A → Module.Dual K (X → K)) (r : List A → ℕ) (f : List A → K) (w : List A) :=
  ∀ l i j t, N i j → LowerRank b r (l ++ i :: j :: t) w → row q d f l i j t = 0

end ACG

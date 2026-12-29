import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common

noncomputable section
open scoped Classical
namespace EFC

variable {K G : Type} [Field K] [Monoid G]

/-- A simple reflection representative with nonzero parameter. -/
def nRep (x : L → K → G) (i : Fin 7) (t : K) : G :=
  x (base i) t * x (-base i) t⁻¹ * x (base i) t

def lower (x : L → K → G) : Submonoid G :=
  Submonoid.closure {g : G | ∃ a : L, Rt a ∧ level a < 0 ∧ ∃ t : K, g = x a t}

def normalizer (x : L → K → G) : Submonoid G :=
  Submonoid.closure {g : G | ∃ i : Fin 7, ∃ t : K, t ≠ 0 ∧ g = nRep x i t}

def rootWords (x : L → K → G) : Submonoid G :=
  Submonoid.closure {g : G | ∃ a : L, Rt a ∧ ∃ t : K, g = x a t}

/-- Root facts used by the word reduction. -/
structure BruhatRoots : Prop where
  simple : ∀ i, Rt (base i)
  neg : ∀ a, Rt a → Rt (-a)
  ht_ne : ∀ a, Rt a → level a ≠ 0
  reflect : ∀ i a, Rt a → Rt (EFC.refl (base i) a)
  stable : ∀ i a, Rt a → level a < 0 → a ≠ -base i → level (EFC.refl (base i) a) < 0
  descend : ∀ a, Rt a → 0 < level a → ∃ i, level (EFC.refl (base i) a) < level a

end EFC

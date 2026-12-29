import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common

noncomputable section
open scoped Classical
namespace EIC

variable {K G : Type} [Field K] [Monoid G]

/-- A simple reflection representative with nonzero parameter. -/
def nRep (x : L → K → G) (i : Fin 8) (t : K) : G :=
  x (e i) t * x (-e i) t⁻¹ * x (e i) t

def lower (x : L → K → G) : Submonoid G :=
  Submonoid.closure {g : G | ∃ a : L, Rt a ∧ ht a < 0 ∧ ∃ t : K, g = x a t}

def normalizer (x : L → K → G) : Submonoid G :=
  Submonoid.closure {g : G | ∃ i : Fin 8, ∃ t : K, t ≠ 0 ∧ g = nRep x i t}

def rootWords (x : L → K → G) : Submonoid G :=
  Submonoid.closure {g : G | ∃ a : L, Rt a ∧ ∃ t : K, g = x a t}

/-- Root facts used by the word reduction. -/
structure BruhatRoots : Prop where
  simple : ∀ i, Rt (e i)
  neg : ∀ a, Rt a → Rt (-a)
  ht_ne : ∀ a, Rt a → ht a ≠ 0
  reflect : ∀ i a, Rt a → Rt (EIC.refl (e i) a)
  stable : ∀ i a, Rt a → ht a < 0 → a ≠ -e i → ht (EIC.refl (e i) a) < 0
  descend : ∀ a, Rt a → 0 < ht a → ∃ i, ht (EIC.refl (e i) a) < ht a

end EIC

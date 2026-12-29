import Conjectures.FiveFlow.OddnessSixFourProfileScreen

-- Uses the public FiveFlow switching and four-profile results, and the
-- eleven-cut route's four-shore argument (after Mazzuoccolo and Steffen).
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore

def sig (z : Fin 6) (i : Fin 4) : Bool :=
  ![![true,true,true,true], ![false,false,false,false],
    ![true,true,false,false], ![false,false,true,true],
    ![true,false,true,false], ![false,true,false,true]] z i

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

structure Hyp : Prop where
  cubic : ∀ v, Deg t h v = 3
  cyc : ∀ S, HasCycle t h S → HasCycle t h (univ \ S) → 11 ≤ (Cut t h S).card
  can : CanonColor t h c Z

def RC (S : Finset V) := ∀ e, c e = 0 ∨ c e = 3 → (t e ∈ S ↔ h e ∈ S)
def bal (A : Finset V) := ∀ S : Finset V,
  5 * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| ≤ 3 * ((Cut t h S).card : ℤ)

structure Config (m : Fin 6 → V) (s : Fin 4 → Finset V) : Prop where
  inj : Function.Injective m
  onto : ∀ v, v ∈ Z ↔ ∃ z, m z = v
  code : ∀ z i, m z ∈ s i ↔ sig z i = true
  closed : ∀ i, RC t h c (s i)
  size : ∀ i, (Cut t h (s i)).card = 11
  two : ∀ i, ((Cut t h (s i)).filter (fun e => c e = 2)).card = 4

end FourShore

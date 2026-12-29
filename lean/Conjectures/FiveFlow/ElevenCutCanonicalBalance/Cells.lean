import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Cuts
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Signs

-- Four-shore argument from the public FiveFlow eleven-cut route.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

variable (s : C → Finset V)
def side (i : C) (z : M) : Finset V :=
  if sig z i then s i else univ \ s i

def cell (i j : C) (z : M) : Finset V := side s i z ∩ side s j z

def other (i j : C) (z : M) : Finset V := univ \ (side s i z ∪ side s j z)

def wing (i j : C) (z : M) : Finset V := side s j z \ side s i z

def diag (i j : C) (z : M) := bridge t h (cell s i j z) (other s i j z)

lemma side_mem (i : C) (z : M) (v : V) :
    v ∈ side s i z ↔ (v ∈ s i ↔ sig z i = true) := by
  unfold side
  cases sig z i <;> simp

lemma cell_swap (i j : C) (z : M) : cell s i j z = cell s j i z :=
  inter_comm _ _

lemma other_swap (i j : C) (z : M) : other s i j z = other s j i z := by
  unfold other
  rw [union_comm]

end FourShore

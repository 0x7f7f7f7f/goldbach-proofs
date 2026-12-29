import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Generators

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable (K : Type) [Field K]

inductive Piece (d : Bool) : L → V8 K → Prop
  | zero (a : L) : Piece d a 0
  | add {a : L} {v w : V8 K} : Piece d a v → Piece d a w → Piece d a (v+w)
  | smul {a : L} (t : K) {v : V8 K} : Piece d a v → Piece d a (t • v)
  | one (i : I) : Piece d (e i) (SX K d i)
  | grow (i : I) {a : L} {v : V8 K} : Piece d a v → Piece d (e i+a) ⁅SX K d i,v⁆

def oriented (d : Bool) (a : L) := if d then a else -a
def Nonneg (a : L) := ∀ i, 0 ≤ a i
def Positive (a : L) := Nonneg a ∧ a ≠ 0

end ACG

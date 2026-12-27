import Conjectures.OddPerfect.ZelinskyZ12First103.Gen103Data

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Gen.Example103
open Z12Reduce

def Closed (b : Rect) : Prop :=
  ∀ {n y u v : ℕ}, Case param103 n y u v → y < u → u < v → b.Holds y (rad n) → False

def Done (i : ℕ) : Prop := Closed (boxes.getD i ⟨0,0,0,0⟩)

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103

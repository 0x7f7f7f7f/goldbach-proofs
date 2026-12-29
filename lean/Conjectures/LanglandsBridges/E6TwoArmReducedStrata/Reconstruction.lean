import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartDefs
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Encode

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k]

def back (a b s : ℕ) (p : Par k) : Coord k :=
  encode (vtr a (tx (inX a p) (inY a p)))
    (makeW a b (inX a p) (inY a p) (inR a b p) (inZ a b p) (inC a b s p))
    (vtr b (tx (inR a b p) (inZ a b p)))

end ETS

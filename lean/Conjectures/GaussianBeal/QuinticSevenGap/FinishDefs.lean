import Conjectures.GaussianBeal.ResidualNineteen.Base

namespace QSG

/-- Test the shifted coordinate box, then check a quotient by multiplication. -/
def blocked (x y i j : Nat) : Bool :=
  let u := (i : Int) - 13307
  let v := (j : Int) - 13307
  let a := (x : Int)
  let b := (y : Int)
  let n := a * a + b * b
  let s := (a * u + b * v) / n
  let t := (a * v - b * u) / n
  decide (26615 ≤ i ∨ 26615 ≤ j ∨
    u = a * s - b * t ∧ v = a * t + b * s)

end QSG

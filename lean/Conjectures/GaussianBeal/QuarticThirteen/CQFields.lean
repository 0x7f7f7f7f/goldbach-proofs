import Conjectures.GaussianBeal.QuarticThirteen.CQDefs

namespace QuarticOdd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def side (z : G) : Bool := decide (0 < z.re ∨ z.re = 0 ∧ 0 ≤ z.im)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def stride (a : G) : G :=
  if a.re % 2 = 0 ∧ a.im % 2 = 0 then 1 else
  if a.re % 2 = 1 ∧ a.im % 2 = 1 then ⟨1,1⟩ else 2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def orient (a : G) : G := star (a^2 * stride a)

end QuarticOdd

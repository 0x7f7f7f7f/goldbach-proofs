import Conjectures.GaussianBeal.QuarticThirteen.CQDefs

namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Box where
  r : G
  t : ℕ
  y : ℕ
  s : ℕ
  d : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def InBox (p q : G) (w : Box) : Prop :=
  N q ≤ w.y^2 ∧ N ((w.t : G)*p-w.r*q)*w.d^2 ≤ (w.s*w.t)^2

end QuarticOdd

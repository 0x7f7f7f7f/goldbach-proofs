import Conjectures.GaussianBeal.QuarticSeventeen.Defs

namespace GQ17

structure Ray where
  r : G
  s : G

def OnRay (c p q : G) (w : Ray) : Prop :=
  c^8 ∣ p*w.s - q*w.r

structure Box where
  r : G
  t : ℕ
  y : ℕ
  s : ℕ
  d : ℕ

def InBox (p q : G) (w : Box) : Prop :=
  N q ≤ w.y^2 ∧ N ((w.t : G)*p-w.r*q)*w.d^2 ≤ (w.s*w.t)^2

end GQ17

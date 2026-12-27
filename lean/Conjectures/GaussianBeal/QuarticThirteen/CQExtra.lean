import Conjectures.GaussianBeal.QuarticThirteen.CQDefs

namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Cost (A M U C : ℕ) : Prop :=
  ∀ D W : ℕ, C≤D^2 → 8*D≤W^2 →
    D*U+4*C*A+6*D*W*M ≤ 16*D^2*W

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Tight (k0 : ℕ) (c : G) (f : Form) (p q : G) : Prop extends Hit k0 c f p q where
  energy : N (H f p q ^ 3 + (c^k0)^2*c) < 2^202
  fourth : ∃ B : ℕ, N (H f p q ^ 3 + (c^k0)^2*c) = B^4
  slim : N c*N q^4 ≤ 4*131072^8
  cost : Cost (N f.a) (N (M f)) (N (U2 f)) (N c)

end QuarticOdd

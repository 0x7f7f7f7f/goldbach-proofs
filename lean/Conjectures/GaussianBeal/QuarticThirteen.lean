import Conjectures.GaussianBeal.QuarticThirteen.CQEnd

theorem Conjectures.GaussianBeal.QuarticThirteen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 13 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 13) :=
  QuarticOdd.noThirteen QuarticOdd.total

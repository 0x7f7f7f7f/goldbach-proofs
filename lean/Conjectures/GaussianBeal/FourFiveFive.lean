import Conjectures.GaussianBeal.FourFiveFive.QuartJoin

theorem Conjectures.GaussianBeal.FourFiveFive : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 5 ≠ c ^ 5) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc eq
  exact QuartPair.solve (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by decide,by decide,by decide,ab,ac,bc,eq⟩

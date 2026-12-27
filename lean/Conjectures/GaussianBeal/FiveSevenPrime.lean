import Conjectures.GaussianBeal.FiveSevenPrime.SeptJoin

theorem Conjectures.GaussianBeal.FiveSevenPrime : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 7 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ 7 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro pr hr ha hb hc ab ac bc eq
  exact Sept.solve (m:=7) (by decide) hr (by decide) pr (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by decide,by decide,by omega,ab,ac,bc,eq⟩

import Conjectures.GaussianBeal.FiveFivePrime.TwinJoin

theorem Conjectures.GaussianBeal.FiveFivePrime : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 5 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ 5 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro hp hr ha hb hc ab ac bc eq
  exact Twin.solve (a:=a) (b:=b) (c:=c) hp hr
    ⟨ha,hb,hc,by decide,by decide,by omega,ab,ac,bc,eq⟩

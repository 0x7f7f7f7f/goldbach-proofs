import Conjectures.GaussianBeal.FiveLargePair.FiveJoin

theorem Conjectures.GaussianBeal.FiveLargePair : (by
  classical
  exact ∀ q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime q → Nat.Prime r → 11 ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ q ≠ c ^ r) := by
  intro q r a b c
  dsimp only
  intro pq pr hq qr ha hb hc ab ac bc eq
  exact Quint.solve hq (hq.trans qr) pq pr (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by decide,by omega,by omega,ab,ac,bc,eq⟩

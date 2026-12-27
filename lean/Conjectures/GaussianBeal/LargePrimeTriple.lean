import Conjectures.GaussianBeal.LargePrimeTriple.TriJoin

theorem Conjectures.GaussianBeal.LargePrimeTriple : (by
  classical
  exact ∀ p q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime p → Nat.Prime q → Nat.Prime r → 7 ≤ p → p ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ p + b ^ q ≠ c ^ r) := by
  intro p q r a b c
  dsimp only
  intro pp pq pr hp hpq hqr ha hb hc ab ac bc eq
  exact Tri.solve hp hpq hqr pp pq pr (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,eq⟩

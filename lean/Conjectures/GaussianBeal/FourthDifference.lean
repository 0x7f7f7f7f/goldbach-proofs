import Conjectures.GaussianBeal.FourthDifference.DiffJoin

theorem Conjectures.GaussianBeal.FourthDifference : (by
  classical
  exact ∀ p : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime p → 5 ≤ p →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ p + b ^ 4 ≠ c ^ 4) := by
  intro p a b c
  dsimp only
  intro hp hl ha hb hc ab ac bc eq
  exact QuartDiff.solve (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by omega,by decide,by decide,ab,ac,bc,eq⟩ hp hl

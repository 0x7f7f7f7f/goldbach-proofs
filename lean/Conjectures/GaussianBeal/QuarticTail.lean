import Mathlib
import Conjectures.GaussianBeal.QuarticTail.Assemble

theorem Conjectures.GaussianBeal.QuarticTail : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 23 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    r < 194 →
    N b ^ 4 < 2 ^ 202 →
    N c ^ r < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro hr lo ha hb hc _ ac _ hi hB hC
  exact GQTail.Rows.all r hr lo hi a b c ha hb hc ac hB hC


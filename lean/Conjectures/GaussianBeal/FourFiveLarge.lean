import Mathlib
import Conjectures.GaussianBeal.FourFiveLarge.Height
import Conjectures.GaussianBeal.FourFiveLarge.FinishL

theorem Conjectures.GaussianBeal.FourFiveLarge : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 11 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 5 ≠ c ^ r) := by

  intro r a b c
  dsimp only
  intro pr hr ha hb hc ab ac bc he
  obtain ⟨capB, capC⟩ := G45Large.bound (by omega) pr ha hb hc ab ac bc he
  exact G45Large.reject hr pr ha hb hc ab ac bc capB capC he

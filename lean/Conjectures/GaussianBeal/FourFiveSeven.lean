import Mathlib
import Conjectures.GaussianBeal.FourFiveSeven.Height
import Conjectures.GaussianBeal.FourFiveSeven.Finish

theorem Conjectures.GaussianBeal.FourFiveSeven : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 5 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc h
  obtain ⟨u,v⟩ := G45.bound (r := 7) (a := a) (b := b) (c := c)
    (by decide) (by decide) ha hb hc ab ac bc h
  exact G45.reject (r := 7) (a := a) (b := b) (c := c)
    rfl (by decide) ha hb hc ab ac bc u v h


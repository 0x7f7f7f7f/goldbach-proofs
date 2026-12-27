import Mathlib
import Conjectures.GaussianBeal.CubeSevenSeven.Finish

theorem Conjectures.GaussianBeal.CubeSevenSeven : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 7 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc he
  exact G377.solve (a := a) (b := b) (c := c)
    ⟨ha,hb,hc,le_rfl,by decide,by decide,ab,ac,bc,he⟩


import Mathlib
import Conjectures.GaussianBeal.CubeSevenLarge.Finish

theorem Conjectures.GaussianBeal.CubeSevenLarge : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 11 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 7 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro pr hr ha hb hc ab ac bc he
  have s : GaussianBealOdd.Solution a b c 3 7 r :=
    ⟨ha,hb,hc,le_rfl,by omega,by omega,ab,ac,bc,he⟩
  obtain ⟨a',b',c',s',sector⟩ := GCLHeight.sector (by decide) s
  exact GCL.reject hr pr s' sector


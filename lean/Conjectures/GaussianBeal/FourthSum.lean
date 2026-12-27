import Mathlib
import Conjectures.GaussianBeal.FourthSum.Height
import Conjectures.GaussianBeal.FourthSum.Factor
import Conjectures.GaussianBeal.FourthSum.Sieve

theorem Conjectures.GaussianBeal.FourthSum : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 5 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 4 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro rp hr ha hb hc ab ac bc h
  obtain ⟨hA,hB⟩ := FourthSumHeight.bound hr ha hb hc ab ac bc h
  obtain ⟨d,e,hd,he,de,dd,d0,e0⟩ := G4S.factor rp hr hc ab h
  obtain ⟨bd,be⟩ := G4S.bounds (n := 62) hA hB hd he
  exact G4S.sieve rp hr ha hb hd he de dd d0 e0 bd be

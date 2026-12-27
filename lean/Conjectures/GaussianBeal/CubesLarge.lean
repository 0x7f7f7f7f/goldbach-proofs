import Mathlib
import Conjectures.GaussianBeal.CubeLargePair.PairLine
import Conjectures.GaussianBeal.CubesLarge.Factor
import Conjectures.GaussianBeal.CubesLarge.Sieve
import Conjectures.GaussianBeal.CubesLarge.Constants
import Conjectures.GaussianBeal.CubesLarge.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.GaussianBeal.CubesLarge : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 17 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro hr hr17 ha hb hc hab hac hbc h
  obtain ⟨d,e,k,hk,hd,he,hde,hd0,he0,he2,hk3⟩ :=
    CubesLarge.factor hr hr17 ha hb hc hab hac hbc h
  let s : CubesLarge.Data :=
    ⟨a,b,d,e,k,r,hr17,hk,hd,he,hde,hd0,he0,he2,hk3⟩
  have hg := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨bd,be⟩ := s.bounds hg CubesLarge.valid CubesLarge.expense
  exact CubesLarge.sieve hr hr17 ha hb hc hab hac hbc h hk hd he hde hd0 he0 he2 hk3 bd be

import Mathlib
import Conjectures.GaussianBeal.CubeLargePair.PairLine
import Conjectures.GaussianBeal.CubesEleven.Factor
import Conjectures.GaussianBeal.CubesEleven.Sieve
import Conjectures.GaussianBeal.CubesEleven.Constants
import Conjectures.GaussianBeal.CubesEleven.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.GaussianBeal.CubesEleven : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 11) := by
  intro a b c
  dsimp only
  intro ha hb hc hab hac hbc h
  have hr : Nat.Prime 11 := by decide
  obtain ⟨d,e,k,hk,hd,he,hde,hd0,he0,he2,hk3⟩ :=
    CubesEleven.factor hr le_rfl ha hb hc hab hac hbc h
  let s : CubesEleven.Data :=
    ⟨a,b,d,e,k,11,le_rfl,hk,hd,he,hde,hd0,he0,he2,hk3⟩
  have hg := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨bd,be⟩ := s.bounds hg CubesEleven.valid CubesEleven.nine CubesEleven.expense Fiber.expense_six
  exact CubesEleven.sieve ha hb hc hab hac hbc h hk hd he hde hd0 he0 he2 hk3 bd be

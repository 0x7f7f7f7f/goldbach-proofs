import Mathlib
import Conjectures.GaussianBeal.CubesSeven.Line
import Conjectures.GaussianBeal.CubesSeven.Factor
import Conjectures.GaussianBeal.CubesSeven.Sieve
import Conjectures.GaussianBeal.CubesSeven.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.GaussianBeal.CubesSeven : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro ha hb hc hab hac hbc h
  have hr : Nat.Prime 7 := by decide
  obtain ⟨d,e,k,hk,hd,he,hde,hd0,he0,he2,hk3⟩ :=
    CubesSeven.factor hr le_rfl ha hb hc hab hac hbc h
  let s : CubesSeven.Data :=
    ⟨a,b,d,e,k,7,le_rfl,hk,hd,he,hde,hd0,he0,he2,hk3⟩
  have par := CubesSeven.area ha hb hc hab hac hbc h
  obtain ⟨bd,be⟩ := s.bounds par
  exact CubesSeven.sieve ha hb hc hab hac hbc h hk hd he hde hd0 he0 he2 hk3 bd be

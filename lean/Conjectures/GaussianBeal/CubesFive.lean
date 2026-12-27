import Mathlib
import Conjectures.GaussianBeal.CubesFive.Line
import Conjectures.GaussianBeal.CubesFive.Factor
import Conjectures.GaussianBeal.CubesFive.Sieve
import Conjectures.GaussianBeal.CubesFive.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.GaussianBeal.CubesFive : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 5) := by
  intro a b c
  dsimp only
  intro ha hb hc hab hac hbc h
  have hr : Nat.Prime 5 := by decide
  obtain ⟨d,e,k,hk,hd,he,hde,hd0,he0,he2,hk3⟩ :=
    CubesFive.factor hr le_rfl ha hb hc hab hac hbc h
  let s : CubesFive.Data :=
    ⟨a,b,d,e,k,5,le_rfl,hk,hd,he,hde,hd0,he0,he2,hk3⟩
  have par := CubesFive.area ha hb hc hab hac hbc h
  obtain ⟨bd,be⟩ := s.bounds rfl par
  exact s.sieve rfl ha hb bd be

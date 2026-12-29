import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Fixed

/-! Stable subspaces and twisted fixed-vector dimensions in Theorem 37.1 of
Jihao Liu, liuxiv:2612.0205v1. The type V8 comes from the verified
AdjointCyclicCartanGrowth source by @blhqqqqq (Apache 2.0). -/

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

variable {K : Type} [Field K]

def Stable (H : GroupSet K) (P : Submodule K (V8 K)) :=
  ∀ x ∈ P, ∀ a ∈ H, a.1 x ∈ P

def d (H : GroupSet K) (k : ℕ) : ℕ :=
  Module.finrank K (Submodule.span K {x : V8 K | ∀ a ∈ H, (a.2 : K) ^ k • a.1 x = x})

end ABEG

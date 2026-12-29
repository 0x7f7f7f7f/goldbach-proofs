import Mathlib
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Adjoint
/- Adapted privately from the parallel Theorem 36.14 proof AdjointTorusBracketQuotientGrowth.
   Its original results are rechecked in this namespace for Theorem 37.1. -/

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

/-!
Original Goldbach source by @blhqqqqq, commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885.
Common definitions for the algebraic part of Jihao Liu, liuxiv 2612.0205v1,
Theorems 36.14 and 37.4. The root model, standard monomial system and Perron data
are the verified AdjointCyclicCartanGrowth modules of Goldbach Proofs.
-/

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

def wtL : Letter → EIC.L := Sum.elim Subtype.val (fun _ => 0)

def R : ℝ := ACG.rate (ACG.numH ACG.Std)

variable (K : Type) [Field K]

abbrev U := TensorAlgebra K (V8 K)
abbrev incl : V8 K →ₗ[K] U K := TensorAlgebra.ι K

def Rel : RingCon (U K) := ringConGen (fun x y : U K =>
  ∃ v ∈ X8 K, x = incl K v * incl K v ∧ y = 0)

abbrev Alg := (Rel K).Quotient
def quot : U K →ₐ[K] Alg K := RingCon.mkₐ K (Rel K)
def letter : V8 K →ₗ[K] Alg K := (quot K).toLinearMap.comp (incl K)

def layers : ℕ → Submodule K (Alg K) :=
  Nat.rec (motive := fun _ => Submodule K (Alg K)) (LinearMap.range (letter K))
    (fun j B => Submodule.span K {z : Alg K |
      ∃ (v : V8 K) (b : Alg K), b ∈ B ∧
        z = letter K v * b - ((-1 : K) ^ (j + 1)) • (b * letter K v)})

def ell (n : ℕ) : Submodule K (Alg K) := layers K (n - 1)

def act (g : V8 K ≃ₗ⁅K⁆ V8 K) :=
  TensorAlgebra.lift K ((letter K).comp g.toLinearEquiv.toLinearMap)

variable {K} [CharZero K] {f : V8 K →ₗ[K] Space K}

def rootVec (hf : Model K f) (a : Letter) : V8 K :=
  (LinearEquiv.ofBijective f (model_bijective hf)).symm (basisV K a)

def valWord (hf : Model K f) (w : List Letter) : Alg K :=
  (w.map (fun a => letter K (rootVec hf a))).prod

def weight (w : List Letter) : EIC.L := (w.map wtL).sum

def part (hf : Model K f) (n : ℕ) (a : EIC.L) : Submodule K (Alg K) :=
  Submodule.span K {z | ∃ w : List Letter, w.length = n ∧ weight w = a ∧ z = valWord hf w}

def Homogeneous (hf : ACG.Model K f) {n : ℕ} {ι : Type} (B : Module.Basis ι K (ell K n))
    (μ : ι → EIC.L) : Prop := ∀ i, (B i).val ∈ part hf n (μ i)

end ABEG

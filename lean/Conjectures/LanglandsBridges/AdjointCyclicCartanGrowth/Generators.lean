import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.EicJacobi
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.EicElementary

noncomputable section
open scoped Classical
open EIC
namespace ACG

def num : Equiv.Perm I := Equiv.swap 0 3

variable (K : Type) [Field K]

def serreGen (g : CartanMatrix.Generators I) : V8 K :=
  LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal K (CartanMatrix.E 8))
    (FreeLieAlgebra.of K g)

def se (i : I) := serreGen K (.E (num i))
def sf (i : I) := serreGen K (.F (num i))
def sh (i : I) := serreGen K (.H (num i))

def SX (d : Bool) (i : I) : V8 K := if d then se K i else sf K i
def eps (d : Bool) : ℤ := if d then 1 else -1

def Model (f : V8 K →ₗ[K] Space K) : Prop :=
  (∀ i, f (se K i) = rv K (e i)) ∧
  (∀ i, f (sf K i) = -rv K (-e i)) ∧
  (∀ i, f (sh K i) = cor K (e i)) ∧
  ∀ u v, f (⁅u,v⁆) = EIC.ad (f u) (f v)

def Cone : Set (Space K) :=
  {x | x ≠ 0 ∧ ∀ y : Space K, ∃ t : K, EIC.ad x (EIC.ad x y) = t • x}

end ACG

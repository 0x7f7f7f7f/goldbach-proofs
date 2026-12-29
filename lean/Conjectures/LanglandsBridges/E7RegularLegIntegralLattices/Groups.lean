import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Disc
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Elementary
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Data
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Bounds

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [Field K]

def rep (a : L) (z : K) : Op K := x a z * x (-a) z⁻¹ * x a z
def words (K : Type) [Field K] (P : L → Prop) : Submonoid (Op K) :=
  Submonoid.closure {g | ∃ a, P a ∧ ∃ z : K, g = x a z}

def Upper (K : Type) [Field K] := words K (fun a => Rt a ∧ 0 < ht a)
def Outer (K : Type) [Field K] := words K out
def Levi (K : Type) [Field K] := words K levi

def radOp (n : Space K) : Op K :=
  1 - ad n + (2 : K)⁻¹ • (ad n * ad n)

def central (S : Finset L) {k : Type} [Field k] (c : O k) (n : L → F k) :=
  (∀ a, a ∉ S → n a = 0) ∧ radOp (rad S n) (psi c) = psi c
def normal (S : Finset L) {k : Type} [Field k] (d : ℕ) (n : L → F k) : Op (F k) :=
  dil k (mu d) * radOp (rad S n)

def deg (a : L) : ℤ := if ht a < 0 then 0 else 1
def iwStep (a : L) (m : ℤ) : Prop :=
  (∃ i : Fin 6, a = -e i.castSucc ∧ m = 0) ∨ (a = beta ∧ m = 1)

def iwGen (k : Type) [Field k] : Set (Op (F k)) :=
  {g | (∃ a, levi a ∧ ∃ z : F k, Level (deg a) z ∧ g = x a z) ∨
    (∃ a : L, ∃ z : F k, Exact 0 z ∧ g = tor a z)}

def iw (k : Type) [Field k] := Submonoid.closure (iwGen k)
def Split (k : Type) [Field k] (U : Submonoid (Op (F k))) (g : Op (F k)) : Prop :=
  ∃ (p : Op (F k)) (m : L) (u : Op (F k)), Compact p ∧ u ∈ U ∧ g = p * dil k m * u

end ERL

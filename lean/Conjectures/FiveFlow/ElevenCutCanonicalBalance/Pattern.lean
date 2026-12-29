import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Defs

-- Mark signatures and tests from the public eleven-cut route.
namespace FourShore
open Finset

abbrev C := Fin 4
abbrev M := Fin 6

def group (i j : C) (z : M) : Finset M :=
  univ.filter (fun w => sig w i = sig z i ∧ sig w j = sig z j)
def anti (i j : C) (z : M) : Finset M :=
  univ.filter (fun w => sig w i ≠ sig z i ∧ sig w j ≠ sig z j)
def left (i j : C) (z : M) : Finset M :=
  univ.filter (fun w => sig w i ≠ sig z i ∧ sig w j = sig z j)
def elig (D : C → Finset M) (i j : C) (p : Finset M) : Prop :=
  p ⊆ D i ∪ D j
def safe (D : C → Finset M) (i j : C) (z : M) : Prop :=
  ¬ elig D i j (left i j z) ∨ ¬ (group i j z ⊆ D j)
def good (D : C → Finset M) (i j : C) (z : M) : Prop :=
  safe D i j z ∧ safe D j i z
def rate (i j : C) (z : M) : ℕ :=
  if (group i j z).card = 2 then 0 else 1
def guardPair (D : C → Finset M) (f : C → C → M) (i j : C) (z : M) : Prop :=
  ((group i j z).card = 2 ∧ good D i j (f i j)) ∨
  ((group i j z).card = 1 ∧ ¬ elig D i j (anti i j (f i j)))

structure Choice (D : C → Finset M) (f : C → C → M) : Prop where
  symm : ∀ i j, f i j = f j i
  double : ∀ i j, i ≠ j → (group i j (f i j)).card = 2
  valid : ∀ i j, i ≠ j → elig D i j (group i j (f i j))

end FourShore

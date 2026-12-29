import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common

noncomputable section
open scoped Classical
open Polynomial Matrix
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)

def combo {S : Type} [CommRing S] (x : Fin n → S) :=
  ∑ i, x i • gen a S p i

def br (i j l : Fin n) : ℤ :=
  if a l = a i + a j then
    let b := ((Finset.range 3).filter (fun m => isRoot a (a j - (m + 1) • a i))).card
    (if B p (a i) (a j) % 2 = 0 then 1 else -1) * (b + 1 : ℕ)
  else 0

def Regular (S : Type) [CommRing S] : Prop :=
  ∀ i, p + 1 ≤ wt a i →
  (step a p i (X : Polynomial S)).map derivative =
    (gen a S p i).map C * step a p i X

def Raise (S : Type) [CommRing S] : Prop :=
  ∀ i j, p + 1 ≤ wt a j → ∀ t : S,
    step a p i t * gen a S p j =
      (gen a S p j + t • combo a p (fun l => (br a p i j l : S))) * step a p i t

def Supported {S : Type} [Zero S] (d : ℕ) (x : Fin n → S) :=
  ∀ i, wt a i ≠ d → x i = 0

def RankOK (k : Type) [Field k] (q : Fin n) : Prop :=
  ∀ x : Fin n → k, x q = 0 → (∀ j, ∑ i, tangent a k p i j * x i = 0) → x = 0

def TopOK (k : Type) [Field k] : Prop :=
  ∃ x : Fin n → k, (∀ j, ow a j < p * (p + 1) → phi a p x j = 0) ∧
    ∃ j, phi a p x j ≠ 0

end ECO

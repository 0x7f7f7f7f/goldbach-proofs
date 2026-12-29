import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Data

noncomputable section
open scoped Classical
open Polynomial Matrix
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)
variable {S : Type} [CommRing S]

def move (i : Fin n) (t : S) (v : Fin n → S) (l : Fin n) :=
  v l + t * ∑ j, v j * (br a p i j l : S)

def speed (x v : Fin n → S) : List (Fin n) → Fin n → S
  | [] => 0
  | i :: L => Pi.single i (v i) + move a p i (x i) (speed x v L)

def order (n : ℕ) := List.ofFn (id : Fin n → Fin n)

def Tall (v : Fin n → S) := ∀ i, wt a i < p + 1 → v i = 0

def Fill {I S : Type} [AddCommGroup S] (w : I → ℕ) (f : (I → S) → I → S) : Prop :=
  ∀ (x y : I → S) (i : I), (∀ j, w j < w i → x j = y j) → f x i - x i = f y i - y i

def arc (c : Fin n → S) (i : Fin n) : Polynomial S :=
  if p + 1 ∣ wt a i then C (c i) * X ^ (wt a i / (p+1)) else 0

def vel (c : Fin n → S) (i : Fin n) : Polynomial S :=
  derivative (arc a p c i)

def cvs (c : Fin n → S) (i : Fin n) : S :=
  if p + 1 ∣ wt a i then c i else 0
def dvs (c : Fin n → S) (i : Fin n) : S :=
  ((wt a i / (p+1) : ℕ) : S) * cvs a p c i

end ECO

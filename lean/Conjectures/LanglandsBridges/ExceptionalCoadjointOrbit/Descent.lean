import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Chart

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J k S : Type} [Field k] [CommRing S] [DecidableEq I]
def zap (q : I) (x : I → S) (i : I) := if i = q then 0 else x i
def line (q : I) (t : S) (i : I) := if i = q then t else 0
def power (p : ℕ) (q : I) (x : I → S) (i : I) := if i = q then x i ^ p else x i

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (q : Fin n)

def newwt (i : Fin n) := if i = q then p * (p+1) else wt a i

def Exc (F : Slot r n → MvPolynomial (Fin n) k) (j : Slot r n) : k :=
  if ow a j = p * (p+1) then ev F (line q 1) j else 0

def Descent (F : Slot r n → MvPolynomial (Fin n) k) : Prop :=
  ∀ (x : Fin n → k) (j : Slot r n),
    ev F x j = ev F (zap q x) j + Exc a p q F j * x q ^ p

def emb (F : Slot r n → MvPolynomial (Fin n) k) (j : Slot r n) : MvPolynomial (Fin n) k :=
  aeval (zap q (fun i => (X i : MvPolynomial (Fin n) k))) (F j) + C (Exc a p q F j) * X q

def Kernel (k : Type) [Field k] (D : Fin n → MvPolynomial (Fin n) k) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra k T], ∀ x : Fin n → T,
    ((∀ j, evA (pol a p k) x j = 0) ↔
      ∃! z : T, z ^ p = 0 ∧ evA D (line q z) = x)

def Additive (k : Type) [Field k] (D : Fin n → MvPolynomial (Fin n) k) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra k T], ∀ z t : T, z ^ p = 0 → t ^ p = 0 →
    word a p (evA D (line q (z+t))) = word a p (evA D (line q z)) * word a p (evA D (line q t))

def ODE (k : Type) [Field k] (D : Fin n → MvPolynomial (Fin n) k)
    (N : Matrix (Slot r n) (Slot r n) k) : Prop :=
  ∀ (x : Fin n → k) (l j : Slot r n),
    eval x (pderiv q (aeval D (mat a p k l j))) = (N * word a p (ev D x)) l j

end ECO

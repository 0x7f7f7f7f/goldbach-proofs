import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Flow

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J k S : Type} [Field k] [CommRing S] [Algebra k S]

def ev (f : J → MvPolynomial I k) (x : I → k) (j : J) := eval x (f j)
def evA (f : J → MvPolynomial I k) (x : I → S) (j : J) :=
  eval₂Hom (algebraMap k S) x (f j)

def sc (w : I → ℕ) (s : k) (x : I → k) (i : I) := s ^ w i * x i
def dif (x v : I → k) (f : MvPolynomial I k) :=
  Polynomial.eval 0 (Polynomial.derivative
    (aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)) f))

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)

def pol (k : Type) [Field k] : Slot r n → MvPolynomial (Fin n) k :=
  phi a p (fun i => X i)
def mat (k : Type) [Field k] := word a p (fun i => (X i : MvPolynomial (Fin n) k))

def Project (q : Fin n) (P : Fin n → Slot r n → k) : Prop :=
  (∀ i j, wt a i ≠ ow a j → P i j = 0) ∧
  (∀ x : Fin n → k, x q = 0 → ∀ i, i ≠ q →
    ∑ j, P i j * (∑ l, tangent a k p l j * x l) = x i)

def chart (q : Fin n) (P : Fin n → Slot r n → k) (i : Fin n) : MvPolynomial (Fin n) k :=
  if i = q then X q else ∑ j, C (P i j) * pol a p k j

def rwgt (q : Fin n) (i : Fin n) := 2 * wt a i + (if i = q then 0 else 1)

def Joint (q : Fin n) (b : Fin n → k) : Prop :=
  wt a q = p+1 ∧ Supported a (p+1) b ∧ b q = 1 ∧
    Matrix.vecMul (xi a k) (combo a p b) = 0

def compP (f : J → MvPolynomial I k) (D : I → MvPolynomial I k)
    (j : J) : MvPolynomial I k := aeval D (f j)
def Inv (C D : I → MvPolynomial I k) : Prop :=
  ∀ x, ev C (ev D x) = x ∧ ev D (ev C x) = x

end ECO

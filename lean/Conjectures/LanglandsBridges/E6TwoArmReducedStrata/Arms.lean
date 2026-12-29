import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

abbrev Vec (k : Type) [Field k] := Fin 8 → Pol k

variable {k : Type} [Field k]

def divs (a : ℕ) (x : Vec k) : Prop := ∀ i, X ^ a ∣ x i
def vcong (a : ℕ) (x y : Vec k) : Prop := ∀ i, Cong a (x i) (y i)
def vtr (a : ℕ) (x : Vec k) : Vec k := fun i => trunc a (x i)
def vshift (a : ℕ) (x : Vec k) : Vec k := fun i => shift a (x i)
def vs (a : ℕ) (x : Vec k) : Vec k := fun i => X^a * x i
def vsmall (a : ℕ) (x : Vec k) : Prop := ∀ i, Small a (x i)
def valid (a : ℕ) (x : Vec k) : Prop := vsmall a x ∧ divs 1 x
def vreg {I : Type} (S : Set (I → k)) (g : (I → k) → Vec k) : Prop :=
  ∀ i, Preg S (fun y => g y i)

def coX (len : D → ℕ) (f : Coord k) : Vec k := fun i => jet len f (xR i)
def coW (len : D → ℕ) (f : Coord k) : Vec k := fun i => jet len f (wR i)
def coZ (len : D → ℕ) (f : Coord k) : Vec k := fun i => jet len f (zR i)

def sw (w : Vec k) : Vec k := ![w 0, w 1, w 2, w 4, w 3, w 5, w 6, w 7]

def br (x z : Vec k) : Vec k :=
  ![x 0*z 3 + x 1*z 2 + x 2*z 1 + x 3*z 0,
    x 0*z 5 + x 1*z 4 + x 4*z 1 + x 5*z 0,
    x 0*z 6 + x 2*z 4 + x 4*z 2 + x 6*z 0,
    x 0*z 7 + x 3*z 4 + x 5*z 2 + x 6*z 1,
    x 1*z 6 + x 2*z 5 + x 4*z 3 + x 7*z 0,
    x 1*z 7 + x 3*z 5 + x 5*z 3 + x 7*z 1,
    x 2*z 7 + x 3*z 6 + x 6*z 3 + x 7*z 2,
    x 4*z 7 + x 5*z 6 + x 6*z 5 + x 7*z 4]

def arm (x w : Vec k) : Vec k :=
  ![x 0^2 + x 1, x 0*x 1 + x 2, x 0*x 2 + x 3 + x 4,
    w 0 + x 0*x 3 + x 5, x 0*x 4 + x 5, w 1 + x 0*x 5 + x 6,
    X*x 0 + w 2 + x 0*x 6 + x 7, X*x 1 + w 4 + x 1*x 6 + x 2*x 5 + x 3*x 4]

def middle (x w : Vec k) : Vec k :=
  ![w 0*x 0 + w 1, w 1*x 0 + w 2, w 2*x 0 + w 3 + w 4,
    w 3*x 0 + w 5, w 0*x 4 + w 1*x 2 + w 2*x 1 + w 5,
    w 0*x 5 + w 1*x 3 + w 3*x 1 + w 6,
    X*w 0 + w 0*x 6 + w 2*x 3 + w 3*x 2 + w 7, X*w 1 + w 1*x 6 + w 2*x 5 + w 3*x 4]

def other (x w z : Vec k) : Vec k := sw (w + br x z)
def joint (x w z : Vec k) : Vec k := middle x w + br (arm x w) z
def good (a b : ℕ) (x w z : Vec k) : Prop :=
  divs a (arm x w) ∧ divs (a+b) (joint x w z) ∧ divs b (arm z (other x w z))

def tx (u y : Pol k) : Vec k :=
  ![u, u^2, u^3, u^4 + y, y, u*y, u^6 + u^2*y, X*u + u^3*y]
def tw (u y : Pol k) : Vec k :=
  ![u^5, u^6, u^7, X*u^2 + u^4*y + y^2, X*u^2 + u^8 + u^4*y + y^2,
    X*u^3 + u^5*y + u*y^2, X*u^4 + u^10 + u^6*y + u^2*y^2, u^7*y + u^3*y^2]

def ordOk (n : ℕ) (u y : Pol k) : Prop :=
  X ^ (max 1 ((n+1)/3)) ∣ u ∧ X ^ (max 1 ((n+2)/3)) ∣ y
def compat (b : ℕ) (u y v z : Pol k) : Prop :=
  vcong b (other (tx u y) (tw u y) (tx v z)) (tw v z)
def numer (u y : Pol k) : Pol k :=
  mix y u ^ 3 + (expand k 2 u)^4 * mix y u ^ 2 + (expand k 2 u)^12
def eqn (a b : ℕ) (u y v z h : Pol k) : Prop :=
  Cong (2*(a+b)) (X^(2*a) * ((mix y u + mix z v) * h)) (numer u y)

def coordC (a b : ℕ) (u y v z : Pol k) (w : Vec k) : Vec k :=
  vtr b (vshift a (w + br (vtr a (tx u y) - tx u y) (vtr b (tx v z)) - tw u y))

def makeW (a b : ℕ) (u y v z : Pol k) (c : Vec k) : Vec k :=
  vtr (a+b) (tw u y + vs a c + br (tx u y - vtr a (tx u y)) (vtr b (tx v z)))

def pivot (u y v z p q : Pol k) : Vec k :=
  let c₀ := p
  let c₁ := (u+v)*c₀
  let c₂ := (u+v)*c₁
  let c₃ := q
  let c₄ := (u+v)*c₂ + c₃
  let c₅ := z*c₀ + u*c₃ + v^3*c₁ + v^2*c₂
  let c₆ := (z*v+u*y)*c₀ + (z+u^4+v^4+y)*c₁ + u^2*c₃ + v^2*c₄
  let c₇ := (z*v^2+X+u^6+u^2*y+v^6)*c₀ + (z+u^4+v^4+y)*c₂ + u^3*c₃ + v^3*c₄
  ![c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇]

def lead (N s : ℕ) (p : Pol k) : Prop := X^s ∣ p ∧ (s < N → p.coeff s ≠ 0)

end ETS

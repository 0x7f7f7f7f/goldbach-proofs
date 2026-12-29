import Mathlib

noncomputable section
open scoped Classical
namespace ETS

abbrev D := Fin 6 → ℤ
abbrev J := D × ℕ
abbrev Y := Fin 3 × ℕ
abbrev Pol (k : Type) [Field k] := Polynomial k
abbrev Rws (k : Type) [Field k] := (D → Pol k) × (Fin 6 → Pol k)
abbrev Coord (k : Type) := J → k
abbrev Par (k : Type) := Y → k

def pair (r : D) : D :=
  ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
    2 * r 2 - r 0 - r 3, 2 * r 3 - r 2, 2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]

def rt (r : D) : Prop := (∑ i, r i * pair r i) = 2
def flip (r : D) : D := ![r 0, r 1, r 4, r 5, r 2, r 3]

def xR : Fin 8 → D :=
  ![![0,0,0,1,0,0], ![0,0,1,1,0,0], ![1,0,1,1,0,0], ![1,0,1,1,1,0],
    ![1,1,1,1,0,0], ![1,1,1,1,1,0], ![2,1,1,1,1,0], ![2,1,2,1,1,0]]

def wR : Fin 8 → D :=
  ![![1,0,1,1,1,1], ![1,1,1,1,1,1], ![2,1,1,1,1,1], ![2,1,1,1,2,1],
    ![2,1,2,1,1,1], ![2,1,2,1,2,1], ![3,1,2,1,2,1], ![3,2,2,1,2,1]]

def zR (i : Fin 8) := flip (xR i)
def xs : List D := [xR 0,xR 1,xR 2,xR 3,xR 4,xR 5,xR 6,xR 7]
def ws : List D := [wR 0,wR 1,wR 2,wR 3,wR 4,wR 5,wR 6,wR 7]
def zs : List D := xs.map flip
def core : List D :=
  [![0,0,0,0,1,0], ![0,0,1,0,0,0], ![0,1,0,0,0,0], ![1,0,0,0,0,0],
   ![1,0,0,0,1,0], ![1,0,1,0,0,0], ![1,1,0,0,0,0], ![1,0,1,0,1,0],
   ![1,1,0,0,1,0], ![1,1,1,0,0,0], ![1,1,1,0,1,0], ![2,1,1,0,1,0]]
def roots : List D := xs ++ ws ++ zs ++ core
def short (a b : ℕ) (r : D) := a * (r 3).toNat + b * (r 5).toNat
def full (a b : ℕ) (τ : Fin 6 → ℕ) (r : D) :=
  short a b r + ∑ i, τ i * (r i).toNat

variable {k : Type} [Field k]

def init (k : Type) [Field k] : Rws k :=
  (fun r => if ∃ i : Fin 6, r = (fun j => if j = i then -1 else 0) then 1
      else if r = ![2,1,1,0,1,0] then Polynomial.X else 0, 0)

def pack (n : ℕ) (v : ℕ → k) : Pol k :=
  ∑ j ∈ Finset.range n, Polynomial.C (v j) * Polynomial.X ^ j

def jet (len : D → ℕ) (x : Coord k) (r : D) := pack (len r) (fun j => x (r,j))

def applyOne (z : Pol k) (f : Rws k) (r : D) : Rws k :=
  (fun s => f.1 s + (if rt (s-r) then z * f.1 (s-r) else 0) +
    (if s = r then z * (∑ i, (pair r i : Pol k) * f.2 i) +
      z ^ 2 * f.1 (-r) else 0),
    fun i => f.2 i + (r i : Pol k) * z * f.1 (-r))

def act (len : D → ℕ) (x : Coord k) (f : Rws k) (r : D) : Rws k :=
  applyOne (jet len x r) f r

def supp (len : D → ℕ) (x : Coord k) : Prop :=
  ∀ r j, x (r,j) ≠ 0 → r ∈ roots ∧ 0 < j ∧ j < len r

def locus (len : D → ℕ) : Set (Coord k) := {x |
  supp len x ∧ ∀ r ∈ roots, Polynomial.X ^ len r ∣ (roots.foldl (act len x) (init k)).1 r}

def corr (a b : ℕ) (τ : Fin 6 → ℕ) (x : Coord k) (r : D) : Pol k :=
  ∑ p ∈ xs.toFinset, ∑ q ∈ zs.toFinset,
    if r ∈ ws ∧ p + q = r then
      (jet (full a b τ) x p - jet (short a b) x p) * jet (short a b) x q else 0

def proj (a b : ℕ) (τ : Fin 6 → ℕ) (x : Coord k) (ri : J) :=
  if ri.2 < short a b ri.1 then x ri + (corr a b τ x ri.1).coeff ri.2 else 0

def read (x : Coord k) (y u : D) (j : ℕ) :=
  x ((if j % 2 = 0 then y else u), j / 2)

def U (x : Coord k) := read x (xR 4) (xR 0)
def V (x : Coord k) := read x (zR 4) (zR 0)
def P (b : ℕ) (x : Coord k) (j : ℕ) := if j < 2*b then U x j + V x j else 0
def lo (b : ℕ) : ℕ := if b = 0 then 0 else max 2 b
def cut (a b s : ℕ) :=
  if b = 0 then min (2*a) (max 2 ((2*a+2)/3)) else (2*a+s+2)/3

def stratum (a b s : ℕ) : Set (Coord k) := {x |
  x ∈ locus (short a b) ∧ (∀ i < s, P b x i = 0) ∧ (s < 2*b → P b x s ≠ 0)}
def target (a b s : ℕ) : Set (Par k) := {y |
  (∀ i, y (0,i) ≠ 0 → cut a b s ≤ i ∧ i < 2*a) ∧
  (∀ i, y (1,i) ≠ 0 → s ≤ i ∧ i < 2*b) ∧
  (s < 2*b → y (1,s) ≠ 0) ∧ (∀ i, y (2,i) ≠ 0 → i < s)}

def dim {I : Type} (S : Set (I → k)) :=
  ringKrullDim (MvPolynomial I k ⧸ MvPolynomial.vanishingIdeal k S)

def reg {I : Type} (S : Set (I → k)) (f : (I → k) → k) : Prop :=
  ∃ p q : MvPolynomial I k, ∀ x ∈ S, MvPolynomial.eval x q ≠ 0 ∧
    f x = MvPolynomial.eval x p / MvPolynomial.eval x q

def regular {I L : Type} (S : Set (I → k)) (f : (I → k) → L → k) : Prop :=
  ∀ j, reg S (fun x => f x j)

def polynomial {I L : Type} (S : Set (I → k)) (f : (I → k) → L → k) : Prop :=
  ∀ j, ∃ p : MvPolynomial I k, ∀ x ∈ S, f x j = MvPolynomial.eval x p

def bounded {I : Type} (S : Set (I → k)) : Prop :=
  ∃ F : Finset I, ∀ x ∈ S, ∀ j, x j ≠ 0 → j ∈ F

def trunc (n : ℕ) (p : Pol k) := pack n p.coeff
def shift (n : ℕ) (p : Pol k) : Pol k := p /ₘ (Polynomial.X ^ n)
def mix (y u : Pol k) : Pol k := Polynomial.expand k 2 y + Polynomial.X * Polynomial.expand k 2 u
def Cong (n : ℕ) (p q : Pol k) : Prop := Polynomial.X ^ n ∣ p - q
def Small (n : ℕ) (p : Pol k) : Prop := ∀ i, n ≤ i → p.coeff i = 0
def Preg {I : Type} (S : Set (I → k)) (f : (I → k) → Pol k) : Prop :=
  ∀ i, reg S (fun x => (f x).coeff i)

end ETS

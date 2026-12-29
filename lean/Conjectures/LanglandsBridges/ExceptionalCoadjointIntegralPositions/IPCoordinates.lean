import Mathlib

/-! Root coordinates, lattice and box data of the frozen assertion. -/

noncomputable section
open scoped Classical
namespace IP

abbrev N := Fin 8
abbrev D := N → ℤ
abbrev V := N → ℕ
def rootsys (n : ℕ) : Finset N := Finset.univ.filter (fun i => i.val < n)
def J0 : Finset N := {0,1,2,4}
def S0 : Finset N := {1,4,6}
def F0 : Finset N := {0,1,2,4,5,6}
def L0 : Finset N := insert 3 F0
def Q0 : Finset N := insert 7 F0
def allowed (n : ℕ) (adj : Bool) (I : Finset N) : Prop :=
  I = ∅ ∨ I = J0 ∨
    (n = 7 ∧ (I = F0 ∨ I = L0 ∨ (adj = false ∧ (I = S0 ∨ I = S0 ∪ J0)))) ∨
    (n = 8 ∧ (I = F0 ∨ I = Q0 ∨ I = L0 ∨ I = rootsys n))
def J (n : ℕ) (I : Finset N) : Finset N := rootsys n \ I
def H (n : ℕ) : ℕ := if n = 6 then 12 else if n = 7 then 18 else 30
def e (i : N) : D := fun j => if i = j then 1 else 0
def vec (a : ℕ) : D := fun i => Int.ofNat (a / 10 ^ (7-i.val) % 10)
def C (r : D) : D :=
  ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
    2*r 4-r 0-r 5, 2*r 5-r 4-r 6, 2*r 6-r 5-r 7, 2*r 7-r 6]
def supp (n : ℕ) (r : D) : Prop := ∀ i, i ∉ rootsys n → r i = 0
def pos (n : ℕ) (r : D) : Prop :=
  supp n r ∧ (∀ i, 0 ≤ r i) ∧ (∑ i, r i * C r i) = 2
def inside (n : ℕ) (I : Finset N) (r : D) : Prop := ∀ i ∈ J n I, r i = 0
def top (n : ℕ) (I : Finset N) (r : D) : Prop :=
  pos n r ∧ inside n I r ∧ ∀ s, pos n s → inside n I s → r ≤ s → s = r
def grade (d : V) (r : D) : ℕ := ∑ i, d i * (r i).toNat
def valid (n : ℕ) (d : V) : Prop := ∀ i, i ∉ rootsys n → d i = 0
def small (n : ℕ) (I : Finset N) (d : V) : Prop := ∀ r, top n I r → grade d r ≤ 1
def lat (n : ℕ) (adj : Bool) (x : D) : Prop := adj = true ∨
  ∃ y : D, supp n y ∧ ∀ i ∈ rootsys n, C y i = x i
def cast (d : V) : D := fun i => (d i : ℤ)
def box (n : ℕ) (adj : Bool) (F : V → Prop) (m : ℕ) : ℕ :=
  Nat.card {x : N → Fin (m+1) //
    let d : V := fun i => (x i).val
    valid n d ∧ lat n adj (cast d) ∧ F d}
def num (n : ℕ) (adj : Bool) (I : Finset N) : ℕ :=
  Nat.card {x : N → Fin 2 //
    let d : V := fun i => (x i).val
    (∀ i, i ∉ I → d i = 0) ∧ small n I d ∧
    ∃ y : D, supp n y ∧ lat n adj y ∧ ∀ i ∈ I, y i = cast d i}
def idx (n : ℕ) (adj : Bool) (I : Finset N) : ℕ :=
  if ∀ j ∈ J n I, lat n adj (e j) then 1 else if n = 6 then 3 else 2
def targets (n : ℕ) : List ℕ :=
  if n = 6 then [21101000, 11101100, 11111000]
  else if n = 7 then [21102210, 21112110, 21211110] else [42323210, 42313211]
end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

abbrev R (k : Type) := PowerSeries k
abbrev Rows (k : Type) := (D → R k) × (N → R k)
abbrev Word (k : Type) := List (D × R k)

def init (n : ℕ) (s : D) : R k := if ∃ i ∈ rootsys n, s = -e i then 1 else 0

def act (n : ℕ) (f : Rows k) (g : D × R k) : Rows k :=
  let r := g.1
  let z := g.2
  (fun s => f.1 s +
    (if pos n (s-r) ∨ pos n (r-s) then z * f.1 (s-r) else 0) +
    (if s = r then z * (∑ i, (r i : R k) * f.2 i) + z ^ 2 * f.1 (-r) else 0),
   fun i => f.2 i + (C r i : R k) * z * f.1 (-r))

def good (n : ℕ) (w : Word k) : Prop := ∀ g ∈ w, pos n g.1 ∧ PowerSeries.X ∣ g.2

def feasible (n : ℕ) (A : Rows k) (d : V) : Prop :=
  ∃ w : Word k, good n w ∧ ∀ r, pos n r →
    PowerSeries.X ^ grade d r ∣ (w.foldl (act n) A).1 r

structure Start (n : ℕ) (I : Finset N) (A : Rows k) : Prop where
  red : ∀ s, pos n s ∨ pos n (-s) → PowerSeries.X ∣ A.1 s - init n s
  tor : ∀ i ∈ rootsys n, PowerSeries.X ∣ A.2 i
  out : ∀ s, pos n s → ¬ inside n I s → A.1 s = 0
  lead : ∀ s, top n I s → PowerSeries.coeff 1 (A.1 s) ≠ 0

def slice (n : ℕ) (A : Rows k) : Prop :=
  (∀ i ∈ rootsys n, A.2 i = 0) ∧ ∃ c b : R k, PowerSeries.X ∣ c ∧ PowerSeries.X ∣ b ∧
    ∀ r, pos n r ∨ pos n (-r) → A.1 r = init n r +
      (if r = vec 21101000 then c else 0) + (if r = vec 21102210 then b else 0)

def spread (p : ℕ) (hp : p ≠ 0) (A : Rows k) : Rows k :=
  (fun r => PowerSeries.expand p hp (A.1 r), fun i => PowerSeries.expand p hp (A.2 i))

structure Adapted (n : ℕ) (I : Finset N) (A : Rows k) (p : ℕ) (hp : p ≠ 0)
    (v : Word k) : Prop where
  ok : good n v
  unique : (v.map Prod.fst).Nodup
  levi : ∀ g ∈ v, inside n I g.1
  active : ∀ i ∈ I, ∃ g ∈ v, g.1 i ≠ 0 ∧ ¬ PowerSeries.X ^ p ∣ g.2
  pos_zero : ∀ r, pos n r → (v.foldl (act n) (spread p hp A)).1 r = 0
  tor_zero : ∀ i ∈ rootsys n, (v.foldl (act n) (spread p hp A)).2 i = 0

end IP
end

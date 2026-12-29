import Conjectures.TriangleLogSaving.Rq10.PageCore

/- SPDX-License-Identifier: Apache-2.0
   The static part of the incidence matrix, the domains and the propagation
   rules are those of congge114's Rq10. Here each trial only adds data for
   the rows changed by its transposition. Missing rows are deliberately
   ignored in the negative certificates. -/
noncomputable section
open RQTenRefine RQTenData
namespace RT6

structure Patch where
  ranks : ℕ
  slots : ℕ
  data : DB

def move (p : Patch) (v : ℕ) : ℕ :=
  if v < 171 then (p.ranks >>> (8 * v)) % 256 else v

def slot (p : Patch) (j : ℕ) : ℕ := (p.slots >>> (40 * j)) % (1 <<< 40)
def index (u : ℕ) := u % 128
def extra (u : ℕ) := (u / 128) % 2 == 1
def zone (u : ℕ) := ((1 <<< (u >>> 24)) - 1) <<< ((u >>> 8) % 65536)

def localBits (p : Patch) (a : ℕ) :=
  let z := p.data.get (xindex.get a)
  if z == 0 then 0 else
    let len := (z >>> 16) % 65536
    let lo := (z >>> 32) % 1024
    ((z >>> (42 + (a-lo)*len)) % (1 <<< len)) <<< (z % 65536)

def merge (p : Patch) (xs : List ℕ) : ℕ :=
  xs.foldr (fun a m => localBits p a ||| m) 0

def separate (p : Patch) : List ℕ → Bool
  | [] => true
  | a :: xs => (localBits p a &&& merge p xs == 0) && separate p xs

def partition (p : Patch) : Bool :=
  (List.range 91).all fun x => separate p (xlist x)

def support (p : Patch) (u : ℕ) : Bool :=
  (List.range 91).all fun x =>
    (scope (index u)).contains x || (zone u &&& merge p (xlist x) == 0)

def joinBits (m n : ℕ) : ℕ := m ||| (n <<< 45056)
def lit (p : Patch) (a : ℕ) := joinBits (atoms.get a) (localBits p a)
def xpool (p : Patch) (x : ℕ) := joinBits (xgroup.get x) (merge p (xlist x))
def ypool (p : Patch) (y : ℕ) := joinBits (ygroup.get y) (merge p (ylist y))

def req (u : ℕ) : ℕ :=
  if extra u then zone u <<< 45056 else rows.get (index u)
def rowMask (p : Patch) (j : ℕ) :=
  if j < 60 ∧ index (slot p j) < 73 then req (slot p j) else 0

def board (p : Patch) : Bank :=
  let xm := fun a => xpool p (xindex.get (a % 971))
  let ym := fun a => ypool p (yindex.get (a % 971))
  let row := rowMask p
  ⟨fun a => lit p (a % 971),xm,ym,row,
    fun g => if g < 1024 then base &&& xm g
      else if g < 2048 then base &&& ym (g-1024)
      else if g-2048 < 60 ∧ index (slot p (g-2048)) < 73 then row (g-2048)
      else base &&& xm 0⟩

def cardAt (p : Patch) (i j k x a : ℕ) : Ticket :=
  ⟨a,yindex.get a,RQTenLite.valTag (move p ∘ readChoice a) (part i x),
    RQTenLite.valTag (move p ∘ readChoice a) (part j x),
    RQTenLite.valTag (move p ∘ readChoice a) (part k x)⟩

def lots (p : Patch) (i j k : ℕ) (xs : List ℕ) : List (List Ticket) :=
  xs.map fun x => (xlist x).map (cardAt p i j k x)

/- Rq10's local enumeration with a trial-dependent permutation. Test
   the smaller nested rows as soon as their last variable has been read. -/
def trial (p : Patch) (i j k : ℕ) :
    List ℕ → List (List Ticket) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], t, u, v, mask, _ =>
      mask != 0 || !dose t || (i != j && !dose u) || (i != k && !dose v)
  | x::xs, lot :: rem, t, u, v, mask, seen =>
      ((i != k && lost k (x::xs) v) || (i != j && lost j (x::xs) u)) ||
      lot.all fun a =>
        let c := 1 <<< a.col
        seen &&& c != 0 || trial p i j k xs rem (t ^^^ a.prim) (u ^^^ a.aux) (v ^^^ a.last)
          (mask &&& localBits p a.atom) (seen ||| c)
  | _, _, _, _, _, _, _ => false

def exam (p : Patch) (u : ℕ) :=
  let r := index u
  let i := number.get r
  let j := nested.get r
  let k := third.get r
  let h := move p ∘ baseline.get
  trial p i j k (scope r) (lots p i j k (scope r)) (RQTenLite.valTag h (fixed i))
    (RQTenLite.valTag h (fixed j)) (RQTenLite.valTag h (fixed k)) (zone u) 0

def quietPiece (p : Patch) (x : ℕ) :=
  (xlist x).all fun a =>
    (piece x).all fun y => move p (readChoice a y) == readChoice a y

def quiet (p : Patch) (r : ℕ) :=
  (scope r).all (quietPiece p) &&
  [number.get r, nested.get r, third.get r].all fun i =>
    (fixed i).all fun y => move p (baseline.get y) == baseline.get y

def safeRows (b : ℕ) : ℕ :=
  if b = 1 then 0xdfff7fb69bfef else if b = 2 then 0x1fbcfb862839928bfef else 0x1fbcfb872a3d929bfef
def inspect (p : Patch) (b j : ℕ) :=
  let u := slot p j
  let r := index u
  if r < 73 then (safeRows b).testBit r &&
    (if extra u then support p u && exam p u else quiet p r)
  else true

def examined (p : Patch) (b : ℕ) : Prop :=
  partition p = true ∧ ∀ j, j < 60 → inspect p b j = true

/- A branch setting a literal excludes both its row and column rivals. -/
def rivals (B : Bank) (a : ℕ) := otherX B a ||| otherY B a
def replay (B : Bank) : Tree → ℕ → Bool
  | .endAt n c g, s => sub (B.goal g) (walk B n c s)
  | .choose n c a l r, s =>
    let t := walk B n c s
    replay B l (t ||| rivals B a) && replay B r (t ||| B.atom a)

theorem checked {B : Bank} {tree : Tree} {s : ℕ} (valid : replay B tree s = true) :
    Cleared B s := by
  intro P hc hs
  induction tree generalizing s with
  | endAt n c g =>
    rw [replay] at valid
    exact hc.goals g (below (walk_ok hc n c hs) valid)
  | choose n c a l r hl hr =>
    rw [replay, Bool.and_eq_true] at valid
    have ht := walk_ok hc n c hs
    rcases hc.dichotomy a with ha|ha
    · exact hl valid.1 (join ht (join ha.1 ha.2.1))
    exact hr valid.2 (join ht ha.1)

theorem close {B : Bank} (tree : Tree) {s : ℕ} {xs : List ℕ}
    (ch : Collection B xs) (valid : replay (more B xs) tree s = true) :
    Cleared B s := by
  intro P hc hs
  exact checked valid P (collect hc ch) hs

def rebuild (p : Patch) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | n+1, i, m, d =>
    if m = 0 then d
    else if m % 2 = 1 then rebuild p n (i+1) (m/2) (d ||| lit p i)
    else rebuild p n (i+1) (m/2) d

def build (p : Patch) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | n+1, i, m, d =>
    if m = 0 then d
    else build p n (i+16) (m / 65536) (rebuild p 16 i (m % 65536) d)

def seed (p : Patch) (m : ℕ) := build p 61 0 m 0
def e := Tree.endAt
def f := Tree.choose

end RT6
end

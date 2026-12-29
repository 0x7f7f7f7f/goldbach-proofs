import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Rings

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

/- A cell stores the first nonzero difference and the remaining ordinary digits.
   The three possible layouts are (l,i,j), (0,i'-i,j), (0,0,j'-j). -/
abbrev Cell := B × A

def orient (c : Cell) : C :=
  if c.1 ≠ 0 then if c.1.val ≤ 3 then 0 else 1
  else if c.2.1 ≠ 0 then if c.2.1.val ≤ 1 then 0 else 1
  else if c.2.2.val ≤ 2 then 0 else 1

def rankA (a : A) : ℕ := 5 * a.1.val + a.2.val
def unrank (k : ℕ) : A := (↑(k/5),↑(k % 5))
def size7 (l : B) : ℕ := min l.val (7 - l.val)
def special (e : C) : A := (0,↑(2-e.val))

/- Distribute the states for each orientation among the 14 nonzero labels
   with seven copies apiece, and the zero label with six copies. -/
def label (e : C) (c : Cell) : A :=
  if c.1 ≠ 0 then
    if c.2 = 0 then special e
    else unrank (3 + 6*e.val + 2*(size7 c.1 - 1) + (rankA c.2 - 1)/7)
  else if c.2.1 ≠ 0 ∧ c.2.2 ≠ 0 then special e else 0

def copyNo (e : C) (c : Cell) : B :=
  if c.1 ≠ 0 then
    if c.2 = 0 then ↑(size7 c.1 - 1) else ↑((rankA c.2 - 1) % 7)
  else if c.2.1 ≠ 0 then
    if c.2.2 ≠ 0 then ↑(2+c.2.2.val) else ↑(1+3*e.val)
  else if c.2.2 ≠ 0 then ↑(1+3*e.val+min c.2.2.val (5-c.2.2.val)) else 0

def parity (r : A) (f : B) : C :=
  if r = 0 then ↑((f.val - 1)/3)
  else if rankA r ≤ 2 then ↑(2-rankA r) else ↑((rankA r-3)/6)

def signedDigit {n : ℕ} (d : C) (a : ZMod n) : ZMod n := if d = 0 then a else -a

def recover (d : C) (r : A) (f : B) : Cell :=
  if r = 0 then
    if f = 0 then 0
    else if (f.val-1) % 3 = 0 then (0,signedDigit d 1,0)
    else (0,0,signedDigit d ↑((f.val-1) % 3))
  else if rankA r ≤ 2 then
    if f.val ≤ 2 then (signedDigit d ↑(f.val+1),0)
    else (0,signedDigit d 1,↑(f.val-2))
  else (signedDigit d ↑(((rankA r-3)/2) % 3 + 1),
    unrank (1 + f.val + 7 * ((rankA r-3) % 2)))

set_option maxHeartbeats 1200000 in
lemma uncode : ∀ (e : C) (c : Cell), c ≠ 0 →
    (label e c, copyNo e c) ≠ 0 ∧ parity (label e c) (copyNo e c) = e ∧
    recover (orient c) (label e c) (copyNo e c) = c := by decide +kernel

set_option maxHeartbeats 1200000 in
lemma encode : ∀ (d : C) (r : A) (f : B), (r,f) ≠ 0 →
    let c := recover d r f
    let e := parity r f
    c ≠ 0 ∧ orient c = d ∧ label e c = r ∧ copyNo e c = f := by decide +kernel

lemma parity_const : ∀ (r : A), r ≠ 0 → ∀ f g, parity r f = parity r g := by
  intro r hr f g
  simp only [parity,hr,ite_false]

lemma zero_label : ∀ (e : C) (c : Cell), label e c = 0 → c.1 = 0 := by decide +kernel

lemma small_label (e : C) (a : A) : (label e (0,a)).1 = 0 := by
  simp [label,special]
  split <;> rfl

end ArrayProof
end TilingPlane

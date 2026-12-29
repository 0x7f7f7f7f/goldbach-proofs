import Conjectures.TriangleLogSaving.Rt07.Matrix
import Conjectures.TriangleLogSaving.Rt07.BookA
import Conjectures.TriangleLogSaving.Rt07.BookB


/- The implication rules and the logical meaning of a closed subtree are
   those of congge114's Rq10.Engine. Each 14-bit word expands into one or
   more 16-bit steps. The initial state of each subtree is given by the
   assignments excluded on the path to that subtree. -/
namespace Crossing
open RQTenRefine
def e := Tree.endAt
def f := Tree.choose
def book : DB := (.fork bookA bookB)

def word (w : ℕ) : ℕ :=
  let page := book.get (w / 64)
  let width := page % 1024
  (page >>> (10+(w % 64)*width)) % (1 <<< width)
def addBits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | n+1, i, m, d =>
    if m = 0 then d
    else if m % 2 = 1 then addBits n (i+1) (m/2) (d ||| atoms.get i)
    else addBits n (i+1) (m/2) d

def build : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | n+1, i, m, d =>
    if m = 0 then d
    else build n (i+16) (m / 65536) (addBits 16 i (m % 65536) d)

def seed (m : ℕ) := build 61 0 m 0

def board (z : ℕ) := frame (boards.get z)



theorem joinBlocks (z d : ℕ) (t : Tree) {xs : List ℕ}
    (hx : Collection (board z) xs)
    (ht : check word (more (board z) xs) t d = true) : Cleared (board z) d :=
  close word (board z) d t hx ht

end Crossing

import Conjectures.TriangleLogSaving.Rq10.Lex0
import Conjectures.TriangleLogSaving.Rq10.Lex1
import Conjectures.TriangleLogSaving.Rq10.Data

section
namespace RQTenData
open RQTenRefine
def book : DB := (.fork keyx keyy)

def word (w : ℕ) : ℕ :=
  let page := book.get (w / 64)
  let width := page % 1024
  (page >>> (10+(w % 64)*width)) % (1 <<< width)
def rebuild : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | n+1, i, m, d =>
    if m = 0 then d
    else if m % 2 = 1 then rebuild n (i+1) (m/2) (d ||| atoms.get i)
    else rebuild n (i+1) (m/2) d
def build : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | n+1, i, m, d =>
    if m = 0 then d
    else build n (i+16) (m / 65536) (rebuild 16 i (m % 65536) d)
def seed (m : ℕ) := build 61 0 m 0
def e := Tree.endAt
def f := Tree.choose
end RQTenData
end

import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Layouts

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

def matchV (v' y : ZMod 49) (r : A) (f : B) : Prop :=
  if r = 0 then dv.up f = y else f = dv.hi v'

def rule (s : ZMod 4) (w' : J) (u x : U) (y : ZMod 49) : Prop :=
  let c := cell (dv.lo y) w'.1 u
  c ≠ 0 ∧ orient c = dw.hi s ∧ label (dw.lo s) c = du.lo x ∧
    matchV w'.2 y (du.lo x) (copyNo (dw.lo s) c)

def table (s : ZMod 4) (w' w : J) : Prop :=
  rule s w' w.1 (w'.1 - w.1) (w'.2 - w.2)

lemma table_left (s : ZMod 4) (w' : J) (x : U) (y : ZMod 49) :
    table s w' (w' - (x,y)) ↔ rule s w' (w'.1-x) x y := by
  simp only [table,Prod.fst_sub,Prod.snd_sub,sub_sub_cancel]

lemma table_right (s : ZMod 4) (w : J) (x : U) (y : ZMod 49) :
    table s (w + (x,y)) w ↔ rule s (w.1+x,w.2+y) w.1 x y := by
  simp only [table,Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
  rfl

def jump (v : ZMod 49) (l : B) (r : A) (f : B) : ZMod 49 :=
  if r = 0 then dv.up f else dv.put (dv.lo v + l) f - v

lemma jump_lo (v : ZMod 49) (l : B) (r : A) (f : B) (hl : r = 0 → l = 0) :
    dv.lo (jump v l r f) = l := by
  by_cases hr : r = 0
  · simp [jump,hr,hl hr]
  simp [jump,hr]

lemma jump_match (v : ZMod 49) (l : B) (r : A) (f : B) :
    matchV (v + jump v l r f) (jump v l r f) r f := by
  by_cases hr : r = 0 <;> simp [jump,matchV,hr]

lemma jump_unique {v y : ZMod 49} {l : B} {r : A} {f : B}
    (hlo : dv.lo y = l) (hm : matchV (v+y) y r f) : y = jump v l r f := by
  by_cases hr : r = 0
  · simp only [matchV,hr,ite_true] at hm
    simp [jump,hr,hm]
  · simp only [matchV,hr,ite_false] at hm
    rw [jump,ite_eq_right hr,hm,← hlo,← map_add,dv.put_eq,add_sub_cancel_left]

def place (u' : U) (r : A) (c : Cell) : U :=
  u' - du.put (du.lo u' - r) (high (du.hi u') c)

lemma place_lo (u' : U) (r : A) (c : Cell) : du.lo (place u' r c) = r := by simp [place]

lemma place_cell (u' : U) (r : A) (c : Cell) : cell c.1 u' (u' - place u' r c) = c := by
  simp only [cell,place,sub_sub_cancel,Digits.hi_put,layout_high]

lemma place_unique {l : B} {u' x : U} {r : A} {c : Cell}
    (hr : du.lo x = r) (hc : cell l u' (u'-x) = c) : x = place u' r c := by
  rw [place,← hc,cell,high_layout,← hr,← map_sub,du.put_eq,sub_sub_cancel]

end ArrayProof
end TilingPlane

import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Rule

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

def whichCopy (r : A) (Y v' : ZMod 49) := if r = 0 then dv.hi Y else dv.hi v'

lemma which_match (r : A) (Y v' : ZMod 49) (l f : B) (h0 : r = 0 → l = 0) :
    matchV v' (dv.cut Y l) r f ↔ f = whichCopy r Y v' := by
  by_cases h : r = 0
  · simp only [matchV,whichCopy,h,ite_true,h0 h,dv.cut_zero]
    constructor
    · intro he
      simpa only [Digits.hi_up] using congrArg dv.hi he
    exact congrArg dv.up
  simp [matchV,whichCopy,h]

lemma which_parity (r : A) (Y v' : ZMod 49) :
    parity r (whichCopy r Y v') = parity r (dv.hi Y) := by
  by_cases h : r = 0
  · simp [whichCopy,h]
  exact parity_const r h _ _

lemma which_valid (r : A) (Y v' : ZMod 49) :
    (r,whichCopy r Y v') ≠ 0 ↔ (r,dv.hi Y) ≠ 0 := by
  by_cases h : r = 0 <;> simp [whichCopy,h,Prod.mk_eq_zero]

def addressZero (o : ZMod 4) (Z : J) := dw.cut o (parity (du.lo Z.1) (dv.hi Z.2))

def moveZero (o : ZMod 4) (Z w' : J) : J :=
  let r := du.lo Z.1
  let c := recover (dw.hi (addressZero o Z)) r (whichCopy r Z.2 w'.2)
  (place w'.1 r c,dv.cut Z.2 c.1)

theorem rowZero (o : ZMod 4) (Z w' : J) (s : ZMod 4) (x : U) (y : ZMod 49) :
    (dw.hi (o-s) = 0 ∧ (du.lo (Z.1-x),dv.hi (Z.2-y)) = 0 ∧ table s w' (w'-(x,y))) ↔
    (du.lo Z.1,dv.hi Z.2) ≠ 0 ∧ s = addressZero o Z ∧ (x,y) = moveZero o Z w' := by
  rw [Prod.mk_eq_zero,map_sub,sub_eq_zero,table_left]
  let r := du.lo Z.1
  let f := whichCopy r Z.2 w'.2
  have hp : parity r f = parity r (dv.hi Z.2) := which_parity _ _ _
  have hv : (r,f) ≠ 0 ↔ (r,dv.hi Z.2) ≠ 0 := which_valid _ _ _
  constructor
  · rintro ⟨hs,⟨hx,hy⟩,hc,hd,hr,hm⟩
    let c := cell (dv.lo y) w'.1 (w'.1-x)
    have ht : label (dw.lo s) c = r := hr.trans hx.symm
    have h0 : r = 0 → c.1 = 0 := fun h => zero_label _ _ (ht.trans h)
    have ey : y = dv.cut Z.2 c.1 := dv.cut_unique (cell_fst _ _ _).symm hy
    have hf : copyNo (dw.lo s) c = f := by
      apply (which_match r Z.2 w'.2 c.1 _ h0).mp
      rw [← ey,show r = du.lo x from hx]
      exact hm
    obtain ⟨hvalid,he,heq⟩ := uncode (dw.lo s) c hc
    change orient c = dw.hi s at hd
    rw [ht,hf] at hvalid he heq
    rw [hp] at he
    have es : s = addressZero o Z := dw.cut_unique he.symm hs
    rw [hd,es] at heq
    refine ⟨hv.mp hvalid,es,?_⟩
    change (x,y) = (place w'.1 r (recover (dw.hi (addressZero o Z)) r f),dv.cut Z.2 (recover (dw.hi (addressZero o Z)) r f).1)
    rw [heq]
    exact Prod.ext (place_unique hx.symm rfl) ey
  · rintro ⟨hvalid,rfl,he⟩
    let c := recover (dw.hi (addressZero o Z)) r f
    change (x,y) = (place w'.1 r c,dv.cut Z.2 c.1) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hc,hd,hr,hf⟩ := encode (dw.hi (addressZero o Z)) r f (hv.mpr hvalid)
    have e : dw.lo (addressZero o Z) = parity r f := (dw.lo_cut _ _).trans hp.symm
    refine ⟨?_,⟨(place_lo _ _ _).symm,?_⟩,?_⟩
    · rw [addressZero,dw.cut_diff,dw.hi_pad]
    · rw [dv.cut_diff,dv.hi_pad]
    simp only [rule,Digits.lo_cut,place_cell,place_lo,e]
    refine ⟨hc,hd,hr,(which_match r _ _ c.1 _ ?_).mpr hf⟩
    exact fun h => zero_label _ _ (hr.trans h)

end ArrayProof
end TilingPlane

import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Rule

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

def addressOne (o : ZMod 4) (Z : J) :=
  dw.put (dw.lo o) (orient (dv.lo Z.2, du.hi Z.1))

def moveOne (o : ZMod 4) (Z w : J) : J :=
  let c := display (dv.lo Z.2) (du.hi Z.1) (du.hi w.1)
  let r := label (dw.lo o) c
  (du.cut Z.1 r, jump w.2 (dv.lo Z.2) r (copyNo (dw.lo o) c))

theorem rowOne (o : ZMod 4) (Z w : J) (s : ZMod 4) (x : U) (y : ZMod 49) :
    (dw.lo (o-s) = 0 ∧ (dv.lo (Z.2-y),du.hi (Z.1-x)) = 0 ∧ table s (w+(x,y)) w) ↔
    (dv.lo Z.2,du.hi Z.1) ≠ 0 ∧ s = addressOne o Z ∧ (x,y) = moveOne o Z w := by
  rw [map_sub,sub_eq_zero,Prod.mk_eq_zero,map_sub,sub_eq_zero,table_right]
  let l := dv.lo Z.2
  let c := display l (du.hi Z.1) (du.hi w.1)
  let r := label (dw.lo o) c
  let f := copyNo (dw.lo o) c
  have ht : orient c = orient (l,du.hi Z.1) := display_orient _ _ _
  have hv : c ≠ 0 ↔ (l,du.hi Z.1) ≠ 0 := display_valid _ _ _
  constructor
  · rintro ⟨hs,⟨hy,hx⟩,hc,hd,hr,hm⟩
    let a := du.lo x
    have ex : x = du.cut Z.1 a := du.cut_unique rfl hx
    have hcell : cell (dv.lo y) (w.1+x) w.1 = c := by
      have e : a = label (dw.lo s) (cell l (w.1 + du.cut Z.1 a) w.1) := by
        rw [← ex,show l = dv.lo y from hy]
        exact hr.symm
      rw [← hy,ex]
      exact cell_read l w.1 Z.1 (dw.lo s) a (.inl e)
    change cell (dv.lo y) (w.1+x) w.1 ≠ 0 at hc
    change orient (cell (dv.lo y) (w.1+x) w.1) = dw.hi s at hd
    change label (dw.lo s) (cell (dv.lo y) (w.1+x) w.1) = du.lo x at hr
    change matchV (w.2+y) y (du.lo x) (copyNo (dw.lo s) (cell (dv.lo y) (w.1+x) w.1)) at hm
    rw [hcell] at hc hd hr hm
    rw [← hs] at hr hm
    rw [← hr] at hm
    have es : s = addressOne o Z := by
      rw [addressOne,hs,← ht,hd,dw.put_eq]
    exact ⟨hv.mp hc,es,Prod.ext (du.cut_unique hr.symm hx) (jump_unique hy.symm hm)⟩
  · rintro ⟨hc,rfl,he⟩
    change (x,y) = (du.cut Z.1 r,jump w.2 l r f) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hl : r = 0 → l = 0 := by
      intro h
      exact (display_fst _ _ _).symm.trans (zero_label _ _ h)
    have hy := jump_lo w.2 l r f hl
    have hcell : cell l (w.1 + du.cut Z.1 r) w.1 = c :=
      cell_read l w.1 Z.1 (dw.lo o) r (.inr rfl)
    refine ⟨(dw.lo_put _ _).symm,⟨hy.symm,?_⟩,?_⟩
    · rw [du.cut_diff,du.hi_pad]
    simp only [rule,addressOne,hy,hcell,Digits.lo_put,Digits.hi_put,Digits.lo_cut]
    exact ⟨hv.mpr hc,ht,rfl,jump_match _ _ _ _⟩

end ArrayProof
end TilingPlane

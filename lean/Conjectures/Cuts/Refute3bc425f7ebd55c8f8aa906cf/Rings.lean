import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Digits

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

def raise2 : ZMod 2 →+ ZMod 4 where
  toFun a := ↑(a.val * 2)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

def digits2 : Digits (ZMod 4) (ZMod 2) where
  lo := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  hi x := ↑(x.val / 2)
  pad a := ↑a.val
  up := raise2
  read_lo := by decide +kernel
  read_hi := by decide +kernel
  put_read := by decide +kernel
  pad_zero := by decide +kernel

def raise3 : ZMod 3 →+ ZMod 9 where
  toFun a := ↑(a.val * 3)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

def digits3 : Digits (ZMod 9) (ZMod 3) where
  lo := (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom
  hi x := ↑(x.val / 3)
  pad a := ↑a.val
  up := raise3
  read_lo := by decide +kernel
  read_hi := by decide +kernel
  put_read := by decide +kernel
  pad_zero := by decide +kernel

def raise5 : ZMod 5 →+ ZMod 25 where
  toFun a := ↑(a.val * 5)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

def digits5 : Digits (ZMod 25) (ZMod 5) where
  lo := (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)).toAddMonoidHom
  hi x := ↑(x.val / 5)
  pad a := ↑a.val
  up := raise5
  read_lo := by decide +kernel
  read_hi := by decide +kernel
  put_read := by decide +kernel
  pad_zero := by decide +kernel

def raise7 : ZMod 7 →+ ZMod 49 where
  toFun a := ↑(a.val * 7)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

def digits7 : Digits (ZMod 49) (ZMod 7) where
  lo := (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)).toAddMonoidHom
  hi x := ↑(x.val / 7)
  pad a := ↑a.val
  up := raise7
  read_lo := by decide +kernel
  read_hi := by decide +kernel
  put_read := by decide +kernel
  pad_zero := by decide +kernel

abbrev U := ZMod 9 × ZMod 25
abbrev A := ZMod 3 × ZMod 5
abbrev B := ZMod 7
abbrev C := ZMod 2
abbrev J := U × ZMod 49

def du : Digits U A := digits3.prod digits5
abbrev dv := digits7
abbrev dw := digits2

lemma first_cut (X : U) (a : A) : (du.cut X a).1 = digits3.cut X.1 a.1 := rfl
lemma second_cut (X : U) (a : A) : (du.cut X a).2 = digits5.cut X.2 a.2 := rfl

end ArrayProof
end TilingPlane

import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt5
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_63 : Bmor10797aEngine.ModCfg21 :=
  ⟨63, 93, 21, [2, 3], 3, [8, 4, 5], 461890, 138240, 2425740, 2287500, 124637, 7220177644680, 200560490130, [3, 7], [23, 29, 31], [(2, 32), (5, 38), (11, 23), (13, 34), (17, 26), (19, 10), (23, 11), (29, 50), (31, 61)], 296934120, 10, 119, 0, 447000000001, 491786, 521924, 491778, 10051, 14, 3492, [(2, 3779), (1, 2488)]⟩
def midModGroups_63 : List ℕ := [20, 21, 22]
def midModSlots_63 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_63 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_63 midModSlots_63) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_63 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_63.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_63.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_63.dims midModCfg_63.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_63.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_63 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_63.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_63.mBlk)
    v = runSq21H midModCfg_63.dims midModCfg_63.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_63.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_63 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_63.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_63.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_63.dims midModCfg_63.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_63.1) (truncVec21H l1_3 dT1_63.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_63 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_63.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_63.mBlk)
    v = runSq21H midModCfg_63.dims midModCfg_63.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_63.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_69 : Bmor10797aEngine.ModCfg21 :=
  ⟨69, 114, 23, [2], 11, [22, 2], 170170, 46080, 755880, 709800, 138109, 8824661565720, 200560490130, [3, 23], [19, 29, 31], [(2, 35), (5, 14), (7, 10), (11, 44), (13, 16), (17, 65), (19, 40), (29, 50), (31, 49)], 104311440, 11, 106, 0, 466000000001, 491786, 522737, 491778, 10322, 14, 3641, [(4, 1302), (3, 1703)]⟩
def midModGroups_69 : List ℕ := [23, 24, 25, 26]
def midModSlots_69 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_69 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_69 midModSlots_69) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_69 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_69.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_69.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_69.dims midModCfg_69.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_69.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_69 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_69.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_69.mBlk)
    v = runSq21H midModCfg_69.dims midModCfg_69.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_69.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_69 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_69.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_69.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_69.dims midModCfg_69.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_69.1) (truncVec21H l1_3 dT1_69.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_69 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_69.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_69.mBlk)
    v = runSq21H midModCfg_69.dims midModCfg_69.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_69.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

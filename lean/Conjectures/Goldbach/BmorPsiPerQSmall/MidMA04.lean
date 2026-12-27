import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt2
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_83 : Bmor10797aEngine.ModCfg21 :=
  ⟨83, 50, 28, [], 41, [79], 510510, 92160, 2776560, 2684400, 399797, 16646520680790, 16646520680790, [], [19, 23, 29, 31], [(2, 42), (3, 28), (5, 50), (7, 12), (11, 68), (13, 32), (17, 44), (19, 35), (23, 65), (29, 63), (31, 75)], 460908960, 15, 248, 0, 521000000001, 258833, 276269, 258825, 5817, 13, 4071, [(3, 854), (2, 1625)]⟩
def midModGroups_83 : List ℕ := [12, 13, 14, 15, 16, 17, 18, 19]
def midModSlots_83 : List (ℕ × ℕ) := [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_83 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt2_cfg.dTile MidBkt2_cfg.skip0 MidBkt2_cfg.lenB (MidBkt2_cfg.chunkMeta.map Prod.snd) MidBkt2_banks midModGroups_83 midModSlots_83) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_83 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_83.winBase (Nat.mul 2 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_83.mBlk)
    let l1_2 := Nat.min MidBkt2_cfg.lenB len2
    v = runSq21H midModCfg_83.dims midModCfg_83.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_83.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_83 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_83.winBase (Nat.mul 4 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_83.mBlk)
    v = runSq21H midModCfg_83.dims midModCfg_83.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_83.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_83 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_83.winBase (Nat.mul 3 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_83.mBlk)
    let l1_3 := Nat.min MidBkt2_cfg.lenB len3
    v = runCyc21H midModCfg_83.dims midModCfg_83.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_83.1) (truncVec21H l1_3 dT1_83.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_83 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_83.winBase (Nat.mul 6 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_83.mBlk)
    v = runSq21H midModCfg_83.dims midModCfg_83.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_83.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_85 : Bmor10797aEngine.ModCfg21 :=
  ⟨85, 78, 28, [4], 8, [52, 71], 174174, 40320, 822486, 782166, 135241, 12835871368320, 200560490130, [5, 17], [19, 23, 31], [(2, 43), (3, 57), (7, 73), (11, 31), (13, 72), (19, 9), (23, 37), (29, 44), (31, 11)], 139822620, 10, 111, 0, 466000000001, 258833, 275123, 258825, 5435, 13, 3640, [(2, 1208), (1, 3014)]⟩
def midModGroups_85 : List ℕ := [19, 20, 21, 22, 23, 24]
def midModSlots_85 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_85 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt2_cfg.dTile MidBkt2_cfg.skip0 MidBkt2_cfg.lenB (MidBkt2_cfg.chunkMeta.map Prod.snd) MidBkt2_banks midModGroups_85 midModSlots_85) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_85 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_85.winBase (Nat.mul 2 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_85.mBlk)
    let l1_2 := Nat.min MidBkt2_cfg.lenB len2
    v = runSq21H midModCfg_85.dims midModCfg_85.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_85.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_85 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_85.winBase (Nat.mul 4 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_85.mBlk)
    v = runSq21H midModCfg_85.dims midModCfg_85.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_85.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_85 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_85.winBase (Nat.mul 3 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_85.mBlk)
    let l1_3 := Nat.min MidBkt2_cfg.lenB len3
    v = runCyc21H midModCfg_85.dims midModCfg_85.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_85.1) (truncVec21H l1_3 dT1_85.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_85 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_85.winBase (Nat.mul 6 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_85.mBlk)
    v = runSq21H midModCfg_85.dims midModCfg_85.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_85.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

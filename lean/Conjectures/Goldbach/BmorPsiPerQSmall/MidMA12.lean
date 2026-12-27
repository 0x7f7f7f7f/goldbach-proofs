import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt5
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_37 : Bmor10797aEngine.ModCfg21 :=
  ⟨37, 0, 12, [], 18, [2], 510510, 92160, 2776560, 2684400, 96583, 7420738134810, 7420738134810, [], [19, 23, 29, 31], [(2, 19), (3, 25), (5, 15), (7, 16), (11, 27), (13, 20), (17, 24), (19, 2), (23, 29), (29, 23), (31, 6)], 205465440, 12, 245, 0, 519000000001, 491786, 524831, 491778, 11020, 14, 4055, [(2, 2748), (1, 5519)]⟩
def midModGroups_37 : List ℕ := [0, 1, 2]
def midModSlots_37 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_37 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_37 midModSlots_37) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_37 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_37.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_37.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_37.dims midModCfg_37.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_37.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_37 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_37.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_37.mBlk)
    v = runSq21H midModCfg_37.dims midModCfg_37.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_37.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_37 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_37.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_37.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_37.dims midModCfg_37.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_37.1) (truncVec21H l1_3 dT1_37.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_37 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_37.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_37.mBlk)
    v = runSq21H midModCfg_37.dims midModCfg_37.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_37.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_41 : Bmor10797aEngine.ModCfg21 :=
  ⟨41, 12, 14, [], 20, [6], 510510, 92160, 2776560, 2684400, 348641, 8222980095330, 8222980095330, [], [19, 23, 29, 31], [(2, 21), (3, 14), (5, 33), (7, 6), (11, 15), (13, 19), (17, 29), (19, 13), (23, 25), (29, 17), (31, 4)], 227677920, 22, 255, 0, 519000000001, 491786, 524831, 491778, 11020, 14, 4055, [(3, 102), (2, 4932), (1, 845)]⟩
def midModGroups_41 : List ℕ := [3, 4, 5, 6]
def midModSlots_41 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_41 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_41 midModSlots_41) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_41 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_41.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_41.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_41.dims midModCfg_41.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_41.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_41 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_41.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_41.mBlk)
    v = runSq21H midModCfg_41.dims midModCfg_41.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_41.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_41 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_41.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_41.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_41.dims midModCfg_41.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_41.1) (truncVec21H l1_3 dT1_41.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_41 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_41.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_41.mBlk)
    v = runSq21H midModCfg_41.dims midModCfg_41.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_41.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_75 : Bmor10797aEngine.ModCfg21 :=
  ⟨75, 137, 25, [4], 5, [7, 11], 782782, 253440, 4164974, 3911534, 333987, 8022419605200, 200560490130, [3, 5], [19, 29, 31], [(2, 38), (7, 43), (11, 41), (13, 52), (17, 53), (19, 4), (23, 62), (29, 44), (31, 46)], 624746100, 10, 124, 0, 451000000001, 491786, 522098, 491778, 10109, 14, 3523, [(3, 2074), (2, 1941)]⟩
def midModGroups_75 : List ℕ := [26, 27, 28, 29]
def midModSlots_75 : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_75 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_75 midModSlots_75) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_75 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_75.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_75.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_75.dims midModCfg_75.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_75.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_75 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_75.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_75.mBlk)
    v = runSq21H midModCfg_75.dims midModCfg_75.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_75.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_75 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_75.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_75.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_75.dims midModCfg_75.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_75.1) (truncVec21H l1_3 dT1_75.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_75 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_75.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_75.mBlk)
    v = runSq21H midModCfg_75.dims midModCfg_75.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_75.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

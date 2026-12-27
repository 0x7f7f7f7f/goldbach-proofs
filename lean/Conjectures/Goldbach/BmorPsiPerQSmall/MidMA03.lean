import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt2
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_73 : Bmor10797aEngine.ModCfg21 :=
  ⟨73, 0, 24, [], 36, [20], 510510, 92160, 2776560, 2684400, 461557, 14640915779490, 14640915779490, [], [19, 23, 29, 31], [(2, 37), (3, 49), (5, 44), (7, 21), (11, 20), (13, 45), (17, 43), (19, 50), (23, 54), (29, 68), (31, 33)], 310917000, 11, 189, 0, 511000000001, 258833, 276068, 258825, 5750, 13, 3992, [(3, 65), (2, 2191), (1, 1168)]⟩
def midModGroups_73 : List ℕ := [0, 1, 2, 3, 4, 5]
def midModSlots_73 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_73 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt2_cfg.dTile MidBkt2_cfg.skip0 MidBkt2_cfg.lenB (MidBkt2_cfg.chunkMeta.map Prod.snd) MidBkt2_banks midModGroups_73 midModSlots_73) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_73 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_73.winBase (Nat.mul 2 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_73.mBlk)
    let l1_2 := Nat.min MidBkt2_cfg.lenB len2
    v = runSq21H midModCfg_73.dims midModCfg_73.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_73.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_73 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_73.winBase (Nat.mul 4 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_73.mBlk)
    v = runSq21H midModCfg_73.dims midModCfg_73.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_73.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_73 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_73.winBase (Nat.mul 3 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_73.mBlk)
    let l1_3 := Nat.min MidBkt2_cfg.lenB len3
    v = runCyc21H midModCfg_73.dims midModCfg_73.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_73.1) (truncVec21H l1_3 dT1_73.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_73 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_73.winBase (Nat.mul 6 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_73.mBlk)
    v = runSq21H midModCfg_73.dims midModCfg_73.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_73.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_79 : Bmor10797aEngine.ModCfg21 :=
  ⟨79, 24, 26, [], 39, [3], 510510, 92160, 2776560, 2684400, 297259, 15844278720270, 15844278720270, [], [19, 23, 29, 31], [(2, 40), (3, 53), (5, 16), (7, 34), (11, 36), (13, 73), (17, 14), (19, 25), (23, 55), (29, 30), (31, 51)], 438696480, 12, 245, 0, 517000000001, 258833, 276188, 258825, 5790, 13, 4039, [(3, 389), (2, 1863), (1, 892)]⟩
def midModGroups_79 : List ℕ := [6, 7, 8, 9, 10, 11, 12]
def midModSlots_79 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_79 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt2_cfg.dTile MidBkt2_cfg.skip0 MidBkt2_cfg.lenB (MidBkt2_cfg.chunkMeta.map Prod.snd) MidBkt2_banks midModGroups_79 midModSlots_79) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_79 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_79.winBase (Nat.mul 2 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_79.mBlk)
    let l1_2 := Nat.min MidBkt2_cfg.lenB len2
    v = runSq21H midModCfg_79.dims midModCfg_79.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_79.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_79 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_79.winBase (Nat.mul 4 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_79.mBlk)
    v = runSq21H midModCfg_79.dims midModCfg_79.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_79.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_79 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_79.winBase (Nat.mul 3 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_79.mBlk)
    let l1_3 := Nat.min MidBkt2_cfg.lenB len3
    v = runCyc21H midModCfg_79.dims midModCfg_79.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_79.1) (truncVec21H l1_3 dT1_79.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_79 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_79.winBase (Nat.mul 6 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_79.mBlk)
    v = runSq21H midModCfg_79.dims midModCfg_79.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_79.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt3
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_67 : Bmor10797aEngine.ModCfg21 :=
  ⟨67, 40, 22, [], 33, [2], 510510, 92160, 2776560, 2684400, 289543, 13437552838710, 13437552838710, [], [19, 23, 29, 31], [(2, 34), (3, 45), (5, 27), (7, 48), (11, 61), (13, 31), (17, 4), (19, 60), (23, 35), (29, 37), (31, 13)], 365884320, 12, 241, 0, 505000000001, 336484, 358732, 336476, 7421, 13, 3946, [(4, 66), (3, 1936), (2, 672)]⟩
def midModGroups_67 : List ℕ := [9, 10, 11, 12, 13, 14, 15]
def midModSlots_67 : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_67 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt3_cfg.dTile MidBkt3_cfg.skip0 MidBkt3_cfg.lenB (MidBkt3_cfg.chunkMeta.map Prod.snd) MidBkt3_banks midModGroups_67 midModSlots_67) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_67 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_67.winBase (Nat.mul 2 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_67.mBlk)
    let l1_2 := Nat.min MidBkt3_cfg.lenB len2
    v = runSq21H midModCfg_67.dims midModCfg_67.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_67.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_67 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_67.winBase (Nat.mul 4 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_67.mBlk)
    v = runSq21H midModCfg_67.dims midModCfg_67.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_67.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_67 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_67.winBase (Nat.mul 3 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_67.mBlk)
    let l1_3 := Nat.min MidBkt3_cfg.lenB len3
    v = runCyc21H midModCfg_67.dims midModCfg_67.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_67.1) (truncVec21H l1_3 dT1_67.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_67 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_67.winBase (Nat.mul 6 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_67.mBlk)
    v = runSq21H midModCfg_67.dims midModCfg_67.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_67.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_81 : Bmor10797aEngine.ModCfg21 :=
  ⟨81, 62, 27, [], 27, [77], 190190, 51840, 830070, 778230, 93921, 10830266467020, 200560490130, [3], [17, 23, 29, 31], [(2, 41), (5, 65), (7, 58), (11, 59), (13, 25), (17, 62), (19, 64), (23, 74), (29, 14), (31, 34)], 134471340, 10, 197, 0, 478000000001, 336484, 358000, 336476, 7177, 13, 3734, [(2, 1595), (1, 3982)]⟩
def midModGroups_81 : List ℕ := [15, 16, 17, 18, 19]
def midModSlots_81 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_81 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt3_cfg.dTile MidBkt3_cfg.skip0 MidBkt3_cfg.lenB (MidBkt3_cfg.chunkMeta.map Prod.snd) MidBkt3_banks midModGroups_81 midModSlots_81) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_81 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_81.winBase (Nat.mul 2 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_81.mBlk)
    let l1_2 := Nat.min MidBkt3_cfg.lenB len2
    v = runSq21H midModCfg_81.dims midModCfg_81.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_81.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_81 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_81.winBase (Nat.mul 4 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_81.mBlk)
    v = runSq21H midModCfg_81.dims midModCfg_81.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_81.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_81 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_81.winBase (Nat.mul 3 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_81.mBlk)
    let l1_3 := Nat.min MidBkt3_cfg.lenB len3
    v = runCyc21H midModCfg_81.dims midModCfg_81.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_81.1) (truncVec21H l1_3 dT1_81.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_81 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_81.winBase (Nat.mul 6 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_81.mBlk)
    v = runSq21H midModCfg_81.dims midModCfg_81.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_81.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt1
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_89 : Bmor10797aEngine.ModCfg21 :=
  ⟨89, 0, 30, [], 44, [54], 690690, 126720, 4089030, 3962310, 124169, 17849883621570, 17849883621570, [], [17, 19, 29, 31], [(2, 45), (3, 30), (5, 18), (7, 51), (11, 81), (13, 48), (17, 21), (19, 75), (23, 31), (29, 43), (31, 23)], 486175800, 13, 182, 0, 528000000001, 207068, 221123, 207060, 4690, 13, 4125, [(2, 1575), (1, 1535)]⟩
def midModGroups_89 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
def midModSlots_89 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_89 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt1_cfg.dTile MidBkt1_cfg.skip0 MidBkt1_cfg.lenB (MidBkt1_cfg.chunkMeta.map Prod.snd) MidBkt1_banks midModGroups_89 midModSlots_89) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_89 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_89.winBase (Nat.mul 2 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_89.mBlk)
    let l1_2 := Nat.min MidBkt1_cfg.lenB len2
    v = runSq21H midModCfg_89.dims midModCfg_89.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_89.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_89 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_89.winBase (Nat.mul 4 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_89.mBlk)
    v = runSq21H midModCfg_89.dims midModCfg_89.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_89.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_89 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_89.winBase (Nat.mul 3 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_89.mBlk)
    let l1_3 := Nat.min MidBkt1_cfg.lenB len3
    v = runCyc21H midModCfg_89.dims midModCfg_89.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_89.1) (truncVec21H l1_3 dT1_89.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_89 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_89.winBase (Nat.mul 6 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_89.mBlk)
    v = runSq21H midModCfg_89.dims midModCfg_89.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_89.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_97 : Bmor10797aEngine.ModCfg21 :=
  ⟨97, 30, 32, [], 48, [5], 510510, 92160, 2776560, 2684400, 5263, 19454367542610, 19454367542610, [], [19, 23, 29, 31], [(2, 49), (3, 65), (5, 39), (7, 14), (11, 53), (13, 15), (17, 40), (19, 46), (23, 38), (29, 87), (31, 72)], 538652640, 16, 249, 0, 536000000001, 207068, 221246, 207060, 4731, 13, 4188, [(3, 9), (2, 1736), (1, 1227)]⟩
def midModGroups_97 : List ℕ := [7, 8, 9, 10, 11, 12, 13, 14, 15]
def midModSlots_97 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 0), (8, 1), (8, 2), (8, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_97 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt1_cfg.dTile MidBkt1_cfg.skip0 MidBkt1_cfg.lenB (MidBkt1_cfg.chunkMeta.map Prod.snd) MidBkt1_banks midModGroups_97 midModSlots_97) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_97 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_97.winBase (Nat.mul 2 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_97.mBlk)
    let l1_2 := Nat.min MidBkt1_cfg.lenB len2
    v = runSq21H midModCfg_97.dims midModCfg_97.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_97.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_97 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_97.winBase (Nat.mul 4 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_97.mBlk)
    v = runSq21H midModCfg_97.dims midModCfg_97.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_97.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_97 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_97.winBase (Nat.mul 3 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_97.mBlk)
    let l1_3 := Nat.min MidBkt1_cfg.lenB len3
    v = runCyc21H midModCfg_97.dims midModCfg_97.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_97.1) (truncVec21H l1_3 dT1_97.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_97 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_97.winBase (Nat.mul 6 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_97.mBlk)
    v = runSq21H midModCfg_97.dims midModCfg_97.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_97.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

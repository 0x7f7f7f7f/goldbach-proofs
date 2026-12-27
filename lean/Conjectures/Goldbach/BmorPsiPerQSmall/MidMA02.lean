import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt1
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_101 : Bmor10797aEngine.ModCfg21 :=
  ⟨101, 62, 34, [], 50, [59], 510510, 92160, 2776560, 2684400, 45491, 20256609503130, 20256609503130, [], [19, 23, 29, 31], [(2, 51), (3, 34), (5, 81), (7, 29), (11, 46), (13, 70), (17, 6), (19, 16), (23, 22), (29, 7), (31, 88)], 560865120, 14, 247, 0, 540000000001, 207068, 221306, 207060, 4751, 13, 4218, [(3, 327), (2, 1641), (1, 483)]⟩
def midModGroups_101 : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23]
def midModSlots_101 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_101 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt1_cfg.dTile MidBkt1_cfg.skip0 MidBkt1_cfg.lenB (MidBkt1_cfg.chunkMeta.map Prod.snd) MidBkt1_banks midModGroups_101 midModSlots_101) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_101 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_101.winBase (Nat.mul 2 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_101.mBlk)
    let l1_2 := Nat.min MidBkt1_cfg.lenB len2
    v = runSq21H midModCfg_101.dims midModCfg_101.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_101.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_101 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_101.winBase (Nat.mul 4 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_101.mBlk)
    v = runSq21H midModCfg_101.dims midModCfg_101.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_101.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_101 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_101.winBase (Nat.mul 3 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_101.mBlk)
    let l1_3 := Nat.min MidBkt1_cfg.lenB len3
    v = runCyc21H midModCfg_101.dims midModCfg_101.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_101.1) (truncVec21H l1_3 dT1_101.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_101 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_101.winBase (Nat.mul 6 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_101.mBlk)
    v = runSq21H midModCfg_101.dims midModCfg_101.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_101.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_103 : Bmor10797aEngine.ModCfg21 :=
  ⟨103, 96, 34, [], 51, [5], 510510, 92160, 2776560, 2684400, 376687, 20657730483390, 20657730483390, [], [19, 23, 29, 31], [(2, 52), (3, 69), (5, 62), (7, 59), (11, 75), (13, 8), (17, 97), (19, 38), (23, 9), (29, 32), (31, 10)], 571971360, 16, 249, 0, 542000000001, 207068, 221336, 207060, 4761, 13, 4234, [(3, 496), (2, 1550), (1, 168)]⟩
def midModGroups_103 : List ℕ := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
def midModSlots_103 : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8), (8, 9), (8, 10), (8, 11), (9, 0), (9, 1)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_103 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt1_cfg.dTile MidBkt1_cfg.skip0 MidBkt1_cfg.lenB (MidBkt1_cfg.chunkMeta.map Prod.snd) MidBkt1_banks midModGroups_103 midModSlots_103) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_103 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_103.winBase (Nat.mul 2 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_103.mBlk)
    let l1_2 := Nat.min MidBkt1_cfg.lenB len2
    v = runSq21H midModCfg_103.dims midModCfg_103.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_103.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_103 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_103.winBase (Nat.mul 4 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_103.mBlk)
    v = runSq21H midModCfg_103.dims midModCfg_103.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_103.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_103 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_103.winBase (Nat.mul 3 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_103.mBlk)
    let l1_3 := Nat.min MidBkt1_cfg.lenB len3
    v = runCyc21H midModCfg_103.dims midModCfg_103.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_103.1) (truncVec21H l1_3 dT1_103.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_103 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_103.winBase (Nat.mul 6 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_103.mBlk)
    v = runSq21H midModCfg_103.dims midModCfg_103.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_103.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

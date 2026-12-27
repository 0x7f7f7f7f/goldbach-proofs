import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt2
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_91 : Bmor10797aEngine.ModCfg21 :=
  ⟨91, 106, 30, [2, 3], 6, [27, 9, 2], 106590, 23040, 452610, 429570, 80821, 14440355289360, 200560490130, [7, 13], [23, 29, 31], [(2, 46), (3, 61), (5, 73), (11, 58), (17, 75), (19, 24), (23, 4), (29, 22), (31, 47)], 82375020, 12, 103, 0, 471000000001, 258833, 275237, 258825, 5473, 13, 3681, [(3, 624), (2, 1798)]⟩
def midModGroups_91 : List ℕ := [24, 25, 26, 27, 28, 29, 30]
def midModSlots_91 : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_91 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt2_cfg.dTile MidBkt2_cfg.skip0 MidBkt2_cfg.lenB (MidBkt2_cfg.chunkMeta.map Prod.snd) MidBkt2_banks midModGroups_91 midModSlots_91) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_91 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_91.winBase (Nat.mul 2 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_91.mBlk)
    let l1_2 := Nat.min MidBkt2_cfg.lenB len2
    v = runSq21H midModCfg_91.dims midModCfg_91.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_91.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_91 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_91.winBase (Nat.mul 4 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_91.mBlk)
    v = runSq21H midModCfg_91.dims midModCfg_91.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_91.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_91 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_91.winBase (Nat.mul 3 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_91.mBlk)
    let l1_3 := Nat.min MidBkt2_cfg.lenB len3
    v = runCyc21H midModCfg_91.dims midModCfg_91.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_91.1) (truncVec21H l1_3 dT1_91.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_91 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_91.winBase (Nat.mul 6 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_91.mBlk)
    v = runSq21H midModCfg_91.dims midModCfg_91.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_91.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_95 : Bmor10797aEngine.ModCfg21 :=
  ⟨95, 136, 32, [4], 9, [18, 14], 102102, 23040, 448782, 425742, 66635, 14440355289360, 200560490130, [5, 19], [23, 29, 31], [(2, 48), (3, 32), (7, 68), (11, 26), (13, 22), (17, 28), (23, 62), (29, 59), (31, 46)], 85268580, 10, 104, 0, 475000000001, 258833, 275324, 258825, 5502, 13, 3712, [(3, 749), (2, 1625)]⟩
def midModGroups_95 : List ℕ := [30, 31, 32, 33, 34, 35, 36]
def midModSlots_95 : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_95 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt2_cfg.dTile MidBkt2_cfg.skip0 MidBkt2_cfg.lenB (MidBkt2_cfg.chunkMeta.map Prod.snd) MidBkt2_banks midModGroups_95 midModSlots_95) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_95 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_95.winBase (Nat.mul 2 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_95.mBlk)
    let l1_2 := Nat.min MidBkt2_cfg.lenB len2
    v = runSq21H midModCfg_95.dims midModCfg_95.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_95.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_95 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_95.winBase (Nat.mul 4 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_95.mBlk)
    v = runSq21H midModCfg_95.dims midModCfg_95.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_95.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_95 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_95.winBase (Nat.mul 3 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_95.mBlk)
    let l1_3 := Nat.min MidBkt2_cfg.lenB len3
    v = runCyc21H midModCfg_95.dims midModCfg_95.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_95.1) (truncVec21H l1_3 dT1_95.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_95 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_95.winBase (Nat.mul 6 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_95.mBlk)
    v = runSq21H midModCfg_95.dims midModCfg_95.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_95.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

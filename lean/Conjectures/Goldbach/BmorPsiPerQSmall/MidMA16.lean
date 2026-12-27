import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt6
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_29 : Bmor10797aEngine.ModCfg21 :=
  ⟨29, 0, 10, [], 14, [2], 510510, 92160, 2776560, 2684400, 88019, 5615693723640, 200560490130, [29], [19, 23, 31], [(2, 15), (3, 10), (5, 6), (7, 25), (11, 8), (13, 9), (17, 12), (19, 26), (23, 24), (31, 15)], 161040480, 11, 128, 0, 519000000001, 621195, 662943, 621187, 13921, 14, 4054, [(2, 3683), (1, 6550)]⟩
def midModGroups_29 : List ℕ := [0, 1, 2]
def midModSlots_29 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_29 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt6_cfg.dTile MidBkt6_cfg.skip0 MidBkt6_cfg.lenB (MidBkt6_cfg.chunkMeta.map Prod.snd) MidBkt6_banks midModGroups_29 midModSlots_29) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_29 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_29.winBase (Nat.mul 2 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_29.mBlk)
    let l1_2 := Nat.min MidBkt6_cfg.lenB len2
    v = runSq21H midModCfg_29.dims midModCfg_29.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_29.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_29 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_29.winBase (Nat.mul 4 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_29.mBlk)
    v = runSq21H midModCfg_29.dims midModCfg_29.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_29.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_29 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_29.winBase (Nat.mul 3 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_29.mBlk)
    let l1_3 := Nat.min MidBkt6_cfg.lenB len3
    v = runCyc21H midModCfg_29.dims midModCfg_29.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_29.1) (truncVec21H l1_3 dT1_29.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_29 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_29.winBase (Nat.mul 6 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_29.mBlk)
    v = runSq21H midModCfg_29.dims midModCfg_29.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_29.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_31 : Bmor10797aEngine.ModCfg21 :=
  ⟨31, 10, 10, [], 15, [3], 510510, 92160, 2776560, 2684400, 247021, 6016814703900, 200560490130, [31], [19, 23, 29], [(2, 16), (3, 21), (5, 25), (7, 9), (11, 17), (13, 12), (17, 11), (19, 18), (23, 27), (29, 15)], 172146720, 10, 127, 0, 519000000001, 621195, 662943, 621187, 13921, 14, 4054, [(3, 870), (2, 4599), (1, 2108)]⟩
def midModGroups_31 : List ℕ := [2, 3, 4]
def midModSlots_31 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_31 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt6_cfg.dTile MidBkt6_cfg.skip0 MidBkt6_cfg.lenB (MidBkt6_cfg.chunkMeta.map Prod.snd) MidBkt6_banks midModGroups_31 midModSlots_31) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_31 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_31.winBase (Nat.mul 2 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_31.mBlk)
    let l1_2 := Nat.min MidBkt6_cfg.lenB len2
    v = runSq21H midModCfg_31.dims midModCfg_31.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_31.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_31 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_31.winBase (Nat.mul 4 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_31.mBlk)
    v = runSq21H midModCfg_31.dims midModCfg_31.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_31.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_31 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_31.winBase (Nat.mul 3 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_31.mBlk)
    let l1_3 := Nat.min MidBkt6_cfg.lenB len3
    v = runCyc21H midModCfg_31.dims midModCfg_31.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_31.1) (truncVec21H l1_3 dT1_31.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_31 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_31.winBase (Nat.mul 6 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_31.mBlk)
    v = runSq21H midModCfg_31.dims midModCfg_31.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_31.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

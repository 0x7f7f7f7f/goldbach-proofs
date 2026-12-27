import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt5
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_43 : Bmor10797aEngine.ModCfg21 :=
  ⟨43, 26, 14, [], 21, [3], 510510, 92160, 2776560, 2684400, 35617, 8624101075590, 8624101075590, [], [19, 23, 29, 31], [(2, 22), (3, 29), (5, 26), (7, 37), (11, 4), (13, 10), (17, 38), (19, 34), (23, 15), (29, 3), (31, 25)], 238784160, 16, 249, 0, 519000000001, 491786, 524831, 491778, 11020, 14, 4055, [(3, 1425), (2, 3370)]⟩
def midModGroups_43 : List ℕ := [6, 7, 8, 9]
def midModSlots_43 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_43 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_43 midModSlots_43) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_43 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_43.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_43.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_43.dims midModCfg_43.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_43.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_43 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_43.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_43.mBlk)
    v = runSq21H midModCfg_43.dims midModCfg_43.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_43.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_43 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_43.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_43.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_43.dims midModCfg_43.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_43.1) (truncVec21H l1_3 dT1_43.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_43 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_43.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_43.mBlk)
    v = runSq21H midModCfg_43.dims midModCfg_43.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_43.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_47 : Bmor10797aEngine.ModCfg21 :=
  ⟨47, 40, 16, [], 23, [5], 510510, 92160, 2776560, 2684400, 130343, 9426343036110, 9426343036110, [], [19, 23, 29, 31], [(2, 24), (3, 16), (5, 19), (7, 27), (11, 30), (13, 29), (17, 36), (19, 5), (23, 45), (29, 13), (31, 44)], 260996640, 14, 247, 0, 519000000001, 491786, 524834, 491778, 11021, 14, 4055, [(4, 637), (3, 2444), (2, 568)]⟩
def midModGroups_47 : List ℕ := [9, 10, 11, 12, 13]
def midModSlots_47 : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_47 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_47 midModSlots_47) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_47 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_47.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_47.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_47.dims midModCfg_47.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_47.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_47 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_47.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_47.mBlk)
    v = runSq21H midModCfg_47.dims midModCfg_47.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_47.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_47 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_47.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_47.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_47.dims midModCfg_47.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_47.1) (truncVec21H l1_3 dT1_47.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_47 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_47.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_47.mBlk)
    v = runSq21H midModCfg_47.dims midModCfg_47.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_47.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

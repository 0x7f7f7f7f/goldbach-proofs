import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt4
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_71 : Bmor10797aEngine.ModCfg21 :=
  ⟨71, 40, 24, [], 35, [55], 510510, 92160, 2776560, 2684400, 280421, 14239794799230, 14239794799230, [], [19, 23, 29, 31], [(2, 36), (3, 24), (5, 57), (7, 61), (11, 13), (13, 11), (17, 46), (19, 15), (23, 34), (29, 49), (31, 55)], 394271520, 19, 252, 0, 509000000001, 362370, 386439, 362362, 8028, 13, 3977, [(4, 1576), (3, 573)]⟩
def midModGroups_71 : List ℕ := [8, 9, 10, 11, 12, 13, 14]
def midModSlots_71 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_71 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_71 midModSlots_71) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_71 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_71.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_71.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_71.dims midModCfg_71.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_71.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_71 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_71.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_71.mBlk)
    v = runSq21H midModCfg_71.dims midModCfg_71.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_71.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_71 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_71.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_71.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_71.dims midModCfg_71.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_71.1) (truncVec21H l1_3 dT1_71.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_71 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_71.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_71.mBlk)
    v = runSq21H midModCfg_71.dims midModCfg_71.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_71.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_77 : Bmor10797aEngine.ModCfg21 :=
  ⟨77, 64, 26, [2], 15, [34, 2], 192270, 43008, 827778, 784770, 189773, 12033629407800, 200560490130, [7, 11], [19, 23, 31], [(2, 39), (3, 26), (5, 31), (13, 6), (17, 68), (19, 73), (23, 67), (29, 8), (31, 5)], 127477812, 10, 102, 0, 457000000001, 362370, 384894, 362362, 7513, 13, 3570, [(4, 1199), (3, 904)]⟩
def midModGroups_77 : List ℕ := [14, 15, 16, 17, 18, 19]
def midModSlots_77 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_77 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_77 midModSlots_77) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_77 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_77.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_77.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_77.dims midModCfg_77.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_77.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_77 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_77.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_77.mBlk)
    v = runSq21H midModCfg_77.dims midModCfg_77.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_77.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_77 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_77.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_77.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_77.dims midModCfg_77.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_77.1) (truncVec21H l1_3 dT1_77.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_77 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_77.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_77.mBlk)
    v = runSq21H midModCfg_77.dims midModCfg_77.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_77.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

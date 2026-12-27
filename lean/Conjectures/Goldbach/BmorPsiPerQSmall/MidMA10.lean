import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt4
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_87 : Bmor10797aEngine.ModCfg21 :=
  ⟨87, 90, 29, [4], 7, [17, 5], 170170, 46080, 755880, 709800, 86063, 11231387447280, 200560490130, [3, 29], [19, 23, 31], [(2, 44), (5, 35), (7, 25), (11, 8), (13, 67), (17, 41), (19, 55), (23, 53), (31, 73)], 131523120, 9, 104, 0, 476000000001, 362370, 385482, 362362, 7709, 13, 3720, [(4, 300), (3, 1750), (2, 627)]⟩
def midModGroups_87 : List ℕ := [19, 20, 21, 22, 23]
def midModSlots_87 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_87 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_87 midModSlots_87) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_87 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_87.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_87.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_87.dims midModCfg_87.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_87.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_87 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_87.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_87.mBlk)
    v = runSq21H midModCfg_87.dims midModCfg_87.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_87.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_87 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_87.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_87.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_87.dims midModCfg_87.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_87.1) (truncVec21H l1_3 dT1_87.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_87 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_87.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_87.mBlk)
    v = runSq21H midModCfg_87.dims midModCfg_87.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_87.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_93 : Bmor10797aEngine.ModCfg21 :=
  ⟨93, 119, 31, [2], 15, [32, 11], 190190, 51840, 830070, 778230, 75667, 12033629407800, 200560490130, [3, 31], [17, 23, 29], [(2, 47), (5, 56), (7, 40), (11, 17), (13, 43), (17, 11), (19, 49), (23, 89), (29, 77)], 154393020, 9, 103, 0, 480000000001, 362370, 385602, 362362, 7749, 13, 3751, [(4, 1192), (3, 992)]⟩
def midModGroups_93 : List ℕ := [23, 24, 25, 26, 27, 28]
def midModSlots_93 : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_93 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_93 midModSlots_93) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_93 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_93.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_93.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_93.dims midModCfg_93.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_93.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_93 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_93.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_93.mBlk)
    v = runSq21H midModCfg_93.dims midModCfg_93.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_93.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_93 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_93.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_93.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_93.dims midModCfg_93.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_93.1) (truncVec21H l1_3 dT1_93.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_93 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_93.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_93.mBlk)
    v = runSq21H midModCfg_93.dims midModCfg_93.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_93.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

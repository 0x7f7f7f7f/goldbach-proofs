import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt5
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_55 : Bmor10797aEngine.ModCfg21 :=
  ⟨55, 56, 18, [4], 5, [12, 6], 213486, 50688, 936282, 885594, 151381, 8022419605200, 200560490130, [5, 11], [19, 29, 31], [(2, 28), (3, 37), (7, 8), (13, 17), (17, 13), (19, 29), (23, 12), (29, 19), (31, 16)], 100203180, 16, 108, 0, 445000000001, 491786, 521837, 491778, 10022, 14, 3476, [(3, 2155), (2, 1776)]⟩
def midModGroups_55 : List ℕ := [13, 14, 15, 16]
def midModSlots_55 : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_55 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_55 midModSlots_55) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_55 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_55.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_55.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_55.dims midModCfg_55.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_55.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_55 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_55.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_55.mBlk)
    v = runSq21H midModCfg_55.dims midModCfg_55.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_55.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_55 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_55.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_55.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_55.dims midModCfg_55.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_55.1) (truncVec21H l1_3 dT1_55.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_55 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_55.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_55.mBlk)
    v = runSq21H midModCfg_55.dims midModCfg_55.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_55.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_57 : Bmor10797aEngine.ModCfg21 :=
  ⟨57, 74, 19, [2], 9, [20, 2], 170170, 46080, 755880, 709800, 122403, 7220177644680, 200560490130, [3, 19], [23, 29, 31], [(2, 29), (5, 23), (7, 49), (11, 26), (13, 22), (17, 47), (23, 5), (29, 2), (31, 46)], 83543760, 17, 109, 0, 464000000001, 491786, 522650, 491778, 10293, 14, 3625, [(3, 10), (2, 3989), (1, 2280)]⟩
def midModGroups_57 : List ℕ := [17, 18, 19]
def midModSlots_57 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_57 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt5_cfg.dTile MidBkt5_cfg.skip0 MidBkt5_cfg.lenB (MidBkt5_cfg.chunkMeta.map Prod.snd) MidBkt5_banks midModGroups_57 midModSlots_57) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_57 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_57.winBase (Nat.mul 2 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_57.mBlk)
    let l1_2 := Nat.min MidBkt5_cfg.lenB len2
    v = runSq21H midModCfg_57.dims midModCfg_57.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_57.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_57 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_57.winBase (Nat.mul 4 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_57.mBlk)
    v = runSq21H midModCfg_57.dims midModCfg_57.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_57.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_57 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_57.winBase (Nat.mul 3 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_57.mBlk)
    let l1_3 := Nat.min MidBkt5_cfg.lenB len3
    v = runCyc21H midModCfg_57.dims midModCfg_57.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_57.1) (truncVec21H l1_3 dT1_57.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_57 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_57.winBase (Nat.mul 6 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_57.mBlk)
    v = runSq21H midModCfg_57.dims midModCfg_57.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_57.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

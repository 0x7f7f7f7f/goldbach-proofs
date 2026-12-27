import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt4
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_53 : Bmor10797aEngine.ModCfg21 :=
  ⟨53, 0, 18, [], 26, [2], 510510, 92160, 2776560, 2684400, 327497, 10629705976890, 10629705976890, [], [19, 23, 29, 31], [(2, 27), (3, 18), (5, 32), (7, 38), (11, 29), (13, 49), (17, 25), (19, 14), (23, 30), (29, 11), (31, 12)], 289430880, 25, 254, 0, 491000000001, 362370, 385923, 362362, 7856, 13, 3836, [(2, 2542), (1, 2767)]⟩
def midModGroups_53 : List ℕ := [0, 1, 2, 3, 4]
def midModSlots_53 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_53 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_53 midModSlots_53) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_53 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_53.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_53.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_53.dims midModCfg_53.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_53.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_53 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_53.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_53.mBlk)
    v = runSq21H midModCfg_53.dims midModCfg_53.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_53.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_53 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_53.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_53.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_53.dims midModCfg_53.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_53.1) (truncVec21H l1_3 dT1_53.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_53 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_53.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_53.mBlk)
    v = runSq21H midModCfg_53.dims midModCfg_53.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_53.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_65 : Bmor10797aEngine.ModCfg21 :=
  ⟨65, 18, 22, [4], 6, [8, 3], 227766, 53760, 1001700, 947940, 189221, 9626903526240, 200560490130, [5, 13], [19, 23, 31], [(2, 33), (3, 22), (7, 28), (11, 6), (17, 23), (19, 24), (23, 17), (29, 9), (31, 21)], 126726600, 12, 104, 0, 450000000001, 362370, 384672, 362362, 7439, 13, 3515, [(2, 2746), (1, 1942)]⟩
def midModGroups_65 : List ℕ := [4, 5, 6, 7, 8]
def midModSlots_65 : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_65 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_65 midModSlots_65) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_65 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_65.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_65.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_65.dims midModCfg_65.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_65.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_65 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_65.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_65.mBlk)
    v = runSq21H midModCfg_65.dims midModCfg_65.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_65.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_65 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_65.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_65.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_65.dims midModCfg_65.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_65.1) (truncVec21H l1_3 dT1_65.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_65 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_65.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_65.mBlk)
    v = runSq21H midModCfg_65.dims midModCfg_65.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_65.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt4
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_99 : Bmor10797aEngine.ModCfg21 :=
  ⟨99, 150, 33, [2], 15, [10, 2], 293930, 82944, 1430848, 1347904, 2969, 12033629407800, 200560490130, [3, 11], [23, 29, 31], [(2, 50), (5, 20), (7, 85), (13, 61), (17, 35), (19, 73), (23, 56), (29, 41), (31, 16)], 283307904, 10, 114, 0, 463000000001, 362370, 385080, 362362, 7575, 13, 3617, [(4, 1042), (3, 1134)]⟩
def midModGroups_99 : List ℕ := [28, 29, 30, 31, 32, 33]
def midModSlots_99 : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_99 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt4_cfg.dTile MidBkt4_cfg.skip0 MidBkt4_cfg.lenB (MidBkt4_cfg.chunkMeta.map Prod.snd) MidBkt4_banks midModGroups_99 midModSlots_99) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_99 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_99.winBase (Nat.mul 2 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_99.mBlk)
    let l1_2 := Nat.min MidBkt4_cfg.lenB len2
    v = runSq21H midModCfg_99.dims midModCfg_99.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_99.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_99 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_99.winBase (Nat.mul 4 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_99.mBlk)
    v = runSq21H midModCfg_99.dims midModCfg_99.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_99.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_99 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_99.winBase (Nat.mul 3 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_99.mBlk)
    let l1_3 := Nat.min MidBkt4_cfg.lenB len3
    v = runCyc21H midModCfg_99.dims midModCfg_99.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_99.1) (truncVec21H l1_3 dT1_99.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_99 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_99.winBase (Nat.mul 6 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_99.mBlk)
    v = runSq21H midModCfg_99.dims midModCfg_99.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_99.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

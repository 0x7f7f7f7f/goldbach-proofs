import Conjectures.Goldbach.BmorPsiPerQSmall.MidBkt3
import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

def midModCfg_59 : Bmor10797aEngine.ModCfg21 :=
  ⟨59, 0, 20, [], 29, [2], 510510, 92160, 2776560, 2684400, 60569, 11833068917670, 11833068917670, [], [19, 23, 29, 31], [(2, 30), (3, 20), (5, 12), (7, 17), (11, 43), (13, 50), (17, 7), (19, 28), (23, 18), (29, 57), (31, 40)], 322196640, 16, 245, 0, 497000000001, 336484, 358519, 336476, 7350, 13, 3883, [(3, 17), (2, 2847), (1, 1600)]⟩
def midModGroups_59 : List ℕ := [0, 1, 2, 3, 4]
def midModSlots_59 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_59 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt3_cfg.dTile MidBkt3_cfg.skip0 MidBkt3_cfg.lenB (MidBkt3_cfg.chunkMeta.map Prod.snd) MidBkt3_banks midModGroups_59 midModSlots_59) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_59 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_59.winBase (Nat.mul 2 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_59.mBlk)
    let l1_2 := Nat.min MidBkt3_cfg.lenB len2
    v = runSq21H midModCfg_59.dims midModCfg_59.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_59.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_59 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_59.winBase (Nat.mul 4 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_59.mBlk)
    v = runSq21H midModCfg_59.dims midModCfg_59.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_59.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_59 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_59.winBase (Nat.mul 3 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_59.mBlk)
    let l1_3 := Nat.min MidBkt3_cfg.lenB len3
    v = runCyc21H midModCfg_59.dims midModCfg_59.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_59.1) (truncVec21H l1_3 dT1_59.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_59 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_59.winBase (Nat.mul 6 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_59.mBlk)
    v = runSq21H midModCfg_59.dims midModCfg_59.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_59.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_61 : Bmor10797aEngine.ModCfg21 :=
  ⟨61, 20, 20, [], 30, [2], 510510, 92160, 2776560, 2684400, 502141, 12234189897930, 12234189897930, [], [19, 23, 29, 31], [(2, 31), (3, 41), (5, 49), (7, 35), (11, 50), (13, 47), (17, 18), (19, 45), (23, 8), (29, 40), (31, 2)], 333118560, 12, 241, 0, 498000000001, 336484, 358546, 336476, 7359, 13, 3891, [(3, 534), (2, 2826), (1, 100)]⟩
def midModGroups_61 : List ℕ := [4, 5, 6, 7, 8, 9]
def midModSlots_61 : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_61 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt3_cfg.dTile MidBkt3_cfg.skip0 MidBkt3_cfg.lenB (MidBkt3_cfg.chunkMeta.map Prod.snd) MidBkt3_banks midModGroups_61 midModSlots_61) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_61 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_61.winBase (Nat.mul 2 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_61.mBlk)
    let l1_2 := Nat.min MidBkt3_cfg.lenB len2
    v = runSq21H midModCfg_61.dims midModCfg_61.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_61.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_61 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_61.winBase (Nat.mul 4 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_61.mBlk)
    v = runSq21H midModCfg_61.dims midModCfg_61.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_61.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_61 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_61.winBase (Nat.mul 3 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_61.mBlk)
    let l1_3 := Nat.min MidBkt3_cfg.lenB len3
    v = runCyc21H midModCfg_61.dims midModCfg_61.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_61.1) (truncVec21H l1_3 dT1_61.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_61 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_61.winBase (Nat.mul 6 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_61.mBlk)
    v = runSq21H midModCfg_61.dims midModCfg_61.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_61.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

def midModCfg_105 : Bmor10797aEngine.ModCfg21 :=
  ⟨105, 89, 35, [2, 2], 6, [29, 34, 2], 111826, 42240, 429044, 386804, 110761, 9626903526240, 200560490130, [3, 5, 7], [19, 29, 31], [(2, 53), (11, 86), (13, 97), (17, 68), (19, 94), (23, 32), (29, 29), (31, 61)], 90099240, 11, 93, 0, 432000000001, 336484, 356653, 336476, 6728, 13, 3375, [(2, 1379), (1, 3965)]⟩
def midModGroups_105 : List ℕ := [19, 20, 21, 22, 23]
def midModSlots_105 : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT1_105 : Subtype (fun v : List ℕ =>
    v = Bmor10797aEngine.unpackModT1From21Q MidBkt3_cfg.dTile MidBkt3_cfg.skip0 MidBkt3_cfg.lenB (MidBkt3_cfg.chunkMeta.map Prod.snd) MidBkt3_banks midModGroups_105 midModSlots_105) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT2_105 : Subtype (fun v : List ℕ =>
    let len2 := Nat.add (Nat.sub midModCfg_105.winBase (Nat.mul 2 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_105.mBlk)
    let l1_2 := Nat.min MidBkt3_cfg.lenB len2
    v = runSq21H midModCfg_105.dims midModCfg_105.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 dT1_105.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT4_105 : Subtype (fun v : List ℕ =>
    let len4 := Nat.add (Nat.sub midModCfg_105.winBase (Nat.mul 4 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_105.mBlk)
    v = runSq21H midModCfg_105.dims midModCfg_105.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 dT2_105.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT3_105 : Subtype (fun v : List ℕ =>
    let len3 := Nat.add (Nat.sub midModCfg_105.winBase (Nat.mul 3 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_105.mBlk)
    let l1_3 := Nat.min MidBkt3_cfg.lenB len3
    v = runCyc21H midModCfg_105.dims midModCfg_105.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 dT2_105.1) (truncVec21H l1_3 dT1_105.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
noncomputable def dT6_105 : Subtype (fun v : List ℕ =>
    let len6 := Nat.add (Nat.sub midModCfg_105.winBase (Nat.mul 6 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_105.mBlk)
    v = runSq21H midModCfg_105.dims midModCfg_105.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 dT3_105.1)) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl

end Conjectures.Goldbach.BmorPsiPerQSmall
end

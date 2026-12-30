import Conjectures.Bsd.S1P751XtrLiveScores.M04dDpBounds

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Quantitative bounds on GtrZ / Gtr:
   - Theorem 3: Gtr_ker_dim_le (kernel upper bound via layer truncation + step_ker_dim_le)
   - Theorem 4: GtrZ_image_leak_le (Z-restricted lift lower bound via C.lift_image + step_spectral_decomp)
   - Theorem 5: Gtr_lift_step + Rtr_backward_leak (explicit lift L_{r,w} from GtrZ (E r w) r into Gtr (r+1)). -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps DpCore SubtotalOps DpGraph DpConstruct DpBounds
open scoped Classical

namespace DpKerAndLift

section MainBounds
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

/-- Cardinality of `Mset S` as a residue `G.R`. -/
def cardM : G.R := res G (hnatToReal (hcard (Mset S)))

theorem cardM_nonneg : 0 ≤ cardM S :=
  res_nonneg_of_mod S.smM.2 (real_nat_nn _)

private def zeroCoordWire : WireMap (Amb S) V :=
  ⟨0, fun _ => by rw [C.act_zero_map]; exact (C.repr _ V.num).zero_mem,
      fun _ => by rw [C.act_zero_map]; exact (C.repr _ V.den).zero_mem⟩

private def truncUWire (k : Kset S) : WireMap (Amb S) (objPow (smNode S) V) :=
  tupleWireMap (smNode S)
    (fun nm => if hval (left nm) ≤ hval k then coordUWire S nm else zeroCoordWire S)
    (by
      obtain ⟨w, hw⟩ := internal_nat_le (internalComp (hval_internal (N + 1)) in_left)
        (internalConst (Node S) (B := fixed ℕ) (hval k))
      intro Q u
      obtain ⟨v, hv⟩ := legalMap_of_internal ⟨w, rfl⟩ Q u
      have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S))
        (fun _ => κ.arity (smNode S)) (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩)
      have hc := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hev
        ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op Q)
      have h0 := EnginePlot.Coherent.legal_zero (κ.allWire.legal_all (Amb S).wire Q)
        (κ.allWire.legal_all V.wire Q)
      refine κ.arrSpace.patch v hc h0 ?_ ?_
      · intro q hq; dsimp only; rw [ite_eq_left ((hw _).mp (by rwa [← congrFun hv q] at hq))]; rfl
      · intro q hq; dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact (hw _).mpr h))]; rfl)

private def truncFWire (k : Kset S) : WireMap (Amb S) (objPow (smEdge S) V) :=
  tupleWireMap (smEdge S)
    (fun e => if hval (left e) < hval k then coordFWire S e else zeroCoordWire S)
    (by
      obtain ⟨w, hw⟩ := internal_nat_lt (internalComp (hval_internal N) in_left)
        (internalConst (Edge S) (B := fixed ℕ) (hval k))
      intro Q u
      obtain ⟨v, hv⟩ := legalMap_of_internal ⟨w, rfl⟩ Q u
      have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S))
        (fun _ => κ.arity (smEdge S)) (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩)
      have hc := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hev
        ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Edge S => V.wire))).legal_all (projFWire S).op Q)
      have h0 := EnginePlot.Coherent.legal_zero (κ.allWire.legal_all (Amb S).wire Q)
        (κ.allWire.legal_all V.wire Q)
      refine κ.arrSpace.patch v hc h0 ?_ ?_
      · intro q hq; dsimp only; rw [ite_eq_left ((hw _).mp (by rwa [← congrFun hv q] at hq))]; rfl
      · intro q hq; dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact (hw _).mpr h))]; rfl)

/-- Truncation `WireMap` `truncWire S k : Amb S → Amb S` that zeroes `u(t, ·)` for `t > k` and `f(k', ·, ·)` for `k' ≥ k`. -/
def truncWire (k : Kset S) : WireMap (Amb S) (Amb S) :=
  WireMap.pair (projXWire S) (WireMap.pair (truncUWire S k) (truncFWire S k))

private theorem wireMap_comp_apply {X Y Z : C.Obj} (g : WireMap Y Z) (f : WireMap X Y) (z : X.El ⊤) :
    (g.comp f).hom z = g.hom (f.hom z) := by
  obtain ⟨p, hp, rfl⟩ := view_exists z
  refine view_eq_iff.mpr ?_
  have h : C.act (g.comp f).op p = C.act g.op (C.act f.op p) := C.act_comp g.op f.op p
  change C.act (g.comp f).op p - C.act g.op (C.act f.op p) ∈ C.repr ⊤ Z.den
  rw [h, sub_self]; exact (C.repr ⊤ Z.den).zero_mem

private theorem truncWire_projX (k : Kset S) (z : (Amb S).El ⊤) :
    projX S ((truncWire S k).hom z) = projX S z := by
  obtain ⟨p, hp, rfl⟩ := view_exists z
  refine view_eq_iff.mpr ?_
  have h1 : C.act (projXWire S).op (C.act (truncWire S k).op p) =
      C.act (Knobs.Arr.comp (projXWire S).op (truncWire S k).op) p := (C.act_comp _ _ p).symm
  have h2 : Knobs.Arr.comp (projXWire S).op (truncWire S k).op = (projXWire S).op := κ.coherent.fst_pair _ _
  rw [h1, h2, sub_self]; exact (C.repr ⊤ V.den).zero_mem

private theorem truncWire_coordU (k : Kset S) (nm : Node S) (z : (Amb S).El ⊤) :
    coordU S nm ((truncWire S k).hom z) = if hval (left nm) ≤ hval k then coordU S nm z else 0 := by
  have h1 : projU S ((truncWire S k).hom z) = (truncUWire S k).hom z := by
    obtain ⟨p, hp, rfl⟩ := view_exists z
    refine view_eq_iff.mpr ?_
    have hb : C.act (projUWire S).op (C.act (truncWire S k).op p) =
        C.act (Knobs.fst (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
            (C.act (truncWire S k).op p)) := C.act_comp _ _ _
    have hc : C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
          (C.act (truncWire S k).op p) =
        C.act (WireMap.pair (truncUWire S k) (truncFWire S k)).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
    have hd : C.act (Knobs.fst (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (WireMap.pair (truncUWire S k) (truncFWire S k)).op p) =
        C.act (truncUWire S k).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.fst_pair _ _))
    rw [hb, hc, hd, sub_self]; exact (C.repr ⊤ _).zero_mem
  have h2 : coordU S nm ((truncWire S k).hom z) =
      (evalWireMap (smNode S) V nm).hom (projU S ((truncWire S k).hom z)) :=
    wireMap_comp_apply _ _ ((truncWire S k).hom z)
  rw [h2, h1, truncUWire, tupleWireMap_eval]
  split_ifs
  · rfl
  · obtain ⟨p, hp, rfl⟩ := view_exists z
    refine view_eq_zero_iff.mpr ?_
    change C.act (0 : κ.Arr (Amb S).wire V.wire) p ∈ C.repr ⊤ V.den
    rw [C.act_zero_map]; exact (C.repr ⊤ V.den).zero_mem

private theorem truncWire_coordF (k : Kset S) (e : Edge S) (z : (Amb S).El ⊤) :
    coordF S e ((truncWire S k).hom z) = if hval (left e) < hval k then coordF S e z else 0 := by
  have h1 : projF S ((truncWire S k).hom z) = (truncFWire S k).hom z := by
    obtain ⟨p, hp, rfl⟩ := view_exists z
    refine view_eq_iff.mpr ?_
    have hb : C.act (projFWire S).op (C.act (truncWire S k).op p) =
        C.act (Knobs.snd (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
            (C.act (truncWire S k).op p)) := C.act_comp _ _ _
    have hc : C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
          (C.act (truncWire S k).op p) =
        C.act (WireMap.pair (truncUWire S k) (truncFWire S k)).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
    have hd : C.act (Knobs.snd (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (WireMap.pair (truncUWire S k) (truncFWire S k)).op p) =
        C.act (truncFWire S k).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
    rw [hb, hc, hd, sub_self]; exact (C.repr ⊤ _).zero_mem
  have h2 : coordF S e ((truncWire S k).hom z) =
      (evalWireMap (smEdge S) V e).hom (projF S ((truncWire S k).hom z)) :=
    wireMap_comp_apply _ _ ((truncWire S k).hom z)
  rw [h2, h1, truncFWire, tupleWireMap_eval]
  split_ifs
  · rfl
  · obtain ⟨p, hp, rfl⟩ := view_exists z
    refine view_eq_zero_iff.mpr ?_
    change C.act (0 : κ.Arr (Amb S).wire V.wire) p ∈ C.repr ⊤ V.den
    rw [C.act_zero_map]; exact (C.repr ⊤ V.den).zero_mem

/-- Single-step kernel growth:
    `dim (Gtr (k + 1) ⊓ ker projX) - dim (Gtr k ⊓ ker projX) ≤ 2 * cardM S * S.stepCompErr k`. -/
theorem Gtr_ker_step_le (k : Kset S) :
    (Gtr S (hFinSucc k) ⊓ ker (projX S)).dim - (Gtr S (hFinCast k) ⊓ ker (projX S)).dim ≤
      2 * cardM S * S.stepCompErr k := by
  let K1 := Gtr S (hFinSucc k) ⊓ ker (projX S)
  let K0 := Gtr S (hFinCast k) ⊓ ker (projX S)
  have hrank := dim_inf_ker_add_image (truncWire S k).hom K1
  -- 1. `(truncWire S k).hom.image K1 ≤ K0`!
  have him_le : (truncWire S k).hom.image K1 ≤ K0 := by
    apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
    obtain ⟨hg, hkx⟩ := Sub.mem_inf.mp hz
    obtain ⟨_, hU, hF, heq1, hout, hin⟩ := (mem_GtrZ S).mp hg
    rw [Hom.mem_preimage]
    have hpx : projX S ((truncWire S k).hom z) = projX S z := truncWire_projX S k z
    have hcu (nm : Node S) : coordU S nm ((truncWire S k).hom z) =
        if hval (left nm) ≤ hval k then coordU S nm z else 0 := truncWire_coordU S k nm z
    have hcf (e : Edge S) : coordF S e ((truncWire S k).hom z) =
        if hval (left e) < hval k then coordF S e z else 0 := truncWire_coordF S k e z
    have hsub_match (p : IPred (Edge S)) (hp_lt : ∀ e : Edge S, Truth (ieval p e) → hval (left e) < hval k) :
        (subtotalWireMap (smEdge S) V p).hom (projF S ((truncWire S k).hom z)) =
        (subtotalWireMap (smEdge S) V p).hom (projF S z) := by
      obtain ⟨pf1, hpf1, he1⟩ := view_exists (projF S ((truncWire S k).hom z))
      obtain ⟨pf2, hpf2, he2⟩ := view_exists (projF S z)
      rw [← he1, ← he2]; change V.view _ _ = V.view _ _; rw [view_eq_iff, ← C.act_sub]
      have hW_E : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      have hleg : LegalFam (fun e : Edge S => if Truth (ieval p e) then V.den else V.num) := by
        intro Q u; obtain ⟨v, hv⟩ := legalMap_of_internal ⟨p, rfl⟩ Q u
        exact C.zoneSpace.patch v ((C.zoneAll _).legal_all V.den Q) ((C.zoneAll _).legal_all V.num Q)
          (fun q hq => by dsimp only; rw [ite_eq_left (by rwa [← congrFun hv q] at hq)])
          (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact h))])
      refine zone_image_subtotal_mask_le (smEdge S) hleg p V.den (fun e he => by rw [ite_eq_left he])
        ⊤ ((C.repr_image _ _ _).mpr ⟨pf1 - pf2, ?_, rfl⟩)
      refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hleg (pf1 - pf2)).mpr fun e => ?_
      have hsub_act : C.act (Knobs.eval (fun _ : Edge S => V.wire) e) (pf1 - pf2) =
          C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf1 -
          C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf2 := C.act_sub _ pf1 pf2
      rw [hsub_act]
      split_ifs with he
      · have h1 := hcf e; rw [ite_eq_left (hp_lt e he)] at h1
        have hev1 : coordF S e ((truncWire S k).hom z) = (evalWireMap (smEdge S) V e).hom (projF S ((truncWire S k).hom z)) :=
          wireMap_comp_apply _ _ ((truncWire S k).hom z)
        have hev2 : coordF S e z = (evalWireMap (smEdge S) V e).hom (projF S z) :=
          wireMap_comp_apply _ _ z
        rw [hev1, hev2, ← he1, ← he2] at h1
        exact view_eq_iff.mp h1
      · have hN_E : LegalFam (fun _ : Edge S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
        have hp1 : pf1 ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
          (congrArg (fun Z => pf1 ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp hpf1
        have hp2 : pf2 ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
          (congrArg (fun Z => pf2 ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp hpf2
        exact (C.repr ⊤ V.num).sub_mem
          ((C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf1).mp hp1 e)
          ((C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf2).mp hp2 e)
    refine Sub.mem_inf.mpr ⟨(mem_GtrZ S).mpr ⟨sub_mem_top _, fun nm => ?_, fun e => ?_, ?_, fun km hlt => ?_, fun km hlt => ?_⟩,
      (mem_ker (projX S)).mpr (hpx.trans ((mem_ker (projX S)).mp hkx))⟩
    · rw [hcu nm, hFinCast_val k]
      by_cases hle : hval (left nm) ≤ hval k
      · rw [ite_eq_left hle]
        by_cases hm : |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R
        · rw [ite_eq_left ⟨hle, hm⟩]; exact sub_mem_top _
        · rw [ite_eq_right (fun h => hm h.2)]
          have hu := hU nm
          rw [ite_eq_right (fun h => hm h.2)] at hu
          exact hu
      · rw [ite_eq_right hle, ite_eq_right (fun h => hle h.1)]; exact sub_mem_zero _
    · rw [hcf e, hFinCast_val k]
      by_cases hlt : hval (left e) < hval k
      · rw [ite_eq_left hlt]
        have hlt_s : hval (left e) < hval (hFinSucc k) := by
          rw [hFinSucc_val k]; exact hlt.trans (nat_lt_succ _)
        have h1 := hF e
        by_cases hm : |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
        · rw [ite_eq_left ⟨hlt, hm⟩]; rwa [ite_eq_left ⟨hlt_s, hm⟩] at h1
        · rw [ite_eq_right (fun h => hm h.2)]; rwa [ite_eq_right (fun h => hm h.2)] at h1
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1)]; exact sub_mem_zero _
    · rw [hcu, left_zip, hFinZero_val N, ite_eq_left (nat_zero_le _), hpx]; exact heq1
    · rw [hFinCast_val k] at hlt
      have hlt_s : hval (left km) < hval (hFinSucc k) := by rw [hFinSucc_val k]; exact hlt.trans (nat_lt_succ _)
      rw [hcu, left_zip, hFinCast_val, ite_eq_left hlt.le,
        hsub_match (ieval (outPred S) km) (fun e he => by rw [((truth_outPred S km e).mp he).1]; exact hlt)]
      exact hout km hlt_s
    · rw [hFinCast_val k] at hlt
      have hlt_s : hval (left km) < hval (hFinSucc k) := by rw [hFinSucc_val k]; exact hlt.trans (nat_lt_succ _)
      have hle_k : hval (hFinSucc (left km)) ≤ hval k := by
        rw [hFinSucc_val]; exact nat_succ_le_of_lt hlt
      rw [hcu, left_zip, ite_eq_left hle_k,
        hsub_match (ieval (inPred S) km) (fun e he => by rw [((truth_inPred S km e).mp he).1]; exact hlt)]
      exact hin km hlt_s
  -- 2. Bound `(K1 ⊓ ker (truncWire S k).hom).dim ≤ 2 * cardM S * S.stepCompErr k`!
  -- Extract layer-`k` edge map `extK : WireMap (Amb S) (objPow S.smM (objPow S.smV V))`!
  -- On `K1 ⊓ ker (truncWire S k).hom`:
  -- - `extK` is INJECTIVE (because `x = 0`, all `u(t, m) = 0` for `t ≤ k`, all `f(k', ·) = 0` for `k' ≠ k`,
  --   and `u(k + 1, m') = subtotal (inPred (k, m')) f` is uniquely determined by `f(k, ·, ·)`!).
  -- - `extK` maps `K1 ⊓ ker (truncWire S k).hom` into `subPi S.smM (fun m => subPi S.smV (S.E k) ⊓ ker (codiagHom S.smV V))`!
  -- Therefore `(K1 ⊓ ker (truncWire S k).hom).dim ≤ ∑_{m ∈ Mset} (subPi S.smV (S.E k) ⊓ ker codiag).dim ≤ cardM * (2 * stepCompErr k)`!
  let fiberObj : C.Obj := objPow S.smV V
  let extM (m : Mset S) : WireMap (Amb S) fiberObj :=
    tupleWireMap S.smV (fun v => coordFWire S (zip k (zip m v))) (by
      intro Q u
      have hidx : IsInternal (A := Q.obj) (B := Edge S) (fun q => zip k (zip m (ieval u q))) :=
        zip_internal (internalConst Q.obj k) (zip_internal (internalConst Q.obj m) ⟨u, rfl⟩)
      have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S))
        (fun _ => κ.arity (smEdge S)) (row_const V.wire) (boxedU_of_internal hidx)
      exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projFWire S).op Q))
  let extK : WireMap (Amb S) (objPow S.smM fiberObj) :=
    tupleWireMap S.smM extM (by
      intro Q u
      apply EnginePlot.Coherent.legal_tuple (κ.allWire.legal_all _ Q) (indexPlot_const Q (Vset S))
        (fun _ => κ.arity S.smV) (row_const V.wire)
      intro P v kv hkv
      by_cases hne : Nonempty P
      · obtain ⟨p0⟩ := hne
        obtain ⟨ka, hka⟩ := hkv.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, kv p = ieval ka p := fun p => payload_inj (hka p)
        have hidx : IsInternal (A := P.obj) (B := Edge S)
            (fun p => zip k (zip (ieval u (ieval v p)) (kv p))) := by
          have : (fun p : P => zip k (zip (ieval u (ieval v p)) (kv p))) =
              fun p => zip k (zip (ieval u (ieval v p)) (ieval ka p)) := funext fun p => by rw [hkeq p]
          rw [this]
          exact zip_internal (internalConst P.obj k) (zip_internal (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩) ⟨ka, rfl⟩)
        have hev := EnginePlot.Coherent.legal_eval (indexPlot_const P (Edge S))
          (fun _ => κ.arity (smEdge S)) (row_const V.wire) (boxedU_of_internal hidx)
        exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
          (κ.allWire.legal_all _ P) hev ((κ.allArr _ _).legal_all (projFWire S).op P)
      · exact κ.arrSpace.empty hne _)
  let kerFiber : fiberObj.Sub :=
    subPi S.smV (HXSysGlobal.Obj.legal_const V) (S.E k) (S.legal_E k) ⊓ ker (codiagHom S.smV V)
  let target : (objPow S.smM fiberObj).Sub :=
    subPi S.smM (HXSysGlobal.Obj.legal_const fiberObj) (fun _ => kerFiber) (fun Q _ => (C.zoneAll _).legal_all kerFiber.zone Q)
  have hker_inj : (K1 ⊓ ker (truncWire S k).hom) ⊓ ker extK.hom = ⊥ := by
    apply bot_unique; apply sub_le_iff_top.mpr; intro z hz
    obtain ⟨h1, hke⟩ := Sub.mem_inf.mp hz
    obtain ⟨h2, hkt⟩ := Sub.mem_inf.mp h1
    obtain ⟨hg, hkx⟩ := Sub.mem_inf.mp h2
    obtain ⟨_, hU, hF, _, _, hin⟩ := (mem_GtrZ S).mp hg
    have hx0 : projX S z = 0 := (mem_ker (projX S)).mp hkx
    have ht0 : (truncWire S k).hom z = 0 := (mem_ker _).mp hkt
    have he0 : extK.hom z = 0 := (mem_ker _).mp hke
    -- First show `projF S z = 0`:
    have hF0 : projF S z = 0 := by
      obtain ⟨pf, hpf, hef⟩ := view_exists (projF S z)
      rw [← hef, view_eq_zero_iff]
      have hW_E : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      have hD_E : LegalFam (fun _ : Edge S => V.den) := fun Q _ => (C.zoneAll _).legal_all V.den Q
      refine (congrArg (fun Z => pf ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piDen_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mpr ?_
      refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hD_E pf).mpr fun e => ?_
      have hcf0 : coordF S e z = 0 := by
        rcases lt_trichotomy (hval (left e)) (hval k) with hlt | heq | hgt
        · -- `hval (left e) < hval k`: comes from `truncWire S k z = 0`!
          have h1 : coordF S e ((truncWire S k).hom z) = 0 := by rw [ht0, Hom.apply_zero]
          have h2 : coordF S e ((truncWire S k).hom z) = coordF S e z := by
            rw [truncWire_coordF S k e z, ite_eq_left hlt]
          exact h2.symm.trans h1
        · -- `hval (left e) = hval k`: comes from `extK z = 0`!
          have hk_eq : left e = k := hFin_val_inj heq
          have hev1 : (evalWireMap S.smM fiberObj (left (right e))).hom (extK.hom z) = (extM (left (right e))).hom z :=
            tupleWireMap_eval _ _ _ (left (right e)) z
          have hev2 : (evalWireMap S.smV V (right (right e))).hom ((extM (left (right e))).hom z) =
              coordF S (zip k (zip (left (right e)) (right (right e)))) z :=
            tupleWireMap_eval _ _ _ (right (right e)) z
          have hz0 : (evalWireMap S.smV V (right (right e))).hom
              ((evalWireMap S.smM fiberObj (left (right e))).hom (extK.hom z)) = 0 := by
            rw [he0, Hom.apply_zero, Hom.apply_zero]
          have h1 : coordF S (zip k (zip (left (right e)) (right (right e)))) z = 0 :=
            hev2.symm.trans ((congrArg (fun y => (evalWireMap S.smV V (right (right e))).hom y) hev1.symm).trans hz0)
          have he_eq : zip k (zip (left (right e)) (right (right e))) = e := by
            rw [← hk_eq, prod_eta, prod_eta]
          rwa [he_eq] at h1
        · -- `hval (left e) > hval k`: `¬ (hval (left e) < hval k + 1)`, so `hF e` gives `0`!
          have hnot : ¬ (hval (left e) < hval (hFinSucc k)) := by
            rw [hFinSucc_val k]; exact not_lt.mpr (nat_succ_le_of_lt hgt)
          have h1 := hF e; rw [ite_eq_right (fun h => hnot h.1)] at h1; exact sub_mem_bot.mp h1
      have h3 : (evalWireMap (smEdge S) V e).hom (projF S z) = 0 :=
        (wireMap_comp_apply (evalWireMap (smEdge S) V e) (projFWire S) z).symm.trans hcf0
      rw [← hef] at h3; exact view_eq_zero_iff.mp h3
    -- Next show `projU S z = 0`:
    have hU0 : projU S z = 0 := by
      obtain ⟨pu, hpu, heu⟩ := view_exists (projU S z)
      rw [← heu, view_eq_zero_iff]
      have hW_N : LegalFam (fun _ : Node S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      have hD_N : LegalFam (fun _ : Node S => V.den) := fun Q _ => (C.zoneAll _).legal_all V.den Q
      refine (congrArg (fun Z => pu ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piDen_eq (smNode S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mpr ?_
      refine (C.repr_pi (s := ⊤) (smNode S) (smNode S) hW_N hD_N pu).mpr fun nm => ?_
      have hcu0 : coordU S nm z = 0 := by
        rcases le_or_gt (hval (left nm)) (hval k) with hle | hgt
        · have h1 : coordU S nm ((truncWire S k).hom z) = 0 := by rw [ht0, Hom.apply_zero]
          have h2 : coordU S nm ((truncWire S k).hom z) = coordU S nm z := by
            rw [truncWire_coordU S k nm z, ite_eq_left hle]
          exact h2.symm.trans h1
        · by_cases heq : hval (left nm) = hval (hFinSucc k)
          · have hl_eq : left nm = hFinSucc k := hFin_val_inj heq
            have hi := hin (zip k (right nm)) (by rw [left_zip, hFinSucc_val k]; exact nat_lt_succ _)
            simp only [left_zip, right_zip] at hi
            have hi' : coordU S (zip (hFinSucc k) (right nm)) z =
                (subtotalWireMap (smEdge S) V (ieval (inPred S) (zip k (right nm)))).hom (projF S z) := hi
            rw [← prod_eta nm, hl_eq, hi', hF0, Hom.apply_zero]
          · have hnot : ¬ (hval (left nm) ≤ hval (hFinSucc k)) := fun hle' => by
              have hge : hval (hFinSucc k) ≤ hval (left nm) := by rw [hFinSucc_val k]; exact nat_succ_le_of_lt hgt
              exact heq (le_antisymm hle' hge)
            have h1 := hU nm; rw [ite_eq_right (fun h => hnot h.1)] at h1; exact sub_mem_bot.mp h1
      have h3 : (evalWireMap (smNode S) V nm).hom (projU S z) = 0 :=
        (wireMap_comp_apply (evalWireMap (smNode S) V nm) (projUWire S) z).symm.trans hcu0
      rw [← heu] at h3; exact view_eq_zero_iff.mp h3
    apply sub_mem_bot.mpr; apply prod_ext
    · change projX S z = projX S 0; rw [hx0, Hom.apply_zero]
    · apply prod_ext
      · have h1 : pairFst (pairSnd z) = projU S z :=
          (wireMap_comp_apply (WireMap.fst (objPow (smNode S) V) (objPow (smEdge S) V))
            (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))) z).symm
        have h2 : pairFst (pairSnd (0 : (Amb S).El ⊤)) = projU S 0 :=
          (wireMap_comp_apply (WireMap.fst (objPow (smNode S) V) (objPow (smEdge S) V))
            (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))) 0).symm
        rw [h1, h2, hU0, Hom.apply_zero]
      · have h1 : pairSnd (pairSnd z) = projF S z :=
          (wireMap_comp_apply (WireMap.snd (objPow (smNode S) V) (objPow (smEdge S) V))
            (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))) z).symm
        have h2 : pairSnd (pairSnd (0 : (Amb S).El ⊤)) = projF S 0 :=
          (wireMap_comp_apply (WireMap.snd (objPow (smNode S) V) (objPow (smEdge S) V))
            (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))) 0).symm
        rw [h1, h2, hF0, Hom.apply_zero]
  have hker_im : extK.hom.image (K1 ⊓ ker (truncWire S k).hom) ≤ target := by
    apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
    obtain ⟨h1, hkt⟩ := Sub.mem_inf.mp hz
    obtain ⟨hg, _⟩ := Sub.mem_inf.mp h1
    obtain ⟨_, _, hF, _, hout, _⟩ := (mem_GtrZ S).mp hg
    have ht0 : (truncWire S k).hom z = 0 := (mem_ker _).mp hkt
    rw [Hom.mem_preimage]
    obtain ⟨pe, hpe, hee⟩ := view_exists (extK.hom z)
    rw [← hee, Sub.view_mem]
    change pe ∈ C.repr ⊤ (C.piZone S.smM (fun _ => kerFiber.zone))
    have hW_M : LegalFam (fun _ : Mset S => fiberObj.wire) := fun Q _ => κ.allWire.legal_all fiberObj.wire Q
    have hK_M : LegalFam (fun _ : Mset S => kerFiber.zone) := fun Q _ => (C.zoneAll _).legal_all kerFiber.zone Q
    have hN_M : LegalFam (fun _ : Mset S => fiberObj.num) := fun Q _ => (C.zoneAll _).legal_all fiberObj.num Q
    have hpe_pi : pe ∈ C.repr ⊤ (C.piZone S.smM (fun _ => fiberObj.num)) :=
      (congrArg (fun Z => pe ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq S.smM (fun _ => fiberObj) (HXSysGlobal.Obj.legal_const fiberObj))).mp hpe
    refine (C.repr_pi (s := ⊤) S.smM S.smM hW_M hK_M pe).mpr fun m => ?_
    have hm_mem : C.act (Knobs.eval (fun _ : Mset S => fiberObj.wire) m) pe ∈ C.repr ⊤ fiberObj.num :=
      (C.repr_pi (s := ⊤) S.smM S.smM hW_M hN_M pe).mp hpe_pi m
    have hm_eq : fiberObj.view (C.act (Knobs.eval (fun _ : Mset S => fiberObj.wire) m) pe) hm_mem = (extM m).hom z := by
      have h1 : (evalWireMap S.smM fiberObj m).hom (extK.hom z) = (extM m).hom z := by
        dsimp only [extK]; exact tupleWireMap_eval _ _ _ m z
      rwa [← hee] at h1
    refine (Sub.view_mem kerFiber hm_mem).mp ?_
    rw [hm_eq]
    refine Sub.mem_inf.mpr ⟨?_, ?_⟩
    · -- `(extM m).hom z ∈ subPi S.smV (S.E k)`:
      obtain ⟨pm, hpm, hem⟩ := view_exists ((extM m).hom z)
      rw [← hem, Sub.view_mem]
      change pm ∈ C.repr ⊤ (C.piZone S.smV (fun v => (S.E k v).zone))
      have hW_V : LegalFam (fun _ : Vset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      have hN_V : LegalFam (fun _ : Vset S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
      have hpm_pi : pm ∈ C.repr ⊤ (C.piZone S.smV (fun _ => V.num)) :=
        (congrArg (fun Z => pm ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq S.smV (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp hpm
      refine (C.repr_pi (s := ⊤) S.smV S.smV hW_V (S.legal_E k) pm).mpr fun v => ?_
      have hv_mem : C.act (Knobs.eval (fun _ : Vset S => V.wire) v) pm ∈ C.repr ⊤ V.num :=
        (C.repr_pi (s := ⊤) S.smV S.smV hW_V hN_V pm).mp hpm_pi v
      have hv_eq : V.view (C.act (Knobs.eval (fun _ : Vset S => V.wire) v) pm) hv_mem = coordF S (zip k (zip m v)) z := by
        have h1 : (evalWireMap S.smV V v).hom ((extM m).hom z) = coordF S (zip k (zip m v)) z := by
          dsimp only [extM]; exact tupleWireMap_eval _ _ _ v z
        rwa [← hem] at h1
      refine (Sub.view_mem (S.E k v) hv_mem).mp ?_
      rw [hv_eq]
      have hfe := hF (zip k (zip m v))
      simp only [left_zip, right_zip] at hfe
      split_ifs at hfe
      · exact (Sub.mem_inf.mp hfe).2
      · have h0 : coordF S (zip k (zip m v)) z = 0 := sub_mem_bot.mp hfe
        rw [h0]; exact sub_mem_zero _
    · -- `(extM m).hom z ∈ ker (codiagHom S.smV V)`:
      -- `codiag ((extM m).hom z) = subtotal (outPred (k, m)) (projF S z) = coordU (cast k, m) z = 0` (from `truncWire S k z = 0`)!
      rw [HomOps.mem_ker]
      have hcu0 : coordU S (zip (hFinCast k) m) z = 0 := by
        have h1 : coordU S (zip (hFinCast k) m) ((truncWire S k).hom z) = 0 := by rw [ht0, Hom.apply_zero]
        have h2 : coordU S (zip (hFinCast k) m) ((truncWire S k).hom z) = coordU S (zip (hFinCast k) m) z := by
          rw [truncWire_coordU S k (zip (hFinCast k) m) z, left_zip, hFinCast_val k, ite_eq_left le_rfl]
        exact h2.symm.trans h1
      have ho := hout (zip k m) (by rw [left_zip, hFinSucc_val k]; exact nat_lt_succ _)
      simp only [left_zip, right_zip] at ho
      have ho' : 0 = (subtotalWireMap (smEdge S) V (ieval (outPred S) (zip k m))).hom (projF S z) := hcu0.symm.trans ho
      -- Use `act_subtotal_pullback_inj` along `v ↦ zip k (zip m v)` to equate `codiag ((extM m).hom z)` with `subtotal (outPred (k, m)) (projF S z)`!
      obtain ⟨ι, hι_fun⟩ :=
        zip_internal (internalConst (Vset S) k) (zip_internal (internalConst (Vset S) m) (internalId (Vset S)))
      have hι : ∀ v, ieval ι v = zip k (zip m v) := fun v => (congrFun hι_fun v).symm
      have hι_inj : Function.Injective (ieval ι) := fun a b hab => by
        rw [hι a, hι b] at hab; simpa only [right_zip] using congrArg (fun e => right (right e)) hab
      obtain ⟨pz, hpz, rfl⟩ := view_exists z
      let pf := C.act (projFWire S).op pz
      have hpf_mem : pf ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
        (congrArg (fun Z => pf ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp ((projFWire S).n hpz)
      have hpb := act_subtotal_pullback_inj S.smV (smEdge S) (C.piZone (smEdge S) (fun _ => V.num))
        ι hι_inj (ieval (outPred S) (zip k m)) (Knobs.fullIPred (Vset S))
        (fun e he => by
          obtain ⟨hk_eq, hm_eq⟩ := (truth_outPred S (zip k m) e).mp he
          rw [left_zip] at hk_eq; rw [right_zip] at hm_eq
          exact ⟨right (right e), by rw [hι, ← hk_eq, ← hm_eq, prod_eta, prod_eta]⟩)
        (fun v => ⟨fun _ => by rw [hι v, truth_outPred, left_zip, right_zip, left_zip, right_zip]; exact ⟨rfl, left_zip m v⟩,
          fun _ => truth_fullIPred v⟩)
        pf hpf_mem
      have hcod_eq : codiagHom S.smV V ((extM m).hom ((Amb S).view pz hpz)) =
          (subtotalWireMap (smEdge S) V (ieval (outPred S) (zip k m))).hom (projF S ((Amb S).view pz hpz)) := by
        refine view_eq_iff.mpr ?_
        letI : κ.Ar (Vset S) := κ.arity S.smV
        letI : κ.Ar (Edge S) := κ.arity (smEdge S)
        have hW_V : LegalFam (fun _ : Vset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
        have hleg_em : ∀ (Q : Probe) (u : Arr Q.obj (Vset S)),
            κ.arrSpace.plot (I := Q) (fun q => Law.code (coordFWire S (zip k (zip m (ieval u q)))).op) := by
          intro Q u
          have hidx : IsInternal (A := Q.obj) (B := Edge S) (fun q => zip k (zip m (ieval u q))) :=
            zip_internal (internalConst Q.obj k) (zip_internal (internalConst Q.obj m) ⟨u, rfl⟩)
          have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S))
            (fun _ => κ.arity (smEdge S)) (row_const V.wire) (boxedU_of_internal hidx)
          exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
            (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projFWire S).op Q)
        have hpin : C.act (extM m).op pz =
            C.act (Knobs.tuple (fun v : Vset S => Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v))) pf := by
          apply C.tuple_ext (s := ⊤) S.smV hW_V
          intro v
          have h1 : C.act (Knobs.eval (fun _ : Vset S => V.wire) v) (C.act (extM m).op pz) =
              C.act (coordFWire S (zip k (zip m v))).op pz :=
            (C.act_comp _ _ pz).symm.trans (congrArg (fun op => C.act op pz)
              (κ.coherent.eval_tuple (i := v) hW_V hleg_em))
          have h2 : C.act (Knobs.eval (fun _ : Vset S => V.wire) v)
                (C.act (Knobs.tuple (fun v' : Vset S => Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v'))) pf) =
              C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v)) pf :=
            (C.act_comp _ _ pf).symm.trans (congrArg (fun op => C.act op pf)
              (κ.coherent.eval_tuple (i := v) hW_V
                (fun Q u => EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
                  (row_const V.wire) (boxedU_of_internal (internalComp ⟨ι, rfl⟩ ⟨u, rfl⟩)))))
          have h3 : C.act (coordFWire S (zip k (zip m v))).op pz =
              C.act (Knobs.eval (fun _ : Edge S => V.wire) (zip k (zip m v))) pf :=
            C.act_comp _ _ pz
          exact h1.trans (h3.trans ((congrArg (fun e => C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf) (hι v).symm).trans h2.symm))
        have hact_eq : C.act (Knobs.codiag (Vset S) V.wire) (C.act (extM m).op pz) =
            C.act (Knobs.subtotal V.wire (ieval (outPred S) (zip k m))) pf :=
          (congrArg (C.act (Knobs.codiag (Vset S) V.wire)) hpin).trans
            ((C.act_comp (Knobs.subtotal V.wire (Knobs.fullIPred (Vset S)))
              (Knobs.tuple (fun v : Vset S => Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v))) pf).symm.trans hpb.symm)
        change C.act (Knobs.codiag (Vset S) V.wire) (C.act (extM m).op pz) -
            C.act (Knobs.subtotal V.wire (ieval (outPred S) (zip k m))) pf ∈ C.repr ⊤ V.den
        rw [hact_eq, sub_self]; exact (C.repr ⊤ V.den).zero_mem
      rw [hcod_eq, ← ho']
  have hker_dim : (K1 ⊓ ker (truncWire S k).hom).dim ≤ 2 * cardM S * S.stepCompErr k := by
    have hr2 := dim_inf_ker_add_image extK.hom (K1 ⊓ ker (truncWire S k).hom)
    rw [hker_inj, sub_bot_dim, zero_add] at hr2
    have h1 : (extK.hom.image (K1 ⊓ ker (truncWire S k).hom)).dim ≤ target.dim := sub_dim_mono hker_im
    have h2 : target.dim = cardM S * kerFiber.dim :=
      (subPi_dim S.smM (HXSysGlobal.Obj.legal_const fiberObj) (fun _ => kerFiber)
        (fun Q _ => (C.zoneAll _).legal_all kerFiber.zone Q)).trans (hsum_const S.smM kerFiber.dim)
    have h3 : kerFiber.dim ≤ 2 * S.stepCompErr k := step_ker_dim_le S k
    rw [← hr2]
    exact h1.trans (h2.le.trans (by nlinarith [cardM_nonneg S]))
  have h1 : ((truncWire S k).hom.image K1).dim ≤ K0.dim := sub_dim_mono him_le
  linarith

/-- **Theorem 3 (`Gtr_ker_dim_le`)**: Total kernel dimension bound and total dimension upper bound on `Gtr S r`! -/
theorem Gtr_ker_dim_le (r : Tset S) :
    (Gtr S r ⊓ ker (projX S)).dim ≤
      2 * cardM S * hsum (I := Kset S) (fun k => if hval k < hval r then S.stepCompErr k else 0) := by
  -- Telescope `t ↦ (Gtr S t ⊓ ker projX).dim` from `0` to `r` via `hsum_hFin_step`!
  let rNat := hval r
  have mr : G.Mod (hnatToReal rNat) := by
    have hle : hnatToReal rNat ≤ hnatToReal N := by
      have h1 : rNat ≤ N := hFin_val_le r
      obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ rNat N
      rw [← hfr, ← hfN] at h1 ⊢
      simp only [hnatToReal, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
    obtain ⟨n, hn⟩ := mod_iff.mp S.modN
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    rw [abs_of_nonneg (real_nat_nn _)]; exact hle.trans (le_abs_self _)
  obtain ⟨emb, hemb⟩ : ∃ emb : Arr (HFin (rNat + 1)) (Tset S), ∀ i, hval (ieval emb i) = hval i :=
    hFin_embed (by
      have h1 : rNat ≤ N := hFin_val_le r
      obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ rNat N
      rw [← hfr, ← hfN] at h1 ⊢
      rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
      change hyMap₂ (· + ·) (germ j fr) (germ j (fun _ => 1)) ≤ hyMap₂ (· + ·) (germ j fN) (germ j (fun _ => 1))
      rw [hyMap₂_germ, hyMap₂_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => Nat.succ_le_succ h))
  -- Prove `Gtr S (ieval emb i)` is `LegalFam` in `i : HFin (rNat + 1)`
  have hGtr_leg : LegalFam (fun t : Tset S => (Gtr S t).zone) := by
    intro Q u
    -- Each of the 6 factors of `Gtr S (ieval u q)` (`boxX`, `boxU`, `boxF`, `eq1`, `eq2`, `eq3`) is `Plot`!
    -- `boxU`, `boxF`, `eq2`, `eq3` use `EngineHxLaws.legalPiZoneU` + `patch_le` on `hval (left _) ≤ hval (ieval u q)`!
    have hpiU : C.zoneSpace.plot (I := Q) (fun q => Law.code
        (C.piZone (smNode S) (A := fun _ : Node S => V.wire)
          (fun nm => (if hval (left nm) ≤ hval (ieval u q) ∧ |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R
            then (⊤ : V.Sub) else ⊥).zone))) := by
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Node S)) (fun _ => smNode S)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hne : Nonempty P
        · obtain ⟨p0⟩ := hne
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have h1 := internal_nat_le
            (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩))
            (internalComp (hval_internal (N + 1)) (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩))
          have h2 := internal_int_abs_le
            (internalComp CutSeq.zsegVal_internal (internalComp in_right ⟨ka, rfl⟩))
            (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
              (internalComp hnatToInt_internal (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩)))
              (internalConst P.obj (B := fixed ℤ) R))
          obtain ⟨w, hw⟩ := internal_and_pred h1 h2
          have hw' : ∀ p, Truth (ieval w p) ↔
              hval (left (ieval ka p)) ≤ hval (ieval u (ieval v p)) ∧
              |ZSeg.val (right (ieval ka p))| ≤ hnatToInt (hval (left (ieval ka p))) * R := hw
          refine C.zoneSpace.patch w ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ?_ ?_
          · intro p hp; dsimp only; rw [hkeq p, ite_eq_left ((hw' p).mp hp)]
          · intro p hp; dsimp only; rw [hkeq p, ite_eq_right (mt (hw' p).mpr hp)]
        · exact C.zoneSpace.empty hne _
    have hpiF : C.zoneSpace.plot (I := Q) (fun q => Law.code
        (C.piZone (smEdge S) (A := fun _ : Edge S => V.wire)
          (fun e => (if hval (left e) < hval (ieval u q) ∧ |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
            then (⊤ : V.Sub) ⊓ S.E (left e) (right (right e)) else ⊥).zone))) := by
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Edge S)) (fun _ => smEdge S)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hne : Nonempty P
        · obtain ⟨p0⟩ := hne
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have h1 := internal_nat_lt
            (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
            (internalComp (hval_internal (N + 1)) (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩))
          have h2 := internal_int_abs_le
            (internalComp CutSeq.zsegVal_internal (internalComp in_left (internalComp in_right ⟨ka, rfl⟩)))
            (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
              (internalComp hnatToInt_internal (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩)))
              (internalConst P.obj (B := fixed ℤ) R))
          obtain ⟨w, hw⟩ := internal_and_pred h1 h2
          have hE : C.zoneSpace.plot (I := P) (fun p => Law.code ((⊤ : V.Sub) ⊓ S.E (left (ieval ka p)) (right (right (ieval ka p)))).zone) := by
            have hk' := internalComp in_left ⟨ka, rfl⟩
            have hv' := internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right ⟨ka, rfl⟩))
            have hnv' : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => -ZSeg.val (right (right (ieval ka p)))) := by
              obtain ⟨a, ha⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x - y)
                (internalConst P.obj (B := fixed ℤ) 0) hv'
              refine ⟨a, funext fun p => ?_⟩
              have hsub0 (z : Hy ℤ) : hyMap₂ (fun x y : ℤ => x - y) 0 z = -z := by
                obtain ⟨j, fz, rfl⟩ := hy_single_germ z
                rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm, hyMap₂_germ]
                change germ j _ = hyMap (fun x : ℤ => -x) (germ j fz)
                rw [hyMap_germ]
                exact germ_eq.mpr (Eventually.of_forall fun _ => zero_sub _)
              exact (hsub0 _).symm.trans (congrFun ha p)
            have hA := S.legalA P _ _ hk' hv'
            have hA' := S.legalA' P _ _ hk' hnv'
            have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
              (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hA hA'
            have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
              (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hp1 ((κ.allArr _ _).legal_all _ P)
            have hE0 := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
              (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hc1 ((κ.allArr _ _).legal_all _ P)
            have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) (fun _ => (⊤ : V.Sub).zone) _
              (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) ((C.zoneAll _).legal_all _ P) hE0
            have hc2 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
              (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hp2 ((κ.allArr _ _).legal_all _ P)
            exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
              (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hc2 ((κ.allArr _ _).legal_all _ P)
          have hw' : ∀ p, Truth (ieval w p) ↔
              hval (left (ieval ka p)) < hval (ieval u (ieval v p)) ∧
              |ZSeg.val (left (right (ieval ka p)))| ≤ hnatToInt (hval (left (ieval ka p))) * R := hw
          refine C.zoneSpace.patch w hE ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ?_ ?_
          · intro p hp; dsimp only; rw [hkeq p, ite_eq_left ((hw' p).mp hp)]
          · intro p hp; dsimp only; rw [hkeq p, ite_eq_right (mt (hw' p).mpr hp)]
        · exact C.zoneSpace.empty hne _
    have hpiEq : C.zoneSpace.plot (I := Q) (fun q => Law.code
        (C.piZone (smKM S) (A := fun _ : KM S => V.wire)
          (fun km => (if hval (left km) < hval (ieval u q) then (⊥ : V.Sub) else ⊤).zone))) := by
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (KM S)) (fun _ => smKM S)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hne : Nonempty P
        · obtain ⟨p0⟩ := hne
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          obtain ⟨w, hw⟩ := internal_nat_lt
            (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
            (internalComp (hval_internal (N + 1)) (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩))
          refine C.zoneSpace.patch w ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P) ?_ ?_
          · intro p hp; dsimp only; rw [hkeq p, ite_eq_left ((hw p).mp hp)]
          · intro p hp; dsimp only; rw [hkeq p, ite_eq_right (mt (hw p).mpr hp)]
        · exact C.zoneSpace.empty hne _
    -- Combine preimages (`Hom.preimage_zone`) and finite `zoneInf`s!
    have hpre_plot {Y : C.Obj} (f : Hom (Amb S) Y) {W : Q → Y.Sub}
        (hW : C.zoneSpace.plot (I := Q) (fun q => Law.code (W q).zone)) :
        C.zoneSpace.plot (I := Q) (fun q => Law.code (f.preimage (W q)).zone) := by
      have hp1 := C.legal_prodZone (fun _ => (Amb S).wire) (fun _ => Y.wire) (fun _ => (Amb S).num)
        (fun q => (W q).zone) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hW
      have hp2 := C.legal_prodZone (fun _ => Knobs.prod (Amb S).wire Y.wire) (fun _ => Knobs.prod (Amb S).wire Y.wire)
        (fun _ => f.graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hp1
      have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (Amb S).wire Y.wire))
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
      have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
      have him := C.legal_imageZone _ _ _ (fun _ => Knobs.fst (Amb S).wire Y.wire)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
      convert him using 1; funext q; congr 1; exact Hom.preimage_zone f (W q)
    have hinf_plot {A B : Q → (Amb S).Sub}
        (hA : C.zoneSpace.plot (I := Q) (fun q => Law.code (A q).zone))
        (hB : C.zoneSpace.plot (I := Q) (fun q => Law.code (B q).zone)) :
        C.zoneSpace.plot (I := Q) (fun q => Law.code (A q ⊓ B q).zone) := by
      have hp := C.legal_prodZone (fun _ => (Amb S).wire) (fun _ => (Amb S).wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hA hB
      have hc := C.legal_cutZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
        (fun _ => Knobs.sub (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
        (fun _ => Knobs.fst (Amb S).wire (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
    exact hinf_plot (hinf_plot (hinf_plot (hinf_plot (hinf_plot
      ((C.zoneAll _).legal_all ((projX S).preimage ⊤).zone Q)
      (hpre_plot (projU S) hpiU))
      (hpre_plot (projF S) hpiF))
      ((C.zoneAll _).legal_all (eq1Sub S).zone Q))
      (hpre_plot (outEqWire S).hom hpiEq))
      (hpre_plot (inEqWire S).hom hpiEq)
  have hK_leg : LegalFam (fun i : HFin (rNat + 1) => (Gtr S (ieval emb i) ⊓ ker (projX S)).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := legalMap_of_internal ⟨emb, rfl⟩ Q u
    have h1 : C.zoneSpace.plot (I := Q) (fun q => Law.code (Gtr S (ieval emb (ieval u q))).zone) := by
      have hp := hGtr_leg Q w; convert hp using 1; funext q; rw [← congrFun hw q]
    have hp := C.legal_prodZone (fun _ => (Amb S).wire) (fun _ => (Amb S).wire) _ (fun _ => (ker (projX S)).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) h1 ((C.zoneAll _).legal_all _ Q)
    have hc := C.legal_cutZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
      (fun _ => Knobs.sub (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
      (fun _ => Knobs.fst (Amb S).wire (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  have hsmR1 : G.Small (HFin (rNat + 1)) :=
    ⟨(finite_fin (rNat + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mr (mod_one G)⟩
  obtain ⟨uK, huK⟩ := FrameMetric.legalSubVal_dim (small_testable hsmR1) hK_leg
  have htel := hsum_hFin_step' mr (f := fun i => (Gtr S (ieval emb i) ⊓ ker (projX S)).dim) ⟨uK, huK⟩
  have h0 : ieval emb (hFinZero rNat) = hFinZero N := hFin_val_inj (by rw [hemb, hFinZero_val, hFinZero_val])
  have hr_eq : ieval emb (hFinLast rNat) = r := hFin_val_inj (by rw [hemb, hFinLast_val])
  have hker0 : Gtr S (hFinZero N) ⊓ ker (projX S) = ⊥ := GtrZ_zero_ker S ⊤
  rw [h0, hr_eq, hker0, sub_bot_dim, sub_zero] at htel
  rw [← htel]
  -- Embed `HFin rNat → Kset S` and bound step-by-step using `Gtr_ker_step_le`!
  obtain ⟨embK, hembK⟩ : ∃ embK : Arr (HFin rNat) (Kset S), ∀ i, hval (ieval embK i) = hval i :=
    hFin_embed (hFin_val_le r)
  have hstep_le : ∀ i : HFin rNat,
      (Gtr S (ieval emb (hFinSucc i)) ⊓ ker (projX S)).dim - (Gtr S (ieval emb (hFinCast i)) ⊓ ker (projX S)).dim ≤
      2 * cardM S * S.stepCompErr (ieval embK i) := fun i => by
    have hc : ieval emb (hFinCast i) = hFinCast (ieval embK i) :=
      hFin_val_inj (by rw [hemb, hFinCast_val, hFinCast_val, hembK])
    have hs : ieval emb (hFinSucc i) = hFinSucc (ieval embK i) :=
      hFin_val_inj (by rw [hemb, hFinSucc_val, hFinSucc_val, hembK])
    rw [hc, hs]; exact Gtr_ker_step_le S (ieval embK i)
  -- Sum over `i : HFin rNat` and compare with `hsum` over `Kset S` masked by `hval k < hval r`!
  have hsmR : G.Small (HFin rNat) := ⟨(finite_fin rNat).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mr⟩
  have hlhs_app : ∃ u, Approx (fun i : HFin rNat =>
      (Gtr S (ieval emb (hFinSucc i)) ⊓ ker (projX S)).dim - (Gtr S (ieval emb (hFinCast i)) ⊓ ker (projX S)).dim) u := by
    have hleg1 : LegalFam (fun i : HFin rNat => (Gtr S (ieval emb (hFinSucc i)) ⊓ ker (projX S)).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := legalMap_of_internal (hFinSucc_internal rNat) Q u
      have heq : (fun q => Law.code (Gtr S (ieval emb (hFinSucc (ieval u q))) ⊓ ker (projX S)).zone) =
          (fun q => Law.code (Gtr S (ieval emb (ieval w q)) ⊓ ker (projX S)).zone) :=
        funext fun q => by rw [← congrFun hw q]
      exact heq ▸ hK_leg Q w
    have hleg2 : LegalFam (fun i : HFin rNat => (Gtr S (ieval emb (hFinCast i)) ⊓ ker (projX S)).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := legalMap_of_internal (hFinCast_internal rNat) Q u
      have heq : (fun q => Law.code (Gtr S (ieval emb (hFinCast (ieval u q))) ⊓ ker (projX S)).zone) =
          (fun q => Law.code (Gtr S (ieval emb (ieval w q)) ⊓ ker (projX S)).zone) :=
        funext fun q => by rw [← congrFun hw q]
      exact heq ▸ hK_leg Q w
    obtain ⟨u1, hu1⟩ := FrameMetric.legalSubVal_dim (small_testable hsmR) hleg1
    obtain ⟨u2, hu2⟩ := FrameMetric.legalSubVal_dim (small_testable hsmR) hleg2
    exact approx_sub ⟨u1, hu1⟩ ⟨u2, hu2⟩
  have herr_app : ∃ u, Approx (fun k : Kset S => S.stepCompErr k) u := S.stepCompErr_approx
  obtain ⟨ue, hue⟩ := herr_app
  have hrhs_app : ∃ u, Approx (fun i : HFin rNat => 2 * cardM S * S.stepCompErr (ieval embK i)) u := by
    obtain ⟨w1, hw1⟩ := internalComp ⟨ue, rfl⟩ ⟨embK, rfl⟩
    obtain ⟨w2, hw2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y)
      (internalConst (HFin rNat) (B := fixed ℝ) (2 * cardM S).val) ⟨w1, rfl⟩
    refine ⟨w2, fun i => ?_⟩
    change G.Tiny (ieval w2 i - (2 * cardM S).val * (S.stepCompErr (ieval embK i)).val)
    rw [← congrFun hw2 i, ← congrFun hw1 i]
    change G.Tiny ((2 * cardM S).val * ieval ue (ieval embK i) - (2 * cardM S).val * (S.stepCompErr (ieval embK i)).val)
    rw [← mul_sub, mul_comm]
    exact tiny_mul_mod (hue (ieval embK i)) (mod_mem (2 * cardM S).property)
  have hsum_r := hsum_le hsmR hlhs_app hrhs_app hstep_le
  -- Pull `2 * cardM S` out of `hsum` and reindex `HFin rNat` to `{k : Kset S | hval k < hval r}`!
  have hreidx : hsum (I := HFin rNat) (fun i => 2 * cardM S * S.stepCompErr (ieval embK i)) =
      2 * cardM S * hsum (I := Kset S) (fun k => if hval k < hval r then S.stepCompErr k else 0) := by
    have he1 : ∃ u, Approx (fun i : HFin rNat => S.stepCompErr (ieval embK i)) u := by
      obtain ⟨w1, hw1⟩ := internalComp ⟨ue, rfl⟩ ⟨embK, rfl⟩
      exact ⟨w1, fun i => by rw [← congrFun hw1 i]; exact hue (ieval embK i)⟩
    rw [hsum_mul_left hsmR (2 * cardM S) he1]
    congr 1
    -- `hsum_{i : HFin rNat} f (embK i) = hsum_{k : Kset S} (if hval k < rNat then f k else 0)`
    exact hsum_hFin_prefix S.modN mr embK hembK ⟨ue, hue⟩
  exact hsum_r.trans_eq hreidx

theorem Gtr_dim_le (r : Tset S) :
    (Gtr S r).dim ≤ V.dim +
      2 * cardM S * hsum (I := Kset S) (fun k => if hval k < hval r then S.stepCompErr k else 0) := by
  have hr := dim_inf_ker_add_image (projX S) (Gtr S r)
  have him : ((projX S).image (Gtr S r)).dim ≤ V.dim := sub_dim_le _
  linarith [Gtr_ker_dim_le S r]

end MainBounds

end DpKerAndLift

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

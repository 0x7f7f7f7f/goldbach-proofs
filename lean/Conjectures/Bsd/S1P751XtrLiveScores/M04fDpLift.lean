import Conjectures.Bsd.S1P751XtrLiveScores.M04eDpKerAndLift

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Z-restricted lift lower bound (GtrZ_image_leak_le via C.lift_image + step_spectral_decomp),
   explicit lift wire map L_{r,w} from GtrZ (S.E r w) r into Gtr (r + 1),
   and backward containment bound Rtr_backward_leak. -/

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
open SubOps HomOps PiOps SectorOps DpCore SubtotalOps DpGraph DpConstruct DpBounds DpKerAndLift
open scoped Classical

namespace DpLift

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem abs_germ (j : Stage) (f : Sample → ℤ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap (fun z : ℤ => -z) (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

section LiftBounds
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

/-- Helper: `subLeak` of a hyperfinite intersection `subMeet` over a small index `I`. -/
theorem subLeak_subMeet_le {X : C.Obj} {I : Obj.{0}} (sm : G.Small I) (A : X.Sub)
    (B : I → X.Sub) (hB : LegalFam (fun i => (B i).zone)) :
    subLeak A (subMeet sm B hB) ≤ hsum (I := I) (fun i => subLeak A (B i)) := by
  by_cases hne : Nonempty I
  · obtain ⟨e, seg, hbij, h0, hn, hstep⟩ := exists_enum_segments sm
    let n := hcard I
    have mn : G.Mod (hnatToReal n) := sm.2
    let M : HFin (n + 1) → X.Sub := fun t =>
      subMeet sm (fun i => if Truth (ieval (ieval seg t) i) then B i else ⊤) (by
        intro Q u
        have hp : IsInternal (A := Q.obj) (B := fixed Prop) (fun q => ieval (ieval seg t) (ieval u q)) :=
          internalComp ⟨ieval seg t, rfl⟩ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := hp
        exact C.zoneSpace.patch v (hB Q u) ((C.zoneAll _).legal_all (⊤ : X.Sub).zone Q)
          (fun q hq => by dsimp only; rw [ite_eq_left (by rwa [← congrFun hv q] at hq)])
          (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact h))]))
    have hM_leg : LegalFam (fun t : HFin (n + 1) => (A ⊓ M t).zone) := by
      intro Q u
      have hpi : C.zoneSpace.plot (I := Q) (fun q => Law.code
          (C.piZone sm (A := fun _ : I => X.wire)
            (fun i => (if Truth (ieval (ieval seg (ieval u q)) i) then B i else (⊤ : X.Sub)).zone))) := by
        apply EngineHxLaws.legalPiZoneU (indexPlot_const Q I) (fun _ => sm)
        · intro P _ _ _; exact κ.allWire.legal_all X.wire P
        · intro P v k hk
          by_cases hneP : Nonempty P
          · obtain ⟨p0⟩ := hneP
            obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
            have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
            have hB' : C.zoneSpace.plot (I := P) (fun p => Law.code (B (k p)).zone) := by
              have : (fun p : P => Law.code (B (k p)).zone) = fun p => Law.code (B (ieval ka p)).zone :=
                funext fun p => by rw [hkeq p]
              rw [this]; exact hB P ka
            -- Build internal truth probe for `ieval (ieval seg (ieval u (ieval v p))) (ieval ka p)`
            obtain ⟨w, hw⟩ : ∃ w : Arr P.obj (fixed Prop), ∀ p : P,
                Truth (ieval w p) ↔ Truth (ieval (ieval seg (ieval u (ieval v p))) (k p)) := by
              obtain ⟨j0, αI, hI⟩ := obj_single_tok I
              obtain ⟨j1, αN, hN⟩ := obj_single_tok (HFin (n + 1))
              obtain ⟨j2, αP, hP⟩ := obj_single_tok P.obj
              let j01 := j0.joint j1
              let j := j01.joint j2
              let qI := (Reidx.grow (Stage.le_joint_left j0 j1)).comp (Reidx.grow (Stage.le_joint_left j01 j2))
              let qN := (Reidx.grow (Stage.le_joint_right j0 j1)).comp (Reidx.grow (Stage.le_joint_left j01 j2))
              let qP := Reidx.grow (Stage.le_joint_right j01 j2)
              obtain ⟨r1, ss, hss⟩ := exists_pay ((tok_payload seg).trans
                (arrTok (atStage hN qN) (arrTok (atStage hI qI) (fixedTok Prop j))))
              obtain ⟨uv, huv⟩ := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
              obtain ⟨r2, uvs, huvs⟩ := exists_pay ((tok_payload uv).trans
                (arrTok (atStage (atStage hP qP) r1) (atStage (atStage hN qN) r1)))
              obtain ⟨r3, kas, hkas⟩ := exists_pay ((tok_payload ka).trans
                (arrTok (atStage (atStage (atStage hP qP) r1) r2) (atStage (atStage (atStage hI qI) r1) r2)))
              let hP' := atStage (atStage (atStage (atStage hP qP) r1) r2) r3
              let arr : Arr P.obj (fixed Prop) := pack (arrTok hP' (fixedTok Prop r3.stage))
                (fun s p => ss (r2 (r3 s)) (uvs (r3 s) p) (kas s p))
              refine ⟨arr, fun p => ?_⟩
              obtain ⟨q, ps, hps⟩ := exists_pay ((tok_payload p).trans hP')
              have harr : payload arr = pay r3.stage (fun s p => ss (r2 (r3 s)) (uvs (r3 s) p) (kas s p)) := payPack _ _
              have he1 := fixedPay (evalPay (fixedTok Prop q.stage) (payAt harr q) hps.symm)
              have he_uv := evalPay (atStage (atStage (atStage hN qN) r1) (r2.comp (r3.comp q)))
                (payAt (payAt huvs.symm r3) q) hps.symm
              have he_ka := evalPay (atStage (atStage (atStage (atStage hI qI) r1) r2) (r3.comp q))
                (payAt hkas.symm q) hps.symm
              have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI qI) r1) r2) (r3.comp q)) (fixedTok Prop q.stage))
                (payAt (payAt (payAt hss.symm r2) r3) q) he_uv
              have hs2 := fixedPay (evalPay (fixedTok Prop q.stage) hs1 he_ka)
              rw [hkeq p, congrFun huv p, Truth, Truth, he1, hs2]
            exact C.zoneSpace.patch w hB' ((C.zoneAll _).legal_all (⊤ : X.Sub).zone P)
              (fun p hp => by dsimp only; rw [ite_eq_left ((hw p).mp hp)])
              (fun p hp => by dsimp only; rw [ite_eq_right (mt (hw p).mpr hp)])
          · exact C.zoneSpace.empty hneP _
      -- `M (ieval u q) = (diagHom sm X).preimage (subPi ...)`
      have hp1 := C.legal_prodZone (fun _ => X.wire) (fun _ => Knobs.pi (fun _ : I => X.wire))
        (fun _ => X.num) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hpi
      have hp2 := C.legal_prodZone (fun _ => Knobs.prod X.wire (Knobs.pi (fun _ : I => X.wire)))
        (fun _ => Knobs.prod X.wire (Knobs.pi (fun _ : I => X.wire)))
        (fun _ => (diagHom sm X).graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        ((C.zoneAll _).legal_all _ Q) hp1
      have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod X.wire (Knobs.pi (fun _ : I => X.wire))))
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
      have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
      have hpre := C.legal_imageZone _ _ _ (fun _ => Knobs.fst X.wire (Knobs.pi (fun _ : I => X.wire)))
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
      have hM_plot : C.zoneSpace.plot (I := Q) (fun q => Law.code (M (ieval u q)).zone) := by
        convert hpre using 1; funext q; congr 1; exact Hom.preimage_zone (diagHom sm X) _
      have hp3 := C.legal_prodZone (fun _ => X.wire) (fun _ => X.wire) (fun _ => A.zone) _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hM_plot
      have hc3 := C.legal_cutZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
        (fun _ => Knobs.sub X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp3 ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
        (fun _ => Knobs.fst X.wire X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc3 ((κ.allArr _ _).legal_all _ Q)
    have hsmN1 : G.Small (HFin (n + 1)) :=
      ⟨(finite_fin (n + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mn (mod_one G)⟩
    obtain ⟨uM, huM⟩ := FrameMetric.legalSubVal_dim (small_testable hsmN1) hM_leg
    have htel := hsum_hFin_step' mn (f := fun t => -(A ⊓ M t).dim) (by
      obtain ⟨w, hw⟩ := approx_sub (approx_const (HFin (n + 1)) (0 : G.R)) ⟨uM, huM⟩
      exact ⟨w, fun t => by simpa only [zero_sub] using hw t⟩)
    have hM0 : M (hFinZero n) = ⊤ := by
      apply top_unique; apply le_subMeet sm; intro i
      rw [h0 _ (hFinZero_val n), ite_eq_right (truth_emptyIPred i)]
    have hMn : M (hFinLast n) = subMeet sm B hB := by
      apply le_antisymm
      · apply le_subMeet sm; intro i
        have h1 : M (hFinLast n) ≤ (if Truth (ieval (ieval seg (hFinLast n)) i) then B i else ⊤) :=
          subMeet_le sm _ _ i
        rwa [hn _ (hFinLast_val n), ite_eq_left (truth_fullIPred i)] at h1
      · apply le_subMeet sm; intro i
        rw [hn _ (hFinLast_val n), ite_eq_left (truth_fullIPred i)]; exact subMeet_le sm B hB i
    rw [hM0, hMn, inf_top_eq] at htel
    have hstep_le (k : HFin n) : -(A ⊓ M (hFinSucc k)).dim - -(A ⊓ M (hFinCast k)).dim ≤ subLeak A (B (ieval e k)) := by
      obtain ⟨_, hplus⟩ := hstep k (hFinCast k) (hFinSucc k) (hFinCast_val k) (hFinSucc_val k)
      have hM_step : M (hFinSucc k) = M (hFinCast k) ⊓ B (ieval e k) := by
        apply le_antisymm
        · refine le_inf (le_subMeet sm fun i => ?_) ?_
          · split_ifs with h1
            · have h2 : M (hFinSucc k) ≤ (if Truth (ieval (ieval seg (hFinSucc k)) i) then B i else ⊤) :=
                subMeet_le sm _ _ i
              rwa [hplus, ite_eq_left ((truth_plusIPred _ _ _).mpr (Or.inr h1))] at h2
            · exact le_top
          · have h2 : M (hFinSucc k) ≤ (if Truth (ieval (ieval seg (hFinSucc k)) (ieval e k)) then B (ieval e k) else ⊤) :=
              subMeet_le sm _ _ (ieval e k)
            rwa [hplus, ite_eq_left ((truth_plusIPred _ _ _).mpr (Or.inl rfl))] at h2
        · apply le_subMeet sm; intro i; rw [hplus]
          split_ifs with h1
          · rcases (truth_plusIPred _ _ _).mp h1 with rfl | h2
            · exact inf_le_right
            · have h3 : M (hFinCast k) ≤ (if Truth (ieval (ieval seg (hFinCast k)) i) then B i else ⊤) :=
                subMeet_le sm _ _ i
              exact inf_le_left.trans (h3.trans_eq (ite_eq_left h2))
          · exact le_top
      rw [neg_sub_neg, hM_step, ← inf_assoc]
      have h1 : subLeak (A ⊓ M (hFinCast k)) (B (ieval e k)) ≤ subLeak A (B (ieval e k)) :=
        subLeak_mono_left inf_le_left _
      exact h1
    have hsmN : G.Small (HFin n) := ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩
    have hlhs_app : ∃ u, Approx (fun k : HFin n => -(A ⊓ M (hFinSucc k)).dim - -(A ⊓ M (hFinCast k)).dim) u := by
      have hleg1 : LegalFam (fun k : HFin n => (A ⊓ M (hFinSucc k)).zone) := fun Q u => by
        obtain ⟨w, hw⟩ := legalMap_of_internal (hFinSucc_internal n) Q u
        have heq : (fun q => Law.code (A ⊓ M (hFinSucc (ieval u q))).zone) =
            (fun q => Law.code (A ⊓ M (ieval w q)).zone) :=
          funext fun q => by rw [← congrFun hw q]
        exact heq ▸ hM_leg Q w
      have hleg2 : LegalFam (fun k : HFin n => (A ⊓ M (hFinCast k)).zone) := fun Q u => by
        obtain ⟨w, hw⟩ := legalMap_of_internal (hFinCast_internal n) Q u
        have heq : (fun q => Law.code (A ⊓ M (hFinCast (ieval u q))).zone) =
            (fun q => Law.code (A ⊓ M (ieval w q)).zone) :=
          funext fun q => by rw [← congrFun hw q]
        exact heq ▸ hM_leg Q w
      obtain ⟨u1, hu1⟩ := FrameMetric.legalSubVal_dim (small_testable hsmN) hleg1
      obtain ⟨u2, hu2⟩ := FrameMetric.legalSubVal_dim (small_testable hsmN) hleg2
      obtain ⟨w, hw⟩ := approx_sub ⟨u2, hu2⟩ ⟨u1, hu1⟩
      exact ⟨w, fun k => by simpa only [neg_sub_neg] using hw k⟩
    have hlk_app : ∃ u, Approx (fun i : I => subLeak A (B i)) u := by
      have hAB : LegalFam (fun i : I => (A ⊓ B i).zone) := fun Q u => by
        have hp := C.legal_prodZone (fun _ => X.wire) (fun _ => X.wire) (fun _ => A.zone) (fun q => (B (ieval u q)).zone)
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) (hB Q u)
        have hc := C.legal_cutZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
          (fun _ => Knobs.sub X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
        exact C.legal_imageZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
          (fun _ => Knobs.fst X.wire X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
      exact approx_sub (approx_const I A.dim) (FrameMetric.legalSubVal_dim (small_testable sm) hAB)
    obtain ⟨ul, hul⟩ := hlk_app
    have hrhs_app : ∃ u, Approx (fun k : HFin n => subLeak A (B (ieval e k))) u := by
      obtain ⟨w, hw⟩ := internalComp ⟨ul, rfl⟩ ⟨e, rfl⟩
      exact ⟨w, fun k => by rw [← congrFun hw k]; exact hul (ieval e k)⟩
    have hle := hsum_le hsmN hlhs_app hrhs_app hstep_le
    have hreidx : hsum (I := HFin n) (fun k => subLeak A (B (ieval e k))) = hsum (I := I) (fun i => subLeak A (B i)) :=
      (hsum_reindex hsmN sm e hbij ⟨ul, hul⟩ (fun _ => rfl)).symm
    have hsub : subLeak A (subMeet sm B hB) = -(A ⊓ subMeet sm B hB).dim - -A.dim := by unfold subLeak; ring
    rw [hsub, ← htel, ← hreidx]
    exact hle
  · have htop : subMeet sm B hB = ⊤ := by apply top_unique; apply le_subMeet sm; intro i; exact (hne ⟨i⟩).elim
    rw [htop, subLeak_top]
    have h0 : hsum (I := I) (fun i => subLeak A (B i)) = 0 := by
      unfold hsum
      have he : ∃ u, Approx (fun i : I => subLeak A (B i)) u :=
        ⟨pack (arrTok (obj_single_tok I).choose_spec.choose_spec (fixedTok ℝ (obj_single_tok I).choose)) (fun _ _ => 0),
          fun i => (hne ⟨i⟩).elim⟩
      rw [dite_eq_left he, sumInternal_empty hne]; exact res_zero G
    rw [h0]

/-- Single-step `Z`-restricted lift via `C.lift_image`:
    `subLeak ((projX S).image (GtrZ S Z (cast k))) ((projX S).image (GtrZ S Z (succ k))) ≤ cardM S * S.stepPortsErr Z k`. -/
theorem GtrZ_image_step_leak (Z : V.Sub) (k : Kset S) :
    subLeak ((projX S).image (GtrZ S Z (hFinCast k))) ((projX S).image (GtrZ S Z (hFinSucc k))) ≤
      cardM S * S.stepPortsErr Z k := by
  -- Define `target := subJoin S.smV (fun v => Z ⊓ S.E k v) _` and
  -- `D := GtrZ S Z (cast k) ⊓ subMeet S.smM (fun m => (coordU S (zip (cast k) m)).preimage target)`.
  have hZE : LegalFam (fun v : Vset S => (Z ⊓ S.E k v).zone) := fun Q u => by
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) (fun _ => Z.zone) (fun q => (S.E k (ieval u q)).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) (S.legal_E k Q u)
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  let T : V.Sub := subJoin S.smV (fun v => Z ⊓ S.E k v) hZE
  have hpre_leg : LegalFam (fun m : Mset S => ((coordU S (zip (hFinCast k) m)).preimage T).zone) := fun Q u => by
    have hidx : IsInternal (A := Q.obj) (B := Node S) (fun q => zip (hFinCast k) (ieval u q)) :=
      zip_internal (internalConst Q.obj (hFinCast k)) ⟨u, rfl⟩
    have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
      (row_const V.wire) (boxedU_of_internal hidx)
    have hcomp := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projUWire S).op Q)
    -- `((f : WireMap).hom.preimage T).zone = C.zoneInf (Amb S).num (C.imageZone (C.cutZone (prodZone Amb.num T.zone) (f∘fst - snd)) fst)`
    -- Actually `Hom.preimage_zone`: `C.imageZone (C.zoneInf f.graph.zone (prodZone Amb.num T.zone)) fst`!
    -- Even cleaner: for any `WireMap f`, `(f.hom.preimage T).zone` is legal whenever `f.op` is legal:
    have hgr_leg : C.zoneSpace.plot (I := Q) (fun q => Law.code (coordU S (zip (hFinCast k) (ieval u q))).graph.zone) := by
      have heq_arr : κ.arrSpace.plot (I := Q) (fun q => Law.code
          (Descends.equation (Amb S) V (coordUWire S (zip (hFinCast k) (ieval u q))).op)) := by
        have hc1 := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (κ.allWire.legal_all _ Q) hcomp ((κ.allArr _ _).legal_all (Knobs.fst (Amb S).wire V.wire) Q)
        exact EnginePlot.Coherent.legal_hsub (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          hc1 ((κ.allArr _ _).legal_all (Knobs.snd (Amb S).wire V.wire) Q)
      have hcut := C.legal_cutZone (fun _ => Knobs.prod (Amb S).wire V.wire) (fun _ => V.wire)
        (fun _ => ((Amb S).prod V).num) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        ((C.zoneAll _).legal_all _ Q) heq_arr
      have hprod := C.legal_prodZone (fun _ => Knobs.prod (Amb S).wire V.wire) (fun _ => Knobs.prod (Amb S).wire V.wire)
        _ (fun _ => ((Amb S).prod V).den) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        hcut ((C.zoneAll _).legal_all _ Q)
      exact C.legal_imageZone _ _ _ (fun _ => Knobs.add (Knobs.prod (Amb S).wire V.wire))
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod ((κ.allArr _ _).legal_all _ Q)
    have hprod2 := C.legal_prodZone (fun _ => Knobs.prod (Amb S).wire V.wire) (fun _ => Knobs.prod (Amb S).wire V.wire)
      _ (fun _ => C.prodZone (Amb S).num T.zone) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      hgr_leg ((C.zoneAll _).legal_all _ Q)
    have hcut2 := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (Amb S).wire V.wire))
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod2 ((κ.allArr _ _).legal_all _ Q)
    have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hcut2 ((κ.allArr _ _).legal_all _ Q)
    have him := C.legal_imageZone _ _ _ (fun _ => Knobs.fst (Amb S).wire V.wire)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
    convert him using 1; funext q; congr 1; exact Hom.preimage_zone _ T
  let D : (Amb S).Sub := GtrZ S Z (hFinCast k) ⊓ subMeet S.smM (fun m => (coordU S (zip (hFinCast k) m)).preimage T) hpre_leg
  -- Step A: `subLeak (GtrZ S Z (cast k)) D ≤ cardM S * S.stepPortsErr Z k`!
  have hleak_D : subLeak (GtrZ S Z (hFinCast k)) D ≤ cardM S * S.stepPortsErr Z k := by
    have h1 : subLeak (GtrZ S Z (hFinCast k)) D =
        subLeak (GtrZ S Z (hFinCast k)) (subMeet S.smM (fun m => (coordU S (zip (hFinCast k) m)).preimage T) hpre_leg) := by
      unfold D subLeak; rw [← inf_assoc, inf_idem]
    rw [h1]
    refine (subLeak_subMeet_le S.smM (GtrZ S Z (hFinCast k)) _ hpre_leg).trans ?_
    have hconst : cardM S * S.stepPortsErr Z k = hsum (I := Mset S) (fun _ => S.stepPortsErr Z k) := by
      rw [hsum_const S.smM]; rfl
    rw [hconst]
    have hlk_app : ∃ u, Approx (fun m : Mset S => subLeak (GtrZ S Z (hFinCast k)) ((coordU S (zip (hFinCast k) m)).preimage T)) u := by
      have hinf_leg : LegalFam (fun m : Mset S => (GtrZ S Z (hFinCast k) ⊓ (coordU S (zip (hFinCast k) m)).preimage T).zone) := fun Q u => by
        have hp := C.legal_prodZone (fun _ => (Amb S).wire) (fun _ => (Amb S).wire)
          (fun _ => (GtrZ S Z (hFinCast k)).zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          ((C.zoneAll _).legal_all _ Q) (hpre_leg Q u)
        have hc := C.legal_cutZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
          (fun _ => Knobs.sub (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
        exact C.legal_imageZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
          (fun _ => Knobs.fst (Amb S).wire (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
      exact approx_sub (approx_const (Mset S) (GtrZ S Z (hFinCast k)).dim) (FrameMetric.legalSubVal_dim (small_testable S.smM) hinf_leg)
    refine hsum_le S.smM hlk_app (approx_const (Mset S) (S.stepPortsErr Z k)) fun m => ?_
    refine (leak_image (coordU S (zip (hFinCast k) m)) (GtrZ S Z (hFinCast k)) T).symm.le.trans ?_
    have him_le_Z : (coordU S (zip (hFinCast k) m)).image (GtrZ S Z (hFinCast k)) ≤ Z := by
      apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
      rw [Hom.mem_preimage]
      have hU := ((mem_GtrZ S).mp hz).2.1 (zip (hFinCast k) m)
      split_ifs at hU
      · exact hU
      · rw [sub_mem_bot.mp hU]; exact sub_mem_zero Z
    exact (subLeak_mono_left him_le_Z T).trans (step_spectral_decomp S Z k)
  -- Step B: `(projX S).image D ≤ (projX S).image (GtrZ S Z (hFinSucc k))` via `C.lift_image`!!
  have hlift : (projX S).image D ≤ (projX S).image (GtrZ S Z (hFinSucc k)) := by
    apply sub_le_iff_top.mpr; intro x hx
    obtain ⟨z, hzD, rfl⟩ := (Hom.mem_image (projX S) D x).mp hx
    obtain ⟨hzG, hzM⟩ := Sub.mem_inf.mp hzD
    obtain ⟨hxZ, hU, hF, heq1, hout, hin⟩ := (mem_GtrZ S).mp hzG
    obtain ⟨pz, hpz, rfl⟩ := view_exists z
    -- For every `m : Mset S`, `y m := C.act (coordUWire S (zip (cast k) m)).op pz ∈ C.repr ⊤ (C.imageZone (C.piZone S.smV (Z ⊓ E k) × V.den) (codiag + id))`!
    -- Apply `C.lift_image` on `I = probe (Mset S)` with `U(m) = C.prodZone (C.piZone S.smV (if |val m| ≤ k * R then (Z ⊓ E k v).zone else V.den)) V.den`
    -- and `f(m) = codiag S.smV V.wire ∘ fst + snd`!
    letI : κ.Ar (Vset S) := κ.arity S.smV
    letI : κ.Ar (Edge S) := κ.arity (smEdge S)
    letI : κ.Ar (Node S) := κ.arity (smNode S)
    let yPin : Mset S → C.Pin ⊤ V.wire := fun m => C.act (coordUWire S (zip (hFinCast k) m)).op pz
    have hyPin_leg : LegalFam yPin := fun Q u => by
      have hidx : IsInternal (A := Q.obj) (B := Node S) (fun q => zip (hFinCast k) (ieval u q)) :=
        zip_internal (internalConst Q.obj (hFinCast k)) ⟨u, rfl⟩
      have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
        (row_const V.wire) (boxedU_of_internal hidx)
      have hc := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projUWire S).op Q)
      exact C.legal_act ⊤ (fun _ => (Amb S).wire) (fun _ => V.wire) _ (fun _ => pz)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((C.pinAll ⊤ _).legal_all pz Q)
    let piE : C.Zone (Knobs.pi (fun _ : Vset S => V.wire)) := C.piZone S.smV (fun v => (Z ⊓ S.E k v).zone)
    let piD : C.Zone (Knobs.pi (fun _ : Vset S => V.wire)) := C.piZone S.smV (fun _ => V.den)
    let U_lift : Mset S → C.Zone (Knobs.prod (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) := fun m =>
      C.prodZone (if |ZSeg.val m| ≤ hnatToInt (hval k) * R then piE else piD) V.den
    have hUlift_leg : LegalFam U_lift := by
      obtain ⟨w, hw⟩ := internal_int_abs_le CutSeq.zsegVal_internal
        (internalConst (Mset S) (B := fixed ℤ) (hnatToInt (hval k) * R))
      intro Q u
      obtain ⟨v, hv⟩ := legalMap_of_internal ⟨w, rfl⟩ Q u
      have hp1 : C.zoneSpace.plot (I := Q)
          (fun q => Law.code (if |ZSeg.val (ieval u q)| ≤ hnatToInt (hval k) * R then piE else piD)) :=
        C.zoneSpace.patch v ((C.zoneAll _).legal_all piE Q) ((C.zoneAll _).legal_all piD Q)
          (fun q hq => by dsimp only; rw [ite_eq_left ((hw _).mp (by rwa [← congrFun hv q] at hq))])
          (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact (hw _).mpr h))])
      exact C.legal_prodZone (fun _ => Knobs.pi (fun _ : Vset S => V.wire)) (fun _ => V.wire)
        _ (fun _ => V.den) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp1 ((C.zoneAll _).legal_all _ Q)
    let fLift : κ.Arr (Knobs.prod (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) V.wire :=
      Knobs.Arr.comp (Knobs.codiag (Vset S) V.wire) (Knobs.fst _ _) + Knobs.snd _ _
    have hy_in_im : ∀ m : Mset S, yPin m ∈ C.repr ⊤ (C.imageZone (U_lift m) fLift) := fun m => by
      rw [C.repr_image]
      by_cases hm : |ZSeg.val m| ≤ hnatToInt (hval k) * R
      · have hTm : T.contains (coordU S (zip (hFinCast k) m) ((Amb S).view pz hpz)) :=
          (Hom.mem_preimage _ T _).mp ((subMeet_le S.smM _ hpre_leg m) hzM)
        obtain ⟨w, hw_pi, hw_eq⟩ := (Hom.mem_image (codiagHom S.smV V) _ _).mp hTm
        obtain ⟨pw, hpw, rfl⟩ := view_exists w
        let pw' : C.Pin ⊤ (Knobs.pi (fun _ : Vset S => V.wire)) := pw
        have hpw_pi : pw' ∈ C.repr ⊤ piE := (Sub.view_mem _ _).mp hw_pi
        have hdiff : yPin m - C.act (Knobs.codiag (Vset S) V.wire) pw' ∈ C.repr ⊤ V.den := view_eq_iff.mp hw_eq.symm
        refine ⟨C.pairPin pw' (yPin m - C.act (Knobs.codiag (Vset S) V.wire) pw'), ?_, ?_⟩
        · dsimp only [U_lift]; rw [ite_eq_left hm, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
          exact ⟨hpw_pi, hdiff⟩
        · dsimp only [fLift]; rw [C.act_add_map, C.act_comp, C.fst_pairPin, C.snd_pairPin]; abel
      · -- `|val m| > k * R` ⇒ `coordU (cast k, m) z = 0`, so `yPin m ∈ V.den`!
        have hUm := hU (zip (hFinCast k) m)
        simp only [left_zip, right_zip, hFinCast_val k] at hUm
        rw [ite_eq_right (fun h : hval k ≤ hval k ∧ |ZSeg.val m| ≤ hnatToInt (hval k) * R => hm h.2)] at hUm
        have hy_den : yPin m ∈ C.repr ⊤ V.den := view_eq_zero_iff.mp (sub_mem_bot.mp hUm)
        refine ⟨C.pairPin (0 : C.Pin ⊤ (Knobs.pi (fun _ : Vset S => V.wire))) (yPin m), ?_, ?_⟩
        · dsimp only [U_lift]; rw [ite_eq_right hm, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
          exact ⟨(C.repr ⊤ piD).zero_mem, hy_den⟩
        · dsimp only [fLift]; rw [C.act_add_map, C.act_comp, C.fst_pairPin, C.snd_pairPin, C.act_zero, zero_add]
    let W_dom : κ.Wire := Knobs.prod (Knobs.pi (fun _ : Vset S => V.wire)) V.wire
    have hW_dom : LegalFam (fun _ : Mset S => W_dom) := fun Q _ => κ.allWire.legal_all W_dom Q
    have hW_cod : LegalFam (fun _ : Mset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hfLift_leg : LegalFam (fun _ : Mset S => fLift) := fun Q _ => (κ.allArr W_dom V.wire).legal_all fLift Q
    obtain ⟨gLift, hgLift_leg, hgLift_spec⟩ := C.lift_image (I := ⟨Mset S, small_testable S.smM⟩)
      hW_dom hW_cod hUlift_leg hfLift_leg hyPin_leg hy_in_im
    -- Assemble new `pf' : C.Pin ⊤ (objPow (smEdge S) V).wire` and `pu' : C.Pin ⊤ (objPow (smNode S) V).wire`!
    let fPin : Edge S → C.Pin ⊤ V.wire := fun e =>
      if hval (left e) < hval k then C.act (coordFWire S e).op pz
      else if left e = k then
        C.act (Knobs.eval (fun _ : Vset S => V.wire) (right (right e)))
          (C.act (Knobs.fst (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (left (right e))))
      else 0
    have hfPin_leg : LegalFam fPin := by
      obtain ⟨w1, hw1⟩ := internal_nat_lt (internalComp (hval_internal N) in_left)
        (internalConst (Edge S) (B := fixed ℕ) (hval k))
      obtain ⟨w2, hw2⟩ := internal_equal (Q := ⟨Edge S, small_testable (smEdge S)⟩) in_left k
      intro Q u
      obtain ⟨v1, hv1⟩ := legalMap_of_internal ⟨w1, rfl⟩ Q u
      obtain ⟨v2, hv2⟩ := legalMap_of_internal ⟨w2, rfl⟩ Q u
      have hp_lt : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code (C.act (coordFWire S (ieval u q)).op pz)) := by
        have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
          (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩)
        have hc := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (κ.allWire.legal_all _ Q) hev
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Edge S => V.wire))).legal_all (projFWire S).op Q)
        exact C.legal_act ⊤ (fun _ => (Amb S).wire) (fun _ => V.wire) _ (fun _ => pz)
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((C.pinAll ⊤ _).legal_all pz Q)
      have hp_eq : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code
          (C.act (Knobs.eval (fun _ : Vset S => V.wire) (right (right (ieval u q))))
            (C.act (Knobs.fst (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (left (right (ieval u q))))))) := by
        obtain ⟨um, hum⟩ := legalMap_of_internal (internalComp in_left in_right) Q u
        have hgm : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code (gLift (left (right (ieval u q))))) := by
          have heq : (fun q => Law.code (gLift (left (right (ieval u q))))) =
              (fun q => Law.code (gLift (ieval um q))) :=
            funext fun q => by rw [← congrFun hum q]
          exact heq ▸ hgLift_leg Q um
        have hfst := C.legal_act ⊤ (fun _ => W_dom) (fun _ => Knobs.pi (fun _ : Vset S => V.wire))
          (fun _ => Knobs.fst (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) _
          (κ.allWire.legal_all W_dom Q) (κ.allWire.legal_all _ Q)
          ((κ.allArr W_dom (Knobs.pi (fun _ : Vset S => V.wire))).legal_all _ Q) hgm
        have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Vset S)) (fun _ => κ.arity S.smV)
          (row_const V.wire) (boxedU_of_internal (internalComp in_right (internalComp in_right ⟨u, rfl⟩)))
        exact C.legal_act ⊤ (fun _ => Knobs.pi (fun _ : Vset S => V.wire)) (fun _ => V.wire) _ _
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all V.wire Q) hev hfst
      have hp_0 := C.legal_zero ⊤ (fun _ => V.wire) (κ.allWire.legal_all V.wire Q)
      have hp_else : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code
          (if left (ieval u q) = k then
            C.act (Knobs.eval (fun _ : Vset S => V.wire) (right (right (ieval u q))))
              (C.act (Knobs.fst (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (left (right (ieval u q)))))
          else 0)) :=
        (C.pinSpace ⊤).patch v2 hp_eq hp_0
          (fun q hq => by dsimp only; rw [ite_eq_left ((hw2 _).mp (by rwa [← congrFun hv2 q] at hq))])
          (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv2 q]; exact (hw2 _).mpr h))])
      exact (C.pinSpace ⊤).patch v1 hp_lt hp_else
        (fun q hq => by dsimp only [fPin]; rw [ite_eq_left ((hw1 _).mp (by rwa [← congrFun hv1 q] at hq))])
        (fun q hq => by dsimp only [fPin]; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv1 q]; exact (hw1 _).mpr h))])
    let pf' : C.Pin ⊤ (Knobs.pi (fun _ : Edge S => V.wire)) := C.tuple (s := ⊤) (smEdge S) (A := fun _ : Edge S => V.wire) fPin
    let uPin : Node S → C.Pin ⊤ V.wire := fun nm =>
      if hval (left nm) ≤ hval k then C.act (coordUWire S nm).op pz
      else if left nm = hFinSucc k then
        C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k (right nm)))) pf'
      else 0
    have huPin_leg : LegalFam uPin := by
      obtain ⟨w1, hw1⟩ := internal_nat_le (internalComp (hval_internal (N + 1)) in_left)
        (internalConst (Node S) (B := fixed ℕ) (hval k))
      obtain ⟨w2, hw2⟩ := internal_equal (Q := ⟨Node S, small_testable (smNode S)⟩) in_left (hFinSucc k)
      intro Q u
      obtain ⟨v1, hv1⟩ := legalMap_of_internal ⟨w1, rfl⟩ Q u
      obtain ⟨v2, hv2⟩ := legalMap_of_internal ⟨w2, rfl⟩ Q u
      have hp_le : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code (C.act (coordUWire S (ieval u q)).op pz)) := by
        have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
          (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩)
        have hc := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (κ.allWire.legal_all _ Q) hev
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op Q)
        exact C.legal_act ⊤ (fun _ => (Amb S).wire) (fun _ => V.wire) _ (fun _ => pz)
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((C.pinAll ⊤ _).legal_all pz Q)
      have hp_eq : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code
          (C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k (right (ieval u q))))) pf')) := by
        have hpred := internalComp ⟨inPred S, rfl⟩ (zip_internal (internalConst Q.obj k) (internalComp in_right ⟨u, rfl⟩))
        have hsub := EnginePlot.Coherent.legal_subtotal (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
          (κ.allWire.legal_all V.wire Q) (boxedU_of_internal hpred)
        exact C.legal_act ⊤ (fun _ => Knobs.pi (fun _ : Edge S => V.wire)) (fun _ => V.wire) _ (fun _ => pf')
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all V.wire Q) hsub ((C.pinAll ⊤ _).legal_all pf' Q)
      have hp_0 := C.legal_zero ⊤ (fun _ => V.wire) (κ.allWire.legal_all V.wire Q)
      have hp_else : (C.pinSpace ⊤).plot (I := Q) (fun q => Law.code
          (if left (ieval u q) = hFinSucc k then
            C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k (right (ieval u q))))) pf'
          else 0)) :=
        (C.pinSpace ⊤).patch v2 hp_eq hp_0
          (fun q hq => by rw [ite_eq_left ((hw2 _).mp (by rwa [← congrFun hv2 q] at hq))])
          (fun q hq => by rw [ite_eq_right (fun h => hq (by rw [← congrFun hv2 q]; exact (hw2 _).mpr h))])
      exact (C.pinSpace ⊤).patch v1 hp_le hp_else
        (fun q hq => by dsimp only [uPin]; rw [ite_eq_left ((hw1 _).mp (by rwa [← congrFun hv1 q] at hq))])
        (fun q hq => by dsimp only [uPin]; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv1 q]; exact (hw1 _).mpr h))])
    let pu' : C.Pin ⊤ (Knobs.pi (fun _ : Node S => V.wire)) := C.tuple (s := ⊤) (smNode S) (A := fun _ : Node S => V.wire) uPin
    have hW_E : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hN_E : LegalFam (fun _ : Edge S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
    have hW_N : LegalFam (fun _ : Node S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hN_N : LegalFam (fun _ : Node S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
    have hW_V : LegalFam (fun _ : Vset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hD_V : LegalFam (fun _ : Vset S => V.den) := fun Q _ => (C.zoneAll _).legal_all V.den Q
    -- Verify `pf' ∈ (objPow (smEdge S) V).num` and `pu' ∈ (objPow (smNode S) V).num`
    have hpf'_pi_num : pf' ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) := by
      refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf').mpr fun e => ?_
      rw [C.tuple_eval (s := ⊤) (smEdge S) hW_E hfPin_leg e]
      dsimp only [fPin]; split_ifs
      · exact (coordFWire S e).n hpz
      · have hg := (hgLift_spec (left (right e))).1
        dsimp only [U_lift] at hg; rw [C.repr_prod] at hg
        split_ifs at hg
        · exact (Z ⊓ S.E k (right (right e))).hi ⊤
            (((C.repr_pi (s := ⊤) S.smV S.smV hW_V hZE _).mp hg.1) (right (right e)))
        · exact V.le ⊤ (((C.repr_pi (s := ⊤) S.smV S.smV hW_V hD_V _).mp hg.1) (right (right e)))
      · exact (C.repr ⊤ V.num).zero_mem
    have hpf'_num : pf' ∈ C.repr ⊤ (objPow (smEdge S) V).num :=
      (congrArg (fun Z => pf' ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mpr hpf'_pi_num
    have hpu'_pi_num : pu' ∈ C.repr ⊤ (C.piZone (smNode S) (fun _ => V.num)) := by
      refine (C.repr_pi (s := ⊤) (smNode S) (smNode S) hW_N hN_N pu').mpr fun nm => ?_
      rw [C.tuple_eval (s := ⊤) (smNode S) hW_N huPin_leg nm]
      dsimp only [uPin]; split_ifs
      · exact (coordUWire S nm).n hpz
      · exact (subtotalWireMap (smEdge S) V _).n hpf'_num
      · exact (C.repr ⊤ V.num).zero_mem
    have hpu'_num : pu' ∈ C.repr ⊤ (objPow (smNode S) V).num :=
      (congrArg (fun Z => pu' ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smNode S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mpr hpu'_pi_num
    let z' : (Amb S).El ⊤ := pairEl (projX S ((Amb S).view pz hpz))
      (pairEl ((objPow (smNode S) V).view pu' hpu'_num) ((objPow (smEdge S) V).view pf' hpf'_num))
    refine (Hom.mem_image (projX S) _ _).mpr ⟨z', ?_, ?_⟩
    · -- Verify `z' ∈ GtrZ S Z (hFinSucc k)`!
      apply (mem_GtrZ S).mpr
      have hpx' : projX S z' = projX S ((Amb S).view pz hpz) := by
        change (WireMap.fst V _).hom z' = _; rw [WireMap.fst_apply, fst_pair]
      have hpu'_eq : projU S z' = (objPow (smNode S) V).view pu' hpu'_num := by
        have hcomp : projU S z' = pairFst (pairSnd z') := by
          obtain ⟨q, hq, hq'⟩ := view_exists z'
          rw [← hq']
          refine view_eq_iff.mpr ?_
          have h : C.act (projUWire S).op q =
              C.act (WireMap.fst (objPow (smNode S) V) (objPow (smEdge S) V)).op
                (C.act (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))).op q) :=
            C.act_comp _ _ q
          change C.act (projUWire S).op q -
              C.act (WireMap.fst (objPow (smNode S) V) (objPow (smEdge S) V)).op
                (C.act (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))).op q) ∈ C.repr ⊤ _
          rw [h, sub_self]; exact (C.repr ⊤ _).zero_mem
        rw [hcomp]; dsimp only [z']; rw [snd_pair, fst_pair]
      have hpf'_eq : projF S z' = (objPow (smEdge S) V).view pf' hpf'_num := by
        have hcomp : projF S z' = pairSnd (pairSnd z') := by
          obtain ⟨q, hq, hq'⟩ := view_exists z'
          rw [← hq']
          refine view_eq_iff.mpr ?_
          have h : C.act (projFWire S).op q =
              C.act (WireMap.snd (objPow (smNode S) V) (objPow (smEdge S) V)).op
                (C.act (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))).op q) :=
            C.act_comp _ _ q
          change C.act (projFWire S).op q -
              C.act (WireMap.snd (objPow (smNode S) V) (objPow (smEdge S) V)).op
                (C.act (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))).op q) ∈ C.repr ⊤ _
          rw [h, sub_self]; exact (C.repr ⊤ _).zero_mem
        rw [hcomp]; dsimp only [z']; rw [snd_pair, snd_pair]
      have huPin_num (nm : Node S) : uPin nm ∈ C.repr ⊤ V.num := by
        have h1 := (C.repr_pi (s := ⊤) (smNode S) (smNode S) hW_N hN_N pu').mp hpu'_pi_num nm
        rwa [C.tuple_eval (s := ⊤) (smNode S) hW_N huPin_leg nm] at h1
      have hfPin_num (e : Edge S) : fPin e ∈ C.repr ⊤ V.num := by
        have h1 := (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf').mp hpf'_pi_num e
        rwa [C.tuple_eval (s := ⊤) (smEdge S) hW_E hfPin_leg e] at h1
      have hcu' (nm : Node S) : coordU S nm z' = V.view (uPin nm) (huPin_num nm) := by
        have h2 : coordU S nm z' = (evalWireMap (smNode S) V nm).hom (projU S z') := by
          obtain ⟨q, hq, hq'⟩ := view_exists z'
          rw [← hq']
          refine view_eq_iff.mpr ?_
          have h : C.act (coordUWire S nm).op q =
              C.act (evalWireMap (smNode S) V nm).op (C.act (projUWire S).op q) :=
            C.act_comp _ _ q
          change C.act (coordUWire S nm).op q - C.act _ (C.act _ q) ∈ C.repr ⊤ V.den
          rw [h, sub_self]; exact (C.repr ⊤ V.den).zero_mem
        rw [h2, hpu'_eq]; refine view_eq_iff.mpr ?_
        have h3 := C.tuple_eval (s := ⊤) (smNode S) hW_N huPin_leg nm
        change C.act (Knobs.eval (fun _ : Node S => V.wire) nm) pu' - uPin nm ∈ C.repr ⊤ V.den
        rw [h3, sub_self]; exact (C.repr ⊤ V.den).zero_mem
      have hcu'_le (nm : Node S) (hle : hval (left nm) ≤ hval k) :
          coordU S nm z' = coordU S nm ((Amb S).view pz hpz) := by
        rw [hcu' nm]; refine view_eq_iff.mpr ?_
        change uPin nm - C.act (coordUWire S nm).op pz ∈ C.repr ⊤ V.den
        dsimp only [uPin]; rw [ite_eq_left hle, sub_self]; exact (C.repr ⊤ V.den).zero_mem
      have hcu'_succ (nm : Node S) (heq : left nm = hFinSucc k) :
          coordU S nm z' = (subtotalWireMap (smEdge S) V (ieval (inPred S) (zip k (right nm)))).hom (projF S z') := by
        rw [hcu' nm, hpf'_eq]; refine view_eq_iff.mpr ?_
        change uPin nm - C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k (right nm)))) pf' ∈ C.repr ⊤ V.den
        dsimp only [uPin]
        have hnot : ¬ (hval (left nm) ≤ hval k) := by rw [heq, hFinSucc_val k]; exact not_le.mpr (nat_lt_succ _)
        rw [ite_eq_right hnot, ite_eq_left heq, sub_self]; exact (C.repr ⊤ V.den).zero_mem
      have hcf' (e : Edge S) : coordF S e z' = V.view (fPin e) (hfPin_num e) := by
        have h2 : coordF S e z' = (evalWireMap (smEdge S) V e).hom (projF S z') := by
          obtain ⟨q, hq, hq'⟩ := view_exists z'
          rw [← hq']
          refine view_eq_iff.mpr ?_
          have h : C.act (coordFWire S e).op q =
              C.act (evalWireMap (smEdge S) V e).op (C.act (projFWire S).op q) :=
            C.act_comp _ _ q
          change C.act (coordFWire S e).op q - C.act _ (C.act _ q) ∈ C.repr ⊤ V.den
          rw [h, sub_self]; exact (C.repr ⊤ V.den).zero_mem
        rw [h2, hpf'_eq]; refine view_eq_iff.mpr ?_
        have h3 := C.tuple_eval (s := ⊤) (smEdge S) hW_E hfPin_leg e
        change C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf' - fPin e ∈ C.repr ⊤ V.den
        rw [h3, sub_self]; exact (C.repr ⊤ V.den).zero_mem
      -- Verify `pf'` agrees with `projF S z` on all `e` with `hval (left e) < hval k`,
      -- and on `left e = k` gives `fPin e ∈ Z ⊓ E k v` (or `V.den` if `|m| > k * R`)!
      have hpf'_box : ∀ e : Edge S,
          (if hval (left e) < hval (hFinSucc k) ∧ |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
           then Z ⊓ S.E (left e) (right (right e)) else ⊥).contains (coordF S e z') := fun e => by
        rw [hcf' e, Sub.view_mem]; dsimp only [fPin]
        rcases lt_trichotomy (hval (left e)) (hval k) with hlt | heq | hgt
        · rw [ite_eq_left hlt]
          have hlt_s : hval (left e) < hval (hFinSucc k) := by rw [hFinSucc_val k]; exact hlt.trans (nat_lt_succ _)
          have h1 := hF e; rw [hFinCast_val k] at h1
          by_cases hm : |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
          · rw [ite_eq_left ⟨hlt_s, hm⟩]; rw [ite_eq_left ⟨hlt, hm⟩] at h1; exact (Sub.view_mem _ _).mp h1
          · rw [ite_eq_right (fun h => hm h.2)]; rw [ite_eq_right (fun h => hm h.2)] at h1; exact (Sub.view_mem _ _).mp h1
        · have hk_eq : left e = k := hFin_val_inj heq
          rw [heq, ite_eq_right (lt_irrefl _), ite_eq_left hk_eq]
          have hlt_s : hval k < hval (hFinSucc k) := by rw [hFinSucc_val k]; exact nat_lt_succ _
          have hg := (hgLift_spec (left (right e))).1
          dsimp only [U_lift] at hg; rw [C.repr_prod] at hg
          by_cases hm : |ZSeg.val (left (right e))| ≤ hnatToInt (hval k) * R
          · rw [ite_eq_left ⟨hlt_s, hm⟩, hk_eq]
            rw [ite_eq_left hm] at hg
            exact ((C.repr_pi (s := ⊤) S.smV S.smV hW_V hZE _).mp hg.1) (right (right e))
          · rw [ite_eq_right (fun h : hval k < hval (hFinSucc k) ∧ _ => hm h.2)]
            rw [ite_eq_right hm] at hg
            exact ((C.repr_pi (s := ⊤) S.smV S.smV hW_V hD_V _).mp hg.1) (right (right e))
        · have hnot : ¬ (hval (left e) < hval (hFinSucc k)) := by
            rw [hFinSucc_val k]; exact not_lt.mpr (nat_succ_le_of_lt hgt)
          rw [ite_eq_right (not_lt.mpr hgt.le),
            ite_eq_right (fun h : left e = k => by rw [h] at hgt; exact lt_irrefl _ hgt),
            ite_eq_right (fun h : hval (left e) < hval (hFinSucc k) ∧ _ => hnot h.1)]
          exact (C.repr ⊤ V.den).zero_mem
      have hpf'_old (p : IPred (Edge S)) (hp_lt : ∀ e, Truth (ieval p e) → hval (left e) < hval k) :
          (subtotalWireMap (smEdge S) V p).hom (projF S z') =
          (subtotalWireMap (smEdge S) V p).hom (projF S ((Amb S).view pz hpz)) := by
        rw [hpf'_eq]; refine view_eq_iff.mpr ?_
        let pf_old : C.Pin ⊤ (Knobs.pi (fun _ : Edge S => V.wire)) := C.act (projFWire S).op pz
        have hsub_act0 : C.act (Knobs.subtotal V.wire p) pf' - C.act (Knobs.subtotal V.wire p) pf_old =
            C.act (Knobs.subtotal V.wire p) (pf' - pf_old) := (C.act_sub _ pf' pf_old).symm
        change C.act (Knobs.subtotal V.wire p) pf' - C.act (Knobs.subtotal V.wire p) pf_old ∈ C.repr ⊤ V.den
        rw [hsub_act0]
        have hleg : LegalFam (fun e : Edge S => if Truth (ieval p e) then V.den else V.num) := by
          intro Q u; obtain ⟨v, hv⟩ := legalMap_of_internal ⟨p, rfl⟩ Q u
          exact C.zoneSpace.patch v ((C.zoneAll _).legal_all V.den Q) ((C.zoneAll _).legal_all V.num Q)
            (fun q hq => by dsimp only; rw [ite_eq_left (by rwa [← congrFun hv q] at hq)])
            (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact h))])
        refine zone_image_subtotal_mask_le (smEdge S) hleg p V.den (fun e he => by rw [ite_eq_left he])
          ⊤ ((C.repr_image _ _ _).mpr ⟨pf' - pf_old, ?_, rfl⟩)
        refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hleg (pf' - pf_old)).mpr fun e => ?_
        rw [C.act_sub, C.tuple_eval (s := ⊤) (smEdge S) hW_E hfPin_leg e]
        split_ifs with he
        · dsimp only [fPin]; rw [ite_eq_left (hp_lt e he)]
          have hce : C.act (coordFWire S e).op pz = C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf_old :=
            C.act_comp _ _ pz
          rw [hce, sub_self]; exact (C.repr ⊤ V.den).zero_mem
        · have hp_old_pi : pf_old ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
            (congrArg (fun Z => pf_old ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp ((projFWire S).n hpz)
          exact (C.repr ⊤ V.num).sub_mem (hfPin_num e)
            ((C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf_old).mp hp_old_pi e)
      refine ⟨hpx'.symm ▸ hxZ, fun nm => ?_, hpf'_box, ?_, fun km hlt => ?_, fun km hlt => ?_⟩
      · -- `boxU` at `hFinSucc k`!
        rw [hcu' nm, Sub.view_mem]; dsimp only [uPin]
        rcases le_or_gt (hval (left nm)) (hval k) with hle | hgt
        · rw [ite_eq_left hle]
          have hle_s : hval (left nm) ≤ hval (hFinSucc k) := by rw [hFinSucc_val k]; exact hle.trans (nat_le_succ _)
          have h1 := hU nm; rw [hFinCast_val k] at h1
          by_cases hm : |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R
          · rw [ite_eq_left ⟨hle_s, hm⟩]; rw [ite_eq_left ⟨hle, hm⟩] at h1; exact (Sub.view_mem _ _).mp h1
          · rw [ite_eq_right (fun h => hm h.2)]; rw [ite_eq_right (fun h => hm h.2)] at h1; exact (Sub.view_mem _ _).mp h1
        · rw [ite_eq_right (not_le.mpr hgt)]
          by_cases heq : left nm = hFinSucc k
          · rw [ite_eq_left heq]
            have hle_s : hval (left nm) ≤ hval (hFinSucc k) := by rw [heq]
            -- Every `e ∈ inPred (k, right nm)` has `fPin e ∈ Z.zone` (and if `|right nm| > (k + 1) * R`, then `|m| > k * R` so `fPin e ∈ V.den`!)
            have hU_edge : LegalFam (fun e : Edge S =>
                (if hval (left e) < hval (hFinSucc k) ∧ |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
                 then Z ⊓ S.E (left e) (right (right e)) else ⊥).zone) := by
              -- same legality proof as `boxF` in `GtrZ`
              intro Q u
              have h1 := internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨u, rfl⟩))
                (internalConst Q.obj (B := fixed ℕ) (hval (hFinSucc k)))
              have h2 := internal_int_abs_le
                (internalComp CutSeq.zsegVal_internal (internalComp in_left (internalComp in_right ⟨u, rfl⟩)))
                (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
                  (internalComp hnatToInt_internal (internalComp (hval_internal N) (internalComp in_left ⟨u, rfl⟩)))
                  (internalConst Q.obj (B := fixed ℤ) R))
              obtain ⟨w, hw⟩ := internal_and_pred h1 h2
              have hE : C.zoneSpace.plot (I := Q) (fun q => Law.code (Z ⊓ S.E (left (ieval u q)) (right (right (ieval u q)))).zone) := by
                have hk' := internalComp in_left ⟨u, rfl⟩
                have hv' := internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right ⟨u, rfl⟩))
                have hnv' : IsInternal (A := Q.obj) (B := fixed ℤ) (fun q => -ZSeg.val (right (right (ieval u q)))) := by
                  obtain ⟨a, ha⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x - y)
                    (internalConst Q.obj (B := fixed ℤ) 0) hv'
                  refine ⟨a, funext fun q => ?_⟩
                  have hsub0 (z0 : Hy ℤ) : hyMap₂ (fun x y : ℤ => x - y) 0 z0 = -z0 := by
                    obtain ⟨j, fz, rfl⟩ := hy_single_germ z0
                    rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm, hyMap₂_germ]
                    change germ j _ = hyMap (fun x : ℤ => -x) (germ j fz)
                    rw [hyMap_germ]; exact germ_eq.mpr (Eventually.of_forall fun _ => zero_sub _)
                  exact (hsub0 _).symm.trans (congrFun ha q)
                have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
                  (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (S.legalA Q _ _ hk' hv') (S.legalA' Q _ _ hk' hnv')
                have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
                  (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp1 ((κ.allArr _ _).legal_all _ Q)
                have hE0 := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
                  (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc1 ((κ.allArr _ _).legal_all _ Q)
                have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) (fun _ => Z.zone) _
                  (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hE0
                have hc2 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
                  (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
                exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
                  (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc2 ((κ.allArr _ _).legal_all _ Q)
              have hw' : ∀ q, Truth (ieval w q) ↔
                  hval (left (ieval u q)) < hval (hFinSucc k) ∧
                  |ZSeg.val (left (right (ieval u q)))| ≤ hnatToInt (hval (left (ieval u q))) * R := hw
              exact C.zoneSpace.patch w hE ((C.zoneAll _).legal_all (⊥ : V.Sub).zone Q)
                (fun q hq => by dsimp only; rw [ite_eq_left ((hw' q).mp hq)])
                (fun q hq => by dsimp only; rw [ite_eq_right (mt (hw' q).mpr hq)])
            have hpf'_pi : pf' ∈ C.repr ⊤ (C.piZone (smEdge S) (fun e =>
                (if hval (left e) < hval (hFinSucc k) ∧ |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
                 then Z ⊓ S.E (left e) (right (right e)) else ⊥).zone)) :=
              (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hU_edge pf').mpr fun e => by
                have h1 := hpf'_box e; rw [hcf' e, Sub.view_mem] at h1
                rwa [C.tuple_eval (s := ⊤) (smEdge S) hW_E hfPin_leg e]
            by_cases hm : |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R
            · rw [ite_eq_left ⟨hle_s, hm⟩]
              exact zone_image_subtotal_mask_le (smEdge S) hU_edge (ieval (inPred S) (zip k (right nm))) Z.zone
                (fun e _ => by
                  split_ifs
                  · exact Sub.cut5_zone_le.mpr inf_le_left
                  · exact Z.lo)
                ⊤ ((C.repr_image _ _ _).mpr ⟨pf', hpf'_pi, rfl⟩)
            · rw [ite_eq_right (fun h => hm h.2)]
              refine zone_image_subtotal_mask_le (smEdge S) hU_edge (ieval (inPred S) (zip k (right nm))) V.den
                (fun e he => ?_) ⊤ ((C.repr_image _ _ _).mpr ⟨pf', hpf'_pi, rfl⟩)
              obtain ⟨hk_eq, hsum_eq⟩ := (truth_inPred S (zip k (right nm)) e).mp he
              rw [left_zip] at hk_eq; rw [right_zip] at hsum_eq
              have hnot_m : ¬ (|ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R) := fun hle_m => by
                apply hm
                rw [heq, hFinSucc_val k, ← hsum_eq]
                rw [hk_eq] at hle_m
                have hR_le : -R ≤ R := by
                  obtain ⟨j, fR, hfR⟩ := hy_single_germ R
                  have hnn := S.nnR; rw [← hfR] at hnn ⊢
                  rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
                  change hyMap (fun z0 : ℤ => -z0) (germ j fR) ≤ germ j fR
                  rw [hyMap_germ]
                  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hnn).mono fun _ h => by omega)
                have hv_lo : -R ≤ ZSeg.val (right (right e)) := zseg_lo _
                have hv_hi : ZSeg.val (right (right e)) ≤ R := zseg_hi hR_le _
                obtain ⟨j1, fa, fb, ha, hb⟩ := hy_pair_germ (ZSeg.val (left (right e))) (ZSeg.val (right (right e)))
                obtain ⟨j2, fk', fR, hfk', hfR⟩ := hy_pair_germ (hval k) R
                let j := j1.joint j2
                let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
                let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
                have ea : ZSeg.val (left (right e)) = germ j (fun s => fa (q1 s)) := reindexGerm ha.symm q1
                have eb : ZSeg.val (right (right e)) = germ j (fun s => fb (q1 s)) := reindexGerm hb.symm q1
                have ek : hval k = germ j (fun s => fk' (q2 s)) := reindexGerm hfk'.symm q2
                have eR : R = germ j (fun s => fR (q2 s)) := reindexGerm hfR.symm q2
                have hle_g : ∀ᶠ s in base j, |fa (q1 s)| ≤ (fk' (q2 s) : ℤ) * fR (q2 s) := by
                  rw [ea, ek, eR, abs_germ] at hle_m
                  have hmul : hnatToInt (germ j (fun s => fk' (q2 s))) * germ j (fun s => fR (q2 s)) =
                      germ j (fun s => (fk' (q2 s) : ℤ) * fR (q2 s)) := by
                    simp only [hnatToInt, hyMap_germ]
                    change hyMap₂ (fun x y : ℤ => x * y) (germ j _) (germ j _) = _; rw [hyMap₂_germ]
                  rw [hmul] at hle_m; exact (hyPred₂_iff (· ≤ ·)).mp hle_m
                have hv_lo_g : ∀ᶠ s in base j, -fR (q2 s) ≤ fb (q1 s) := by
                  rw [eb, eR] at hv_lo
                  change hyMap (fun z0 : ℤ => -z0) (germ j _) ≤ germ j _ at hv_lo
                  rw [hyMap_germ] at hv_lo; exact (hyPred₂_iff (· ≤ ·)).mp hv_lo
                have hv_hi_g : ∀ᶠ s in base j, fb (q1 s) ≤ fR (q2 s) := by
                  rw [eb, eR] at hv_hi; exact (hyPred₂_iff (· ≤ ·)).mp hv_hi
                rw [ea, eb, ek, eR]
                have hlhs : |germ j (fun s => fa (q1 s)) + germ j (fun s => fb (q1 s))| =
                    germ j (fun s => |fa (q1 s) + fb (q1 s)|) := by
                  change |hyMap₂ (fun x y : ℤ => x + y) (germ j _) (germ j _)| = _
                  rw [hyMap₂_germ, abs_germ]
                have hrhs : hnatToInt (germ j (fun s => fk' (q2 s)) + 1) * germ j (fun s => fR (q2 s)) =
                    germ j (fun s => ((fk' (q2 s) + 1 : ℕ) : ℤ) * fR (q2 s)) := by
                  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
                  change hnatToInt (hyMap₂ (· + ·) (germ j _) (germ j _)) * germ j _ = _
                  rw [hyMap₂_germ]; simp only [hnatToInt, hyMap_germ]
                  change hyMap₂ (fun x y : ℤ => x * y) (germ j _) (germ j _) = _; rw [hyMap₂_germ]
                rw [hlhs, hrhs]; refine (hyPred₂_iff (· ≤ ·)).mpr ?_
                filter_upwards [hle_g, hv_lo_g, hv_hi_g] with s h1 h2 h3
                have h1' := abs_le.mp h1
                have h4 : ((fk' (q2 s) + 1 : ℕ) : ℤ) * fR (q2 s) = (fk' (q2 s) : ℤ) * fR (q2 s) + fR (q2 s) := by
                  push_cast; ring
                rw [h4]; exact abs_le.mpr ⟨by omega, by omega⟩
              rw [ite_eq_right (fun h => hnot_m h.2)]; exact le_rfl
          · rw [ite_eq_right heq]
            have hnot : ¬ (hval (left nm) ≤ hval (hFinSucc k)) := fun hle' => by
              have hge : hval (hFinSucc k) ≤ hval (left nm) := by rw [hFinSucc_val k]; exact nat_succ_le_of_lt hgt
              exact heq (hFin_val_inj (le_antisymm hle' hge))
            rw [ite_eq_right (fun h => hnot h.1)]; exact (C.repr ⊤ V.den).zero_mem
      · -- `eq1`: `u'(0, 0) = x`
        rw [hcu'_le _ (by rw [left_zip, hFinZero_val N]; exact nat_zero_le _), hpx']
        exact heq1
      · -- `eq2` at `hval (left km) < hval k + 1`
        rw [hFinSucc_val k] at hlt
        have hle : hval (left km) ≤ hval k := nat_le_of_lt_succ hlt
        rcases hle.lt_or_eq with hlt' | heq
        · rw [hcu'_le _ (by rw [left_zip, hFinCast_val]; exact hlt'.le),
            hpf'_old (ieval (outPred S) km) (fun e he => by rw [((truth_outPred S km e).mp he).1]; exact hlt')]
          exact hout km (by rwa [hFinCast_val k])
        · have hk_eq : left km = k := hFin_val_inj heq
          rw [hk_eq, hcu'_le _ (by rw [left_zip, hFinCast_val k]), hpf'_eq]
          -- `subtotal (outPred (k, m)) pf' = codiag_v (fst (gLift m)) = yPin m - snd (gLift m) ≡ yPin m (mod V.den)`!
          obtain ⟨ι, hι_fun⟩ :=
            zip_internal (internalConst (Vset S) k) (zip_internal (internalConst (Vset S) (right km)) (internalId (Vset S)))
          have hι : ∀ v, ieval ι v = zip k (zip (right km) v) := fun v => (congrFun hι_fun v).symm
          have hι_inj : Function.Injective (ieval ι) := fun a b hab => by
            rw [hι a, hι b] at hab; simpa only [right_zip] using congrArg (fun e => right (right e)) hab
          have hpb := act_subtotal_pullback_inj S.smV (smEdge S) (C.piZone (smEdge S) (fun _ => V.num))
            ι hι_inj (ieval (outPred S) (zip k (right km))) (Knobs.fullIPred (Vset S))
            (fun e he => by
              obtain ⟨h1, h2⟩ := (truth_outPred S (zip k (right km)) e).mp he
              rw [left_zip] at h1; rw [right_zip] at h2
              exact ⟨right (right e), by rw [hι, ← h1, ← h2, prod_eta, prod_eta]⟩)
            (fun v => ⟨fun _ => by rw [hι v, truth_outPred, left_zip, right_zip, left_zip, right_zip]; exact ⟨rfl, left_zip _ v⟩,
              fun _ => truth_fullIPred v⟩)
            pf' hpf'_pi_num
          have hkm_eta : zip k (right km) = km := by rw [← hk_eq, prod_eta]
          refine view_eq_iff.mpr ?_
          have hpull_eq : C.act (Knobs.tuple (fun v : Vset S => Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v))) pf' =
              C.act (Knobs.fst (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (right km)) := by
            apply C.tuple_ext (s := ⊤) S.smV hW_V
            intro v
            have h1 : C.act (Knobs.eval (fun _ : Vset S => V.wire) v)
                  (C.act (Knobs.tuple (fun v' : Vset S => Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v'))) pf') =
                C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval ι v)) pf' :=
              (C.act_comp _ _ pf').symm.trans (congrArg (fun op => C.act op pf')
                (κ.coherent.eval_tuple (i := v) hW_V
                  (fun Q u => EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
                    (row_const V.wire) (boxedU_of_internal (internalComp ⟨ι, rfl⟩ ⟨u, rfl⟩)))))
            rw [h1, hι v, C.tuple_eval (s := ⊤) (smEdge S) hW_E hfPin_leg]
            dsimp only [fPin]; rw [left_zip, right_zip, left_zip, right_zip, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
          have hact_eq : C.act (Knobs.subtotal V.wire (ieval (outPred S) km)) pf' =
              C.act (Knobs.codiag (Vset S) V.wire)
                (C.act (Knobs.fst (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (right km))) := by
            rw [← hkm_eta, hpb, C.act_comp, hpull_eq, right_zip]; rfl
          have hspec := hgLift_spec (right km)
          have hsnd : C.act (Knobs.snd (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (right km)) ∈ C.repr ⊤ V.den :=
            ((C.repr_prod _ _ _).mp hspec.1).2
          have hfeq := hspec.2
          dsimp only [fLift] at hfeq
          rw [C.act_add_map, C.act_comp] at hfeq
          have hsub_eq : yPin (right km) - C.act (Knobs.subtotal V.wire (ieval (outPred S) km)) pf' =
              C.act (Knobs.snd (Knobs.pi (fun _ : Vset S => V.wire)) V.wire) (gLift (right km)) := by
            rw [hact_eq, ← hfeq]; abel
          change yPin (right km) - C.act (Knobs.subtotal V.wire (ieval (outPred S) km)) pf' ∈ C.repr ⊤ V.den
          rw [hsub_eq]; exact hsnd
      · -- `eq3` at `hval (left km) < hval k + 1`
        rw [hFinSucc_val k] at hlt
        have hle : hval (left km) ≤ hval k := nat_le_of_lt_succ hlt
        rcases hle.lt_or_eq with hlt' | heq
        · have hle_s : hval (hFinSucc (left km)) ≤ hval k := by rw [hFinSucc_val]; exact nat_succ_le_of_lt hlt'
          rw [hcu'_le _ (by rw [left_zip]; exact hle_s),
            hpf'_old (ieval (inPred S) km) (fun e he => by rw [((truth_inPred S km e).mp he).1]; exact hlt')]
          exact hin km (by rwa [hFinCast_val k])
        · have hk_eq : left km = k := hFin_val_inj heq
          rw [hk_eq, hcu'_succ _ (left_zip _ _), right_zip]
          have hkm_eta : zip k (right km) = km := by rw [← hk_eq, prod_eta]
          rw [hkm_eta]
    · change (WireMap.fst V _).hom z' = _; rw [WireMap.fst_apply, fst_pair]
  -- Combine Step A and Step B via `leak_image_le`!
  have hle1 : subLeak ((projX S).image (GtrZ S Z (hFinCast k))) ((projX S).image (GtrZ S Z (hFinSucc k))) ≤
      subLeak ((projX S).image (GtrZ S Z (hFinCast k))) ((projX S).image D) :=
    subLeak_mono_right _ hlift
  have hle2 : subLeak ((projX S).image (GtrZ S Z (hFinCast k))) ((projX S).image D) ≤
      subLeak (GtrZ S Z (hFinCast k)) D := leak_image_le (projX S) _ _
  exact (hle1.trans hle2).trans hleak_D

/-- **Theorem 4 (`GtrZ_image_leak_le`)**: Telescoped `Z`-restricted lift lower bound! -/
theorem GtrZ_image_leak_le (Z : V.Sub) (r : Tset S) :
    subLeak Z ((projX S).image (GtrZ S Z r)) ≤
      cardM S * hsum (I := Kset S) (fun k => if hval k < hval r then S.stepPortsErr Z k else 0) := by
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
  -- Legality of `i ↦ (projX S).image (GtrZ S Z (ieval emb i))` follows identically from `GtrZ` legality + `Hom.image_zone`!
  have hIm_leg : LegalFam (fun i : HFin (rNat + 1) => ((projX S).image (GtrZ S Z (ieval emb i))).zone) := by
    intro Q u
    obtain ⟨w, hw⟩ := legalMap_of_internal ⟨emb, rfl⟩ Q u
    have hG : C.zoneSpace.plot (I := Q) (fun q => Law.code (GtrZ S Z (ieval emb (ieval u q))).zone) := by
      have h1 := S.legal_GtrZ Z Q w; convert h1 using 1; funext q; rw [← congrFun hw q]
    have hp1 := C.legal_prodZone (fun _ => (Amb S).wire) (fun _ => V.wire) _ (fun _ => V.num)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hG ((C.zoneAll _).legal_all _ Q)
    have hp2 := C.legal_prodZone (fun _ => Knobs.prod (Amb S).wire V.wire) (fun _ => Knobs.prod (Amb S).wire V.wire)
      (fun _ => (projX S).graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      ((C.zoneAll _).legal_all _ Q) hp1
    have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (Amb S).wire V.wire))
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
    have hlg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
    have him := C.legal_imageZone _ _ _ (fun _ => Knobs.snd (Amb S).wire V.wire)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hlg ((κ.allArr _ _).legal_all _ Q)
    convert him using 1; funext q; congr 1; exact Hom.image_zone (projX S) _
  have hsmR1 : G.Small (HFin (rNat + 1)) :=
    ⟨(finite_fin (rNat + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mr (mod_one G)⟩
  obtain ⟨uI, huI⟩ := FrameMetric.legalSubVal_dim (small_testable hsmR1) hIm_leg
  have htel := hsum_hFin_step' mr (f := fun i => -((projX S).image (GtrZ S Z (ieval emb i))).dim) (by
    obtain ⟨w, hw⟩ := approx_sub (approx_const (HFin (rNat + 1)) (0 : G.R)) ⟨uI, huI⟩
    exact ⟨w, fun i => by simpa only [zero_sub] using hw i⟩)
  have h0 : ieval emb (hFinZero rNat) = hFinZero N := hFin_val_inj (by rw [hemb, hFinZero_val, hFinZero_val])
  have hr_eq : ieval emb (hFinLast rNat) = r := hFin_val_inj (by rw [hemb, hFinLast_val])
  rw [h0, hr_eq, GtrZ_zero_image S Z] at htel
  have hle_Z : (projX S).image (GtrZ S Z r) ≤ Z := by
    apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
    exact (Hom.mem_preimage _ _ _).mpr ((mem_GtrZ S).mp hz).1
  have hlk_eq : subLeak Z ((projX S).image (GtrZ S Z r)) = -((projX S).image (GtrZ S Z r)).dim - -Z.dim := by
    unfold subLeak; rw [inf_of_le_right hle_Z]; ring
  rw [hlk_eq, ← htel]
  obtain ⟨embK, hembK⟩ : ∃ embK : Arr (HFin rNat) (Kset S), ∀ i, hval (ieval embK i) = hval i :=
    hFin_embed (hFin_val_le r)
  have hsmR : G.Small (HFin rNat) := ⟨(finite_fin rNat).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mr⟩
  have hlhs_app : ∃ u, Approx (fun i : HFin rNat =>
      -((projX S).image (GtrZ S Z (ieval emb (hFinSucc i)))).dim -
      -((projX S).image (GtrZ S Z (ieval emb (hFinCast i)))).dim) u := by
    have hleg1 : LegalFam (fun i : HFin rNat => ((projX S).image (GtrZ S Z (ieval emb (hFinSucc i)))).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := legalMap_of_internal (hFinSucc_internal rNat) Q u
      have heq : (fun q => Law.code ((projX S).image (GtrZ S Z (ieval emb (hFinSucc (ieval u q))))).zone) =
          (fun q => Law.code ((projX S).image (GtrZ S Z (ieval emb (ieval w q)))).zone) :=
        funext fun q => by rw [← congrFun hw q]
      exact heq ▸ hIm_leg Q w
    have hleg2 : LegalFam (fun i : HFin rNat => ((projX S).image (GtrZ S Z (ieval emb (hFinCast i)))).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := legalMap_of_internal (hFinCast_internal rNat) Q u
      have heq : (fun q => Law.code ((projX S).image (GtrZ S Z (ieval emb (hFinCast (ieval u q))))).zone) =
          (fun q => Law.code ((projX S).image (GtrZ S Z (ieval emb (ieval w q)))).zone) :=
        funext fun q => by rw [← congrFun hw q]
      exact heq ▸ hIm_leg Q w
    obtain ⟨u1, hu1⟩ := FrameMetric.legalSubVal_dim (small_testable hsmR) hleg1
    obtain ⟨u2, hu2⟩ := FrameMetric.legalSubVal_dim (small_testable hsmR) hleg2
    obtain ⟨w, hw⟩ := approx_sub ⟨u2, hu2⟩ ⟨u1, hu1⟩; exact ⟨w, fun i => by simpa only [neg_sub_neg] using hw i⟩
  obtain ⟨ue, hue⟩ := S.stepPortsErr_approx Z
  have hrhs_app : ∃ u, Approx (fun i : HFin rNat => cardM S * S.stepPortsErr Z (ieval embK i)) u := by
    obtain ⟨w1, hw1⟩ := internalComp ⟨ue, rfl⟩ ⟨embK, rfl⟩
    obtain ⟨w2, hw2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y)
      (internalConst (HFin rNat) (B := fixed ℝ) (cardM S).val) ⟨w1, rfl⟩
    refine ⟨w2, fun i => ?_⟩
    change G.Tiny (ieval w2 i - (cardM S).val * (S.stepPortsErr Z (ieval embK i)).val)
    rw [← congrFun hw2 i, ← congrFun hw1 i]
    change G.Tiny ((cardM S).val * ieval ue (ieval embK i) - (cardM S).val * (S.stepPortsErr Z (ieval embK i)).val)
    rw [← mul_sub, mul_comm]
    exact tiny_mul_mod (hue (ieval embK i)) (mod_mem (cardM S).property)
  have hsum_r := hsum_le hsmR hlhs_app hrhs_app fun i => by
    have hc : ieval emb (hFinCast i) = hFinCast (ieval embK i) :=
      hFin_val_inj (by rw [hemb, hFinCast_val, hFinCast_val, hembK])
    have hs : ieval emb (hFinSucc i) = hFinSucc (ieval embK i) :=
      hFin_val_inj (by rw [hemb, hFinSucc_val, hFinSucc_val, hembK])
    rw [hc, hs, neg_sub_neg]
    have h1 : ((projX S).image (GtrZ S Z (hFinCast (ieval embK i)))).dim -
        ((projX S).image (GtrZ S Z (hFinSucc (ieval embK i)))).dim ≤
        subLeak ((projX S).image (GtrZ S Z (hFinCast (ieval embK i))))
                ((projX S).image (GtrZ S Z (hFinSucc (ieval embK i)))) := by
      unfold subLeak
      have hdm := sub_dim_mono (inf_le_right :
        ((projX S).image (GtrZ S Z (hFinCast (ieval embK i)))) ⊓
        ((projX S).image (GtrZ S Z (hFinSucc (ieval embK i)))) ≤
        ((projX S).image (GtrZ S Z (hFinSucc (ieval embK i)))))
      linarith
    exact h1.trans (GtrZ_image_step_leak S Z (ieval embK i))
  have hreidx : hsum (I := HFin rNat) (fun i => cardM S * S.stepPortsErr Z (ieval embK i)) =
      cardM S * hsum (I := Kset S) (fun k => if hval k < hval r then S.stepPortsErr Z k else 0) := by
    have he1 : ∃ u, Approx (fun i : HFin rNat => S.stepPortsErr Z (ieval embK i)) u := by
      obtain ⟨w1, hw1⟩ := internalComp ⟨ue, rfl⟩ ⟨embK, rfl⟩
      exact ⟨w1, fun i => by rw [← congrFun hw1 i]; exact hue (ieval embK i)⟩
    rw [hsum_mul_left hsmR (cardM S) he1]
    congr 1
    exact hsum_hFin_init S.modN mr embK hembK ⟨ue, hue⟩
  exact hsum_r.trans_eq hreidx

end LiftBounds

end DpLift

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

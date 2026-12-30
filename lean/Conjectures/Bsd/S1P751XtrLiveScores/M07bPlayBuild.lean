import Conjectures.Bsd.S1P751XtrLiveScores.M07aPlayDeck

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Build (with `Deck.write` via `dpRayPath_fold`, ZERO `Writes O`!),
   Play/Move, and Play/Dance for S1P751XtrLiveScores. -/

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
open W1.ScaleSeq (Q QN)
open W2.HX (Obs Knobs Sig)
open W3.XTR (Bit hpermApply accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open DpCore SubtotalOps DpGraph DpConstruct DpBounds DpKerAndLift DpLift DpMain DpStepAdd
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject PlayerDials PlayDeck
open scoped Classical

namespace PlayBuild

/-! ## 1. Parametric `dpFlag` Legality over Any Parameter Space `Θ` -/

section ParametricDp
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ}

private theorem internal_int_neg {I : Obj.{0}} {f : I → Hy ℤ}
    (hf : IsInternal (A := I) (B := fixed ℤ) f) :
    IsInternal (A := I) (B := fixed ℤ) (fun i => -f i) :=
  unaryInternalP Neg.neg hf

private theorem internal_int_le_P {I : Obj.{0}} {f g : I → Hy ℤ}
    (hf : IsInternal (A := I) (B := fixed ℤ) f) (hg : IsInternal (A := I) (B := fixed ℤ) g) :
    ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ f i ≤ g i := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x ≤ y) hf hg
  refine ⟨q, fun i => ?_⟩
  rw [← congrFun hq i]
  obtain ⟨j, ff, fg, hff, hfg⟩ := hy_pair_germ (f i) (g i)
  rw [← hff, ← hfg, hyMap₂_germ]
  have ht (p : Sample → Prop) : Truth (germ j p) ↔ ∀ᶠ k in base j, p k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j p)).val = (gc Prop True).val ↔ germ j p = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht]; exact (hyPred₂_iff (· ≤ ·)).symm

private theorem internal_int_abs_le_P {I : Obj.{0}} {f g : I → Hy ℤ}
    (hf : IsInternal (A := I) (B := fixed ℤ) f) (hg : IsInternal (A := I) (B := fixed ℤ) g) :
    ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ |f i| ≤ g i := by
  have h1 := PlayDeck.internal_and_pred (internal_int_le_P hf hg) (internal_int_le_P (internal_int_neg hf) hg)
  obtain ⟨p, hp⟩ := h1
  refine ⟨p, fun i => ?_⟩
  rw [hp i]
  obtain ⟨j, ff, fg, hff, hfg⟩ := hy_pair_germ (f i) (g i)
  rw [← hff, ← hfg]
  change (hyPred₂ (· ≤ ·) _ _ ∧ hyPred₂ (· ≤ ·) (hyMap Neg.neg _) _) ↔
    hyPred₂ (· ≤ ·) (hyMap₂ max _ (hyMap Neg.neg _)) _
  rw [hyMap_germ, hyMap₂_germ max, hyPred₂_iff, hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun ⟨a, b⟩ => (a.and b).mono fun k ⟨h1, h2⟩ => max_le h1 h2,
    fun h => ⟨h.mono fun k hk => le_trans (le_max_left _ _) hk, h.mono fun k hk => le_trans (le_max_right _ _) hk⟩⟩

private theorem internal_nat_le_P {I : Obj.{0}} {f g : I → Hy ℕ}
    (hf : IsInternal (A := I) (B := fixed ℕ) f) (hg : IsInternal (A := I) (B := fixed ℕ) g) :
    ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ f i ≤ g i := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x ≤ y) hf hg
  refine ⟨q, fun i => ?_⟩
  rw [← congrFun hq i]
  obtain ⟨j, ff, fg, hff, hfg⟩ := hy_pair_germ (f i) (g i)
  rw [← hff, ← hfg, hyMap₂_germ]
  have ht (p : Sample → Prop) : Truth (germ j p) ↔ ∀ᶠ k in base j, p k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j p)).val = (gc Prop True).val ↔ germ j p = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht]; exact (hyPred₂_iff (· ≤ ·)).symm

private theorem legalFam_preimage_fixed_P {X Y : C.Obj} (f : Hom X Y) {I : Obj.{0}}
    {U : I → Y.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (f.preimage (U i)).zone) := by
  intro Q u
  have h1 := C.legal_prodZone (fun _ => X.wire) (fun _ => Y.wire) (fun _ => X.num) (fun q => (U (ieval u q)).zone)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) (hU Q u)
  have h2 := C.legal_prodZone (fun _ => Knobs.prod X.wire Y.wire) (fun _ => Knobs.prod X.wire Y.wire)
    (fun _ => f.graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) h1
  have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod X.wire Y.wire))
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) h2 ((κ.allArr _ _).legal_all _ Q)
  have hi1 := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  have hi2 := C.legal_imageZone _ _ _ (fun _ => Knobs.fst X.wire Y.wire)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hi1 ((κ.allArr _ _).legal_all _ Q)
  have heq : (fun q => Law.code (f.preimage (U (ieval u q))).zone) = _ :=
    funext fun q => congrArg Law.code (Hom.preimage_zone f (U (ieval u q)))
  rw [heq]; exact hi2

/-- Joint legality of `(θ, r, t) ↦ (dpCut (S θ) r t).zone` over ANY parameter space `Θ`
    whenever `S : Θ → CutSeq V N R` has jointly legal `A` and `A'`. -/
theorem legal_dpCut_family {Θ : Obj.{0}} (S : Θ → CutSeq V N R) (θ0 : Θ)
    (hA_leg : ∀ (Q : Probe) (θ : Q → Θ) (k : Q → HFin N) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun q => Law.code ((S (θ q)).A (k q) (t q)).zone))
    (hA'_leg : ∀ (Q : Probe) (θ : Q → Θ) (k : Q → HFin N) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun q => Law.code ((S (θ q)).A' (k q) (t q)).zone)) :
    ∀ (Q : Probe) (θ : Q → Θ) (r : Q → HFin (N + 1)) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) r → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun q => Law.code (dpCut (S (θ q)) (r q) (t q)).zone) := by
  let S0 := S θ0
  have hAmb_eq (θ : Θ) : Amb (S θ) = Amb S0 := rfl
  have hGtr_leg : LegalFam (I := ProdObj Θ (HFin (N + 1))) (fun p => (Gtr (S (left p)) (right p)).zone) := by
    have hinf5 (U1 U2 : ProdObj Θ (HFin (N + 1)) → (Amb S0).Sub)
        (h1 : LegalFam (fun p => (U1 p).zone)) (h2 : LegalFam (fun p => (U2 p).zone)) :
        LegalFam (fun p => (U1 p ⊓ U2 p).zone) := legalFam_inf_sub h1 h2
    -- Unfold `Gtr (S (left p)) (right p) = boxX ⊓ boxU ⊓ boxF ⊓ eq1Sub ⊓ eq2 ⊓ eq3`:
    refine hinf5 _ _ (hinf5 _ _ (hinf5 _ _ (hinf5 _ _ (hinf5 _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact legalFam_const_sub ((projX S0).preimage ⊤)
    · apply legalFam_preimage_fixed_P (projU S0)
      intro Q u
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Node S0)) (fun _ => smNode S0)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hneP : Nonempty P
        · obtain ⟨p0⟩ := hneP
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have hrp : IsInternal (A := P.obj) (fun p => right (ieval u (ieval v p))) :=
            internalComp in_right (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
          obtain ⟨pc, hpc⟩ := PlayDeck.internal_and_pred
            (internal_nat_le_P (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩))
              (internalComp (hval_internal (N + 1)) hrp))
            (internal_int_abs_le_P (internalComp CutSeq.zsegVal_internal (internalComp in_right ⟨ka, rfl⟩))
              (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
                (unaryInternalP (fun n : ℕ => (n : ℤ)) (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩)))
                (internalConst P.obj (B := fixed ℤ) R)))
          exact C.zoneSpace.patch pc ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpc p).mp hp) h)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpc p).mpr h) hp)
        · exact C.zoneSpace.empty hneP _
    · apply legalFam_preimage_fixed_P (projF S0)
      intro Q u
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Edge S0)) (fun _ => smEdge S0)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hneP : Nonempty P
        · obtain ⟨p0⟩ := hneP
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have hθp : IsInternal (A := P.obj) (fun p => left (ieval u (ieval v p))) :=
            internalComp in_left (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
          have hrp : IsInternal (A := P.obj) (fun p => right (ieval u (ieval v p))) :=
            internalComp in_right (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
          have hkp : IsInternal (A := P.obj) (fun p => left (ieval ka p)) := internalComp in_left ⟨ka, rfl⟩
          have hvp : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => ZSeg.val (right (right (ieval ka p)))) :=
            internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right ⟨ka, rfl⟩))
          have hA := hA_leg P _ _ _ hθp hkp hvp
          have hA' := hA'_leg P _ _ _ hθp hkp (internal_int_neg hvp)
          have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
            (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hA hA'
          have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hp1 ((κ.allArr _ _).legal_all _ P)
          have hE := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hc1 ((κ.allArr _ _).legal_all _ P)
          have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) (fun _ => (⊤ : V.Sub).zone) _
            (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) ((C.zoneAll _).legal_all _ P) hE
          have hc2 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hp2 ((κ.allArr _ _).legal_all _ P)
          have hTE := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hc2 ((κ.allArr _ _).legal_all _ P)
          obtain ⟨pc, hpc⟩ := PlayDeck.internal_and_pred
            (LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) hkp) (internalComp (hval_internal (N + 1)) hrp))
            (internal_int_abs_le_P (internalComp CutSeq.zsegVal_internal (internalComp in_left (internalComp in_right ⟨ka, rfl⟩)))
              (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
                (unaryInternalP (fun n : ℕ => (n : ℤ)) (internalComp (hval_internal N) hkp))
                (internalConst P.obj (B := fixed ℤ) R)))
          exact C.zoneSpace.patch pc hTE ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpc p).mp hp) h)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpc p).mpr h) hp)
        · exact C.zoneSpace.empty hneP _
    · exact legalFam_const_sub (eq1Sub S0)
    · apply legalFam_preimage_fixed_P (outEqWire S0).hom
      intro Q u
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (KM S0)) (fun _ => smKM S0)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hneP : Nonempty P
        · obtain ⟨p0⟩ := hneP
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have hrp : IsInternal (A := P.obj) (fun p => right (ieval u (ieval v p))) :=
            internalComp in_right (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
          obtain ⟨pa, hpa⟩ := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
            (internalComp (hval_internal (N + 1)) hrp)
          exact C.zoneSpace.patch pa ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpa p).mp hp) h)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpa p).mpr h) hp)
        · exact C.zoneSpace.empty hneP _
    · apply legalFam_preimage_fixed_P (inEqWire S0).hom
      intro Q u
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (KM S0)) (fun _ => smKM S0)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hneP : Nonempty P
        · obtain ⟨p0⟩ := hneP
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have hrp : IsInternal (A := P.obj) (fun p => right (ieval u (ieval v p))) :=
            internalComp in_right (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
          obtain ⟨pa, hpa⟩ := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
            (internalComp (hval_internal (N + 1)) hrp)
          exact C.zoneSpace.patch pa ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpa p).mp hp) h)
            (fun p hp => by dsimp only; rw [hkeq p]; split_ifs with h <;> first | rfl | exact absurd ((hpa p).mpr h) hp)
        · exact C.zoneSpace.empty hneP _
  have hRtr_leg (Q : Probe) (θ : Q → Θ) (r : Q → HFin (N + 1)) (m : Q → Mset S0)
      (hθ : IsInternal (A := Q.obj) θ) (hr : IsInternal (A := Q.obj) r) (hm : IsInternal (A := Q.obj) m) :
      C.zoneSpace.plot (I := Q) (fun q => Law.code (Rtr (S (θ q)) (r q) (m q)).zone) := by
    obtain ⟨wG, hwG⟩ := zip_internal hθ hr
    have hG : C.zoneSpace.plot (I := Q) (fun q => Law.code (Gtr (S (θ q)) (r q)).zone) := by
      have h1 := hGtr_leg Q wG
      have heq : (fun q => Law.code (Gtr (S (θ q)) (r q)).zone) =
          fun q => Law.code (Gtr (S (left (ieval wG q))) (right (ieval wG q))).zone :=
        funext fun q => by rw [← congrFun hwG q, left_zip, right_zip]
      rw [heq]; exact h1
    obtain ⟨wN, hwN⟩ := zip_internal hr hm
    have hcu : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S0 (zip (r q) (m q))).op) :=
      EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S0)) (fun _ => κ.arity (smNode S0))
          (row_const V.wire) (boxedU_of_internal ⟨wN, hwN⟩))
        ((κ.allArr _ _).legal_all (projUWire S0).op Q)
    have him := C.legal_imageZone (fun _ => (Amb S0).wire) (fun _ => V.wire)
      (fun q => (Gtr (S (θ q)) (r q)).zone) (fun q => (coordUWire S0 (zip (r q) (m q))).op)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hG hcu
    have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => V.den)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all V.den Q)
    have hsum := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
    have heq : (fun q => Law.code (Rtr (S (θ q)) (r q) (m q)).zone) = _ :=
      funext fun q => congrArg Law.code (Hom.wireMap_image_zone (coordUWire (S (θ q)) (zip (r q) (m q))) (Gtr (S (θ q)) (r q)))
    rw [heq]; exact hsum
  intro Q θ r t hθ hr ht
  have hpi : C.zoneSpace.plot (I := Q) (fun q => Law.code
      (C.piZone S0.smM (A := fun _ : Mset S0 => V.wire)
        (fun m => (if t q ≤ ZSeg.val m then Rtr (S (θ q)) (r q) m else (⊥ : V.Sub)).zone))) := by
    apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Mset S0)) (fun _ => S0.smM)
    · intro P _ _ _; exact κ.allWire.legal_all V.wire P
    · intro P v k hk
      by_cases hneP : Nonempty P
      · obtain ⟨p0⟩ := hneP
        obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
        have hθp := internalComp hθ ⟨v, rfl⟩
        have hrp := internalComp hr ⟨v, rfl⟩
        have htp := internalComp ht ⟨v, rfl⟩
        obtain ⟨pt, hpt⟩ := internal_int_le_P htp (internalComp CutSeq.zsegVal_internal ⟨ka, rfl⟩)
        exact C.zoneSpace.patch pt (hRtr_leg P _ _ _ hθp hrp ⟨ka, rfl⟩) ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
          (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hpt p).mp hp)])
          (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (mt (hpt p).mpr hp)])
      · exact C.zoneSpace.empty hneP _
  have him : C.zoneSpace.plot (I := Q) (fun q => Law.code (Ucut (S (θ q)) (r q) (t q)).zone) := by
    have hp1 := C.legal_prodZone (fun _ => (objPow S0.smM V).wire) (fun _ => V.wire) _ (fun _ => V.num)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hpi ((C.zoneAll _).legal_all _ Q)
    have hp2 := C.legal_prodZone (fun _ => Knobs.prod (objPow S0.smM V).wire V.wire)
      (fun _ => Knobs.prod (objPow S0.smM V).wire V.wire) (fun _ => (codiagHom S0.smM V).graph.zone) _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hp1
    have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (objPow S0.smM V).wire V.wire))
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
    have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
    have hres := C.legal_imageZone _ _ _ (fun _ => Knobs.snd (objPow S0.smM V).wire V.wire)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
    have heq : (fun q => Law.code (Ucut (S (θ q)) (r q) (t q)).zone) = _ :=
      funext fun q => congrArg Law.code (Hom.image_zone (codiagHom (S (θ q)).smM V) _)
    rw [heq]; exact hres
  obtain ⟨ple, hple⟩ := internal_int_le_P ht (internalConst Q.obj (B := fixed ℤ) (-S0.M))
  exact C.zoneSpace.patch ple ((C.zoneAll _).legal_all (⊤ : V.Sub).zone Q) him
    (fun q hq => by unfold dpCut; split_ifs with h <;> first | rfl | exact absurd ((hple q).mp hq) h)
    (fun q hq => by unfold dpCut; split_ifs with h <;> first | rfl | exact absurd ((hple q).mpr h) hq)

/-- Joint `LegalField` of `dpFlag (S θ) r` over `(θ, r)` with uniform integer grain on `[-M, M]`. -/
theorem dpFlag_legal_family {Θ : Obj.{0}} (S : Θ → CutSeq V N R) (θ0 : Θ)
    (hA_leg : ∀ (Q : Probe) (θ : Q → Θ) (k : Q → HFin N) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun q => Law.code ((S (θ q)).A (k q) (t q)).zone))
    (hA'_leg : ∀ (Q : Probe) (θ : Q → Θ) (k : Q → HFin N) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun q => Law.code ((S (θ q)).A' (k q) (t q)).zone)) :
    ∀ (Q : Probe) (θ : Q → Θ) (r : Q → HFin (N + 1)),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) r →
      Plot (I := Q) (fun q => fun t : fixed ℝ => (dpFlag (S (θ q)) (r q)).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (dpFlag (S (θ q)) (r q)).cut (s q) := by
  let S0 := S θ0
  have hdp := legal_dpCut_family S θ0 hA_leg hA'_leg
  obtain ⟨sg, htop, hbot, hins⟩ := integer_grain S0.nnM S0.modM
  intro Q θ r hθ hr
  refine ⟨fun P w t ht => ?_, fun _ => sg, internalConst Q.obj sg.points, fun q => ?_⟩
  · have hceil : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => hyMap (fun x : ℝ => ⌈x⌉) (t p)) :=
      unaryInternalP (fun x : ℝ => ⌈x⌉) ht
    have h1 := hdp P (fun p => θ (ieval w p)) (fun p => r (ieval w p)) (fun p => hyMap (fun x : ℝ => ⌈x⌉) (t p))
      (internalComp hθ ⟨w, rfl⟩) (internalComp hr ⟨w, rfl⟩) hceil
    have heq : (fun p => Law.code ((dpFlag (S (θ (ieval w p))) (r (ieval w p))).cut (t p)).zone) =
        fun p => Law.code (dpCut (S (θ (ieval w p))) (r (ieval w p)) (hyMap (fun x : ℝ => ⌈x⌉) (t p))).zone :=
      funext fun p => congrArg Law.code (congrArg Sub.zone (by
        rw [← (dpFlag_zOn (S (θ (ieval w p))) (r (ieval w p))).integral (t p), dpFlag_cut_int]))
    change C.zoneSpace.plot (I := P) (fun p => Law.code ((dpFlag (S (θ (ieval w p))) (r (ieval w p))).cut (t p)).zone)
    rw [heq]; exact h1
  · have hz := dpFlag_zOn (S (θ q)) (r q)
    constructor
    · intro t u h
      by_cases a : hintToReal S0.M < t
      · rw [hz.within.high a]; exact bot_le
      by_cases b : t ≤ -hintToReal S0.M
      · have hlo : u ≤ hintToReal (-(S (θ q)).M) := by
          rw [hintToReal_neg]; exact h _ hbot b
        rw [hz.within.low hlo]; exact le_top
      rw [← hz.integral t]
      exact (dpFlag (S (θ q)) (r q)).antitone (h _ (hins t (le_of_not_ge b) (le_of_not_gt a)) (le_ceilR t))
    · intro t h; exact hz.within.low (by rw [hintToReal_neg]; exact h _ hbot)
    · intro t h; exact hz.within.high (h _ htop)

end ParametricDp
end PlayBuild

/-! ## 2. `Play/Build`: `seed`, `ready`, and `write` (ZERO `Writes O`!) -/

namespace PlayDeck.Deck
open PlayBuild

section PlayBuildSec
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

private theorem hintToReal_mul_B (a b : Hy ℤ) :
    hintToReal (a * b) = hintToReal a * hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· * ·) _ _) =
    hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_mul _ _)

/-- Initializing just the base. -/
theorem seed (F : Bay E (peak G))
    (b : Reads → Bit → E.Ray)
    (l : LegalRayFam (I := ProdObj Reads Bit) (fun p => b (ifst p) (isnd p)))
    (box : ∀ r s, (b r s).ZBox rawRad)
    (wave : ∀ r s, F.Wave (b r s) (b r (rev s))) :
    ∃ d : Deck E, d.base = b ∧ d.Box rawRad := by
  let tok : Tok → E.Ray := fun t => b (ifst (isnd (ifst t))) (isnd t)
  have hleg : LegalRayFam tok := by
    have htok : tok = fun t => b (ifst (ipair (ifst (isnd (ifst t))) (isnd t))) (isnd (ipair (ifst (isnd (ifst t))) (isnd t))) :=
      funext fun t => by rw [ifst_ipair, isnd_ipair]
    rw [htok]
    exact l.comp (StackOps.internal_ipair
      (internalComp (StackOps.internal_ifst Reads Row)
        (internalComp (StackOps.internal_isnd Bit (ProdObj Reads Row)) (StackOps.internal_ifst Name Bit)))
      (StackOps.internal_isnd Name Bit))
  refine ⟨⟨F, tok, hleg, fun t s => ?_⟩, ?_, fun _ => box _ _⟩
  · dsimp only [tok]; rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair]; exact wave _ _
  · funext r s; unfold Deck.base readName; dsimp only [tok]
    rw [ifst_ipair, isnd_ipair, isnd_ipair, ifst_ipair]

theorem Box.atom {d : Deck E} (x : d.Box rawRad) (b : Bit) (q : Page) (s : Bit) (i : Bank) :
    (d.atom b q s i).ZBox atomRad := by
  unfold Deck.atom Deck.a
  have xb : (d.x (ipair b i) (side (ieval q i) s)).ZBox rawRad := x _
  intro w
  refine ⟨fun t => ?_, ?_, ?_⟩
  · change (flagRescore (d.x (ipair b i) (side (ieval q i) s) w) (dial G (ieval q i) s).run
        (dial G (ieval q i) s).mono (fun hm => (dial G (ieval q i) s).mod hm) (dial G (ieval q i) s).internal).cut
        (hintToReal (hyMap (fun y : ℝ => ⌈y⌉) t)) =
      (flagRescore (d.x (ipair b i) (side (ieval q i) s) w) (dial G (ieval q i) s).run
        (dial G (ieval q i) s).mono (fun hm => (dial G (ieval q i) s).mod hm) (dial G (ieval q i) s).internal).cut t
    apply le_antisymm
    · exact Flag.antitone _ (le_ceilR t)
    · rw [cut_flagRescore_le (X := d.x (ipair b i) (side (ieval q i) s) w) (f := (dial G (ieval q i) s).run)
        (hf_mono := (dial G (ieval q i) s).mono) (hf_mod := fun hm => (dial G (ieval q i) s).mod hm)
        (hf_int := (dial G (ieval q i) s).internal)]
      intro y hy
      let z : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) y
      have hyz : y ≤ hintToReal z := le_ceilR y
      have hf_le : t ≤ (dial G (ieval q i) s).run (hintToReal z) :=
        hy.trans ((dial G (ieval q i) s).mono hyz)
      have hwh := dial_whole (G := G) (ieval q i) s z
      have hcz : hintToReal (hyMap (fun r : ℝ => ⌈r⌉) t) ≤ (dial G (ieval q i) s).run (hintToReal z) := by
        rw [← hwh] at hf_le ⊢
        exact hintToReal_mono (ceilR_le_int hf_le)
      rw [← (xb w).integral y]
      exact le_cut_flagRescore (X := d.x (ipair b i) (side (ieval q i) s) w) (f := (dial G (ieval q i) s).run)
        (hf_mono := (dial G (ieval q i) s).mono) (hf_mod := fun hm => (dial G (ieval q i) s).mod hm)
        (hf_int := (dial G (ieval q i) s).internal) hcz
  · intro t ht
    rw [hintToReal_neg] at ht
    apply top_unique
    have hlo : (d.x (ipair b i) (side (ieval q i) s) w).cut (-hintToReal rawRad) = ⊤ :=
      (xb w).within.low (by rw [hintToReal_neg])
    rw [← hlo]
    have hr_nn : (0 : Hy ℝ) ≤ hintToReal rawRad := by rw [rawRad, nat_z_real]; exact hnatToReal_nonneg _
    exact le_cut_flagRescore (a := -hintToReal rawRad)
      (hf_mono := (dial G (ieval q i) s).mono)
      (hf_mod := fun hm => (dial G (ieval q i) s).mod hm)
      (hf_int := (dial G (ieval q i) s).internal)
      (ht.trans (abs_le.mp (effect_raw (ieval q i) s (by rw [abs_neg, abs_of_nonneg hr_nn]))).1)
  · intro t ht
    apply bot_unique
    change (flagRescore (d.x (ipair b i) (side (ieval q i) s) w) (dial G (ieval q i) s).run
      (dial G (ieval q i) s).mono (fun hm => (dial G (ieval q i) s).mod hm) (dial G (ieval q i) s).internal).cut t ≤ ⊥
    rw [cut_flagRescore_le (X := d.x (ipair b i) (side (ieval q i) s) w) (f := (dial G (ieval q i) s).run)
      (hf_mono := (dial G (ieval q i) s).mono) (hf_mod := fun hm => (dial G (ieval q i) s).mod hm)
      (hf_int := (dial G (ieval q i) s).internal)]
    intro y hy
    by_cases hle : y ≤ hintToReal rawRad
    · have habs : |y| ≤ hintToReal rawRad := by
        rcases le_total y (-hintToReal rawRad) with h1 | h1
        · have heff : (dial G (ieval q i) s).run y ≤ (dial G (ieval q i) s).run (-hintToReal rawRad) :=
            (dial G (ieval q i) s).mono h1
          have hr_nn : (0 : Hy ℝ) ≤ hintToReal rawRad := by rw [rawRad, nat_z_real]; exact hnatToReal_nonneg _
          have hbd := (abs_le.mp (effect_raw (ieval q i) s (by rw [abs_neg, abs_of_nonneg hr_nn]))).2
          exact (not_lt_of_ge (hy.trans (heff.trans hbd)) ht).elim
        · exact abs_le.mpr ⟨h1, hle⟩
      have hbd := (abs_le.mp (effect_raw (ieval q i) s habs)).2
      exact (not_lt_of_ge (hy.trans hbd) ht).elim
    · exact ((xb w).within.high (lt_of_not_ge hle)).le

def Ready (d : Deck E) : Prop :=
  ∃ d' : Deck E, d'.base = d.base ∧ d'.Box pathRad ∧ d'.Plays

/-- Complete deck from running sums satisfying `≈ᵣ[peak G]` (they form waves via `Fold`)! -/
theorem ready {d : Deck E} (x : d.Box rawRad)
    (P : Bit → Page → Bit → Hy ℕ → E.Ray)
    (l : LegalRayFam (I := ProdObj Row Bit) (fun p => P (ifst (ifst p)) (ifst (isnd (ifst p))) (isnd p) (hval (isnd (isnd (ifst p))))))
    (box : ∀ b q s i, (P b q s i).ZBox pathRad)
    (zero : ∀ b q s, Ray.Near (peak G) (P b q s 0) 0)
    (step : ∀ b q s i, Ray.Near (peak G) (P b q s (hval i + 1)) (P b q s (hval i) + d.atom b q s i)) :
    Ready d := by
  have hpr_nn : 0 ≤ pathRad := nat_z_nn _
  have hpr_gr : W1.Grow (peak G).val (hintToReal pathRad) 1 := by
    rw [pathRad, nat_z_real]; exact q_grow_peak (by omega)
  have whole (b q s i) : (P b q s i).Whole (peak G) := ⟨pathRad, hpr_nn, hpr_gr, box b q s i⟩
  have lP_end (b q s) : LegalRayFam (I := EndPos) (fun e => P b q s (hval e)) := by
    have heq : (fun e : EndPos => P b q s (hval e)) =
        fun e => P (ifst (ifst (ipair (ipair b (ipair q e)) s)))
          (ifst (isnd (ifst (ipair (ipair b (ipair q e)) s))))
          (isnd (ipair (ipair b (ipair q e)) s))
          (hval (isnd (isnd (ifst (ipair (ipair b (ipair q e)) s))))) :=
      funext fun e => by simp only [ifst_ipair, isnd_ipair]
    rw [heq]
    exact l.comp (StackOps.internal_ipair
      (StackOps.internal_ipair (internalConst EndPos b)
        (StackOps.internal_ipair (internalConst EndPos q) (internalId EndPos)))
      (internalConst EndPos s))
  have f (b q s) : Fold (peak G) (d.atom b q s) (P b q s) :=
    ⟨zero b q s, fun i _ => ray_whole_mild (whole b q s i), step b q s, fun Z => by
      let _ : HFinite Bank := finite_fin bankSize
      let _ : Testable Bank := small_testable (small_bank G)
      let _ : Nonempty Bank := nonempty_bank
      exact ⟨(d.legal_atom_bank b q s).pair_approx Z,
        (lP_end b q s).pair_approx_nat (Deck.bank_mod_deep G) Z⟩⟩
  let tok : Tok → E.Ray := fun t =>
    route E.Ray
      (fun r => d.base r (isnd t))
      (fun r => P (ifst r) (ifst (isnd r)) (isnd t) (hval (isnd (isnd r))))
      (ifst t)
  have hleg_tok : LegalRayFam tok := by
    have hc := internal_pred_eq (internalComp (StackOps.internal_ifst Bit (ProdObj Reads Row)) (StackOps.internal_ifst Name Bit))
      (internalConst Tok plus)
    have hbase : LegalRayFam (I := Tok) (fun t => d.base (ifst (isnd (ifst t))) (isnd t)) :=
      d.legal.comp (StackOps.internal_ipair
        (internalComp internal_readName (internalComp (StackOps.internal_ifst Reads Row)
          (internalComp (StackOps.internal_isnd Bit (ProdObj Reads Row)) (StackOps.internal_ifst Name Bit))))
        (StackOps.internal_isnd Name Bit))
    have hpath : LegalRayFam (I := Tok) (fun t => P (ifst (isnd (isnd (ifst t)))) (ifst (isnd (isnd (isnd (ifst t))))) (isnd t) (hval (isnd (isnd (isnd (isnd (ifst t))))))) := by
      have heq : (fun t : Tok => P (ifst (isnd (isnd (ifst t)))) (ifst (isnd (isnd (isnd (ifst t))))) (isnd t) (hval (isnd (isnd (isnd (isnd (ifst t))))))) =
          fun t => P (ifst (ifst (ipair (isnd (isnd (ifst t))) (isnd t))))
            (ifst (isnd (ifst (ipair (isnd (isnd (ifst t))) (isnd t)))))
            (isnd (ipair (isnd (isnd (ifst t))) (isnd t)))
            (hval (isnd (isnd (ifst (ipair (isnd (isnd (ifst t))) (isnd t)))))) :=
        funext fun t => by simp only [ifst_ipair, isnd_ipair]
      rw [heq]
      exact l.comp (StackOps.internal_ipair
        (internalComp (StackOps.internal_isnd Reads Row)
          (internalComp (StackOps.internal_isnd Bit (ProdObj Reads Row)) (StackOps.internal_ifst Name Bit)))
        (StackOps.internal_isnd Name Bit))
    have htok_eq : tok = fun t => @ite E.Ray (ifst (ifst t) = plus) (Classical.propDecidable _)
        (d.base (ifst (isnd (ifst t))) (isnd t))
        (P (ifst (isnd (isnd (ifst t)))) (ifst (isnd (isnd (isnd (ifst t))))) (isnd t) (hval (isnd (isnd (isnd (isnd (ifst t))))))) :=
      funext fun t => by dsimp only [tok, route]; split_ifs <;> rfl
    rw [htok_eq]
    exact LegalRayFam.ite_pred hc hbase hpath
  let e : Deck E := {
    bay := d.bay
    tok := tok
    legal := hleg_tok
    wave := fun t s => by
      dsimp only [tok, route]; rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair]
      split_ifs
      · exact d.base_wave _ _
      · exact ⟨(f _ _ _).beam (Deck.bank_mod_deep G) (Deck.smallCard G) (f _ _ _)
          (fun _ => (d.atom_wave _ _ _ _).beam) _ (by
            have hlt := hFin_val_lt (isnd (isnd (isnd (isnd t))))
            exact nat_le_of_lt_succ hlt), whole _ _ _ _, whole _ _ _ _⟩ }
  have eq : e.base = d.base := by
    funext r s
    change e.tok (ipair (readName r) s) = d.base r s
    dsimp only [e, tok, route, readName]
    rw [ifst_ipair, isnd_ipair, ifst_ipair, ite_eq_left rfl, isnd_ipair, ifst_ipair]
  have path_eq (b q s i) (hi : i ≤ N) : e.path b q s i = P b q s i := by
    have hval_e : hval (endPos i) = i := by rw [endPos_val, min_eq_left hi]
    unfold Deck.path pathName; dsimp only [e, tok, route]
    rw [ifst_ipair, isnd_ipair, ifst_ipair, ite_eq_right signs_ne, isnd_ipair, isnd_ipair,
      ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, hval_e]
  have hraw_le_path : rawRad ≤ pathRad := by
    rw [← hintToReal_le_iff, rawRad, pathRad, nat_z_real, nat_z_real]
    exact (le_abs_self _).trans (q_bound (i := 507100001) (j := 507300000) (hi := by omega) (by omega)
      (q_mod (i := 507100000) (by omega)))
  refine ⟨e, eq, fun t => ?_, ⟨fun b q s => ?_, fun b q s i => ?_⟩⟩
  · dsimp only [e, tok, route]; split_ifs
    · exact (x _).mono hraw_le_path
    · exact box _ _ _ _
  · rw [path_eq _ _ _ 0 (nat_zero_le N)]; exact zero b q s
  · have ea : e.atom = d.atom := by funext b' q' s' i'; unfold Deck.atom Deck.a Deck.x; rw [eq]
    rw [path_eq _ _ _ (hval i + 1) (nat_succ_le_of_lt (hFin_val_lt i)),
      path_eq _ _ _ (hval i) (hFin_val_lt i).le, ea]
    exact step b q s i

private theorem hint_mul_nonneg_B {a b : Hy ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at ha hb ⊢
  change hyPred₂ (· ≤ ·) _ (hyMap₂ (· * ·) _ _)
  rw [hyMap₂_germ, hyPred₂_iff]
  exact (((hyPred₂_iff (· ≤ ·)).mp ha).and ((hyPred₂_iff (· ≤ ·)).mp hb)).mono fun _ ⟨h1, h2⟩ => Int.mul_nonneg h1 h2

private theorem small_prod_B {G : Scale} {A B : Obj.{0}} (sa : G.Small A) (sb : G.Small B) :
    G.Small (ProdObj A B) := by
  have : HFinite A := ⟨sa.1⟩; have : HFinite B := ⟨sb.1⟩
  refine ⟨(finite_prod (I := A) (J := B)).out, ?_⟩
  change G.Mod (hnatToReal (hcard (ProdObj A B)))
  rw [card_prod, real_mul_nat]; exact mod_mul sa.2 sb.2

private theorem mean_hsum_eq_B {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {E : Lab C} {I : Obj.{0}} (smI : G.Small I) {f : I → E.Ω → G.R}
    (hf : ∃ u, Approx (I := ProdObj I E.Ω) (fun p => f (left p) (right p)) u) :
    hsum (I := I) (fun i => E.mean (fun w => f i w)) = E.mean (fun w => hsum (I := I) (fun i => f i w)) := by
  unfold Lab.mean
  rw [hsum_div smI E.mass (approx_ravg_of_pair (f := f) hf), ravg_hsum_comm (f := f) smI hf]

set_option maxHeartbeats 800000 in
/-- Exact-witness version of `dpRayPath_fold` for `P j := ⟨fun w => dpFlag (hlegA w) (hFinOfClamp N j), hdp_legal j⟩`. -/
private theorem dpRayPath_fold_exact {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {V : C.Obj} {pos : 0 < V.dim} {p : G.R} {N : Hy ℕ} {R : Hy ℤ}
    (hN_le : W1.Grow p.val (hnatToReal N) 1)
    (hR_le : W1.Grow p.val (hintToReal R) 1)
    (nnR : 0 ≤ R)
    (F : Bay (room Ω pos) p)
    (a a' : HFin N → (room Ω pos).Ray)
    (hwave : ∀ k : HFin N, F.Wave (a k) (a' k))
    (hbox : ∀ k : HFin N, (a k).ZBox R ∧ (a' k).ZBox R)
    (hlegA : ∀ w : Ω, CutSeq V N R)
    (hA_eq : ∀ w k t, (hlegA w).A k t = (a k w).cut (hintToReal t))
    (hA'_eq : ∀ w k t, (hlegA w).A' k t = (a' k w).cut (hintToReal t))
    (hdp_legal : ∀ j : Hy ℕ,
      ∀ (Q : Probe) (u : Arr Q.obj Ω),
        Plot (I := Q) (fun q => fun t : fixed ℝ => (dpFlag (hlegA (ieval u q)) (hFinOfClamp N j)).cut t) ∧
        ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
          (fun q => (s q).points) ∧ ∀ q, Grained (dpFlag (hlegA (ieval u q)) (hFinOfClamp N j)).cut (s q))
    (hpair_app : ∀ Z : (room Ω pos).Ray,
      (∃ u, Approx (fun k : HFin N => (a k).pair Z) u) ∧
      (∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ j : Hy ℕ, j ≤ N →
        G.EqMod (ieval u j) ((⟨fun w => dpFlag (hlegA w) (hFinOfClamp N j), hdp_legal j⟩ : (room Ω pos).Ray).pair Z).val))
    (hcomp_pair_app : ∀ (k : HFin N), ∃ u, Approx (I := ProdObj (ZSeg (-R) R) Ω)
      (fun q => compErr ((hlegA (right q)).A k (ZSeg.val (left q) + 1)) ((hlegA (right q)).A' k (-ZSeg.val (left q)))) u)
    (hstep_comp_pair_app : ∃ u, Approx (I := ProdObj (HFin N) Ω)
      (fun q => (hlegA (right q)).stepCompErr (left q)) u)
    (hports_E_pair_app : ∀ (r : HFin N), ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-R) R) (ProdObj (HFin N) (ZSeg (-R) R))) Ω)
      (fun q => portsLeak ((hlegA (right q)).E r (left (left q)))
        ((hlegA (right q)).A (left (right (left q))) (ZSeg.val (right (right (left q))) + 1))
        ((hlegA (right q)).A' (left (right (left q))) (-ZSeg.val (right (right (left q)))))) u)
    (hports_A'_pair_app : ∀ (r : HFin N), ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-R) R) (ProdObj (HFin N) (ZSeg (-R) R))) Ω)
      (fun q => portsLeak ((hlegA (right q)).A' r (1 - ZSeg.val (left (left q))))
        ((hlegA (right q)).A (left (right (left q))) (ZSeg.val (right (right (left q))) + 1))
        ((hlegA (right q)).A' (left (right (left q))) (-ZSeg.val (right (right (left q)))))) u)
    (herr_app : ∀ (r : HFin N),
      (∃ u, Approx (I := Ω) (fun w => cardM (hlegA w) * stepLiftErr (hlegA w) r) u) ∧
      (∃ u, Approx (I := Ω) (fun w => stepFwdErr (hlegA w) r) u)) :
    let path : Hy ℕ → (room Ω pos).Ray := fun j => ⟨fun w => dpFlag (hlegA w) (hFinOfClamp N j), hdp_legal j⟩
    (path 0 = 0) ∧
    (∀ j, (path j).ZBox (hnatToInt N * R)) ∧
    Fold p a path := by
  intro path
  let E := room Ω pos
  have hzero_eq : path 0 = 0 := by
    apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
    have h0 : hFinOfClamp N 0 = hFinZero N := hFin_val_inj (by rw [hFinOfClamp_val, hFinZero_val, min_eq_left (nat_zero_le N)])
    change (dpFlag (hlegA w) (hFinOfClamp N 0)).cut t = (flagZero V).cut t
    rw [h0]; exact dpFlag_zero_cut_eq (hlegA w) t
  have hzbox : ∀ j, (path j).ZBox (hnatToInt N * R) := fun j w =>
    dpFlag_zOn (hlegA w) (hFinOfClamp N j)
  have hNR_nn : 0 ≤ hnatToInt N * R := hint_mul_nonneg_B (nat_z_nn N) nnR
  have hNR_gr : W1.Grow p.val (hintToReal (hnatToInt N * R)) 1 := by
    rw [hintToReal_mul_B, nat_z_real]; simpa only [mul_one] using grow_mul hN_le hR_le
  have hwhole : ∀ j, (path j).Whole p := fun j => ⟨hnatToInt N * R, hNR_nn, hNR_gr, hzbox j⟩
  have mN : G.Mod (hnatToReal N) := mod_of_grow hN_le (mod_mem p.property)
  have mR : G.Mod (hintToReal R) := mod_of_grow hR_le (mod_mem p.property)
  have smN : G.Small (HFin N) := ⟨(finite_fin N).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mN⟩
  have smV : G.Small (ZSeg (-R) R) := zseg_small (by rw [hintToReal_neg]; exact mod_neg mR) mR
  have hcN : W1.Grow p.val (res G (hnatToReal (hcard (HFin N)))).val 1 := by
    rw [card_fin]; exact grow_of_mod_grow mN hN_le
  have hcV : W1.Grow p.val (res G (hnatToReal (hcard (ZSeg (-R) R)))).val 1 := by
    rw [zseg_card_eq (hint_neg_le_self nnR), hintToReal_neg,
      show hintToReal R - -hintToReal R + 1 = 2 * hintToReal R + 1 by ring]
    exact grow_of_mod_grow (mod_add (mod_mul (mod_two G) mR) (mod_one G)) (grow_add (grow_mul_nat 2 hR_le) (grow_one p.val))
  have hcM : ∀ w : Ω, W1.Grow p.val (cardM (hlegA w)).val 1 := fun w => by
    unfold cardM; rw [zseg_card_eq (hint_neg_le_self (hlegA w).nnM), hintToReal_neg]
    have hM_eq : hintToReal (hlegA w).M = hnatToReal N * hintToReal R := by
      change hintToReal (hnatToInt N * R) = _; rw [hintToReal_mul_B, nat_z_real]
    rw [hM_eq, show hnatToReal N * hintToReal R - -(hnatToReal N * hintToReal R) + 1 =
      2 * (hnatToReal N * hintToReal R) + 1 by ring]
    exact grow_of_mod_grow (mod_add (mod_mul (mod_two G) (mod_mul mN mR)) (mod_one G))
      (grow_add (grow_mul_nat 2 (by simpa only [mul_one] using grow_mul hN_le hR_le)) (grow_one p.val))
  have hcardM_eq (w1 w2 : Ω) : cardM (hlegA w1) = cardM (hlegA w2) := rfl
  have approx_cumCompErr_w (j : HFin (N + 1)) :
      ∃ u, Approx (I := Ω) (fun w => cumCompErr (hlegA w) j) u := by
    unfold cumCompErr
    have hp := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (in_left (I := HFin N) (J := Ω)))
      (internalConst (ProdObj (HFin N) Ω) (B := fixed ℕ) (hval j))
    obtain ⟨u0, hu0⟩ := approx_ite hp hstep_comp_pair_app (approx_const (ProdObj (HFin N) Ω) 0)
    have hite : ∃ u, Approx (I := ProdObj (HFin N) Ω)
        (fun p => if hval (left p) < hval j then (hlegA (right p)).stepCompErr (left p) else 0) u :=
      ⟨u0, fun p => by have h := hu0 p; dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩
    exact approx_hsum_right (f := fun k w => if hval k < hval j then (hlegA w).stepCompErr k else 0) smN hite
  let I3 : Obj.{0} := ProdObj (ZSeg (-R) R) (ProdObj (HFin N) (ZSeg (-R) R))
  have smI3 : G.Small I3 := small_prod_B smV (small_prod_B smN smV)
  have hcI3 : W1.Grow p.val (res G (hnatToReal (hcard I3))).val 1 := by
    rw [card_prod, card_prod, real_mul_nat, real_mul_nat,
      res_mul_of_mod smV.2 (mod_mul smN.2 smV.2),
      res_mul_of_mod smN.2 smV.2]
    exact grow_mul hcV (grow_mul hcN hcV)
  have triple_sum_eq {Zfam : Ω → ZSeg (-R) R → V.Sub}
      (hpair3 : ∃ u, Approx (I := ProdObj I3 Ω) (fun q => portsLeak (Zfam (right q) (left (left q)))
        ((hlegA (right q)).A (left (right (left q))) (ZSeg.val (right (right (left q))) + 1))
        ((hlegA (right q)).A' (left (right (left q))) (-ZSeg.val (right (right (left q)))))) u)
      (r : HFin N) :
      (∀ w : Ω, hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) =
        hsum (I := I3) (fun q => if hval (left (right q)) < hval (hFinCast r) then
          portsLeak (Zfam w (left q)) ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
            ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q)))) else 0)) ∧
      (∀ w : Ω, hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) ≤
        hsum (I := I3) (fun q => portsLeak (Zfam w (left q))
          ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
          ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q)))))) ∧
      (∃ u, Approx (I := Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r))) u) ∧
      (∀ w : Ω, ∃ u, Approx (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) u) := by
    have hp_kw : ∃ u : IPred (ProdObj I3 Ω), ∀ q : ProdObj I3 Ω,
        Truth (ieval u q) ↔ hval (left (right (left q))) < hval (hFinCast r) :=
      LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (internalComp in_left (internalComp in_right in_left)))
        (internalConst (ProdObj I3 Ω) (B := fixed ℕ) (hval (hFinCast r)))
    obtain ⟨um, hum⟩ := approx_ite hp_kw hpair3 (approx_const (ProdObj I3 Ω) 0)
    let fMasked : I3 → Ω → G.R := fun q w =>
      if hval (left (right q)) < hval (hFinCast r) then
        portsLeak (Zfam w (left q)) ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
          ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q)))) else 0
    let fRaw : I3 → Ω → G.R := fun q w =>
      portsLeak (Zfam w (left q)) ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
        ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q))))
    have hmasked_pair : ∃ u, Approx (I := ProdObj I3 Ω) (fun q => fMasked (left q) (right q)) u :=
      ⟨um, fun q => by have h := hum q; dsimp only [fMasked] at h ⊢; split_ifs at h ⊢ <;> exact h⟩
    have heq_w (w : Ω) :
        hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) =
        hsum (I := I3) (fun q => fMasked q w) := by
      let fm1 : ZSeg (-R) R → ProdObj (HFin N) (ZSeg (-R) R) → G.R := fun v ku =>
        if hval (left ku) < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A (left ku) (ZSeg.val (right ku) + 1))
            ((hlegA w).A' (left ku) (-ZSeg.val (right ku))) else 0
      have hslice_m : ∃ u, Approx (I := I3) (fun q => fm1 (left q) (right q)) u :=
        approx_slice_right (f := fMasked) hmasked_pair w
      have h1 := hsum_prod smV (small_prod_B smN smV) hslice_m
      rw [← h1]
      congr 1; funext v
      let fm2 : HFin N → ZSeg (-R) R → G.R := fun k u =>
        if hval k < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A k (ZSeg.val u + 1))
            ((hlegA w).A' k (-ZSeg.val u)) else 0
      have hslice_v : ∃ u, Approx (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm2 (left ku) (right ku)) u :=
        approx_slice_left (f := fm1) hslice_m v
      have h2 := hsum_prod smN smV hslice_v
      simp only [left_zip, right_zip] at h2 ⊢
      rw [← h2]; unfold cumPortsErr; congr 1; funext k; dsimp only [fm1, fm2]
      split_ifs
      · rfl
      · exact (hsum_zero smV).symm
    have hle_w (w : Ω) :
        hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) ≤
        hsum (I := I3) (fun q => fRaw q w) := by
      rw [heq_w w]
      exact hsum_le smI3 (approx_slice_right (f := fMasked) hmasked_pair w)
        (approx_slice_right (f := fRaw) hpair3 w) fun q => by
          dsimp only [fMasked, fRaw]; split_ifs
          · exact le_rfl
          · unfold portsLeak; exact subLeak_nonneg _ _
    have happ_w : ∃ u, Approx (I := Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r))) u := by
      obtain ⟨u, hu⟩ := approx_hsum_right (f := fMasked) smI3 hmasked_pair
      exact ⟨u, fun w => by dsimp only; rw [heq_w w]; exact hu w⟩
    have happ_v (w : Ω) : ∃ u, Approx (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) u := by
      let fm1 : ZSeg (-R) R → ProdObj (HFin N) (ZSeg (-R) R) → G.R := fun v ku =>
        if hval (left ku) < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A (left ku) (ZSeg.val (right ku) + 1))
            ((hlegA w).A' (left ku) (-ZSeg.val (right ku))) else 0
      have hslice_m : ∃ u, Approx (I := I3) (fun q => fm1 (left q) (right q)) u :=
        approx_slice_right (f := fMasked) hmasked_pair w
      obtain ⟨u, hu⟩ := approx_hsum (small_prod_B smN smV) hslice_m
      refine ⟨u, fun v => ?_⟩
      let fm2 : HFin N → ZSeg (-R) R → G.R := fun k u =>
        if hval k < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A k (ZSeg.val u + 1))
            ((hlegA w).A' k (-ZSeg.val u)) else 0
      have hslice_v : ∃ u, Approx (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm2 (left ku) (right ku)) u :=
        approx_slice_left (f := fm1) hslice_m v
      have h2 := hsum_prod smN smV hslice_v
      simp only [left_zip, right_zip] at h2
      have hveq : cumPortsErr (hlegA w) (Zfam w v) (hFinCast r) =
          hsum (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm1 (left (zip v ku)) (right (zip v ku))) := by
        simp only [left_zip, right_zip]
        change cumPortsErr (hlegA w) (Zfam w v) (hFinCast r) =
          hsum (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm2 (left ku) (right ku))
        rw [← h2]; unfold cumPortsErr; congr 1; funext k; dsimp only [fm2]
        split_ifs
        · rfl
        · exact (hsum_zero smV).symm
      dsimp only; rw [hveq]; exact hu v
    exact ⟨heq_w, hle_w, happ_w, happ_v⟩
  have hcomp_pt (k : HFin N) (v : ZSeg (-R) R) :
      W1.Much p.val (E.mean (fun w => compErr ((hlegA w).A k (ZSeg.val v + 1)) ((hlegA w).A' k (-ZSeg.val v)))).val 1 := by
    have hc := (hwave k).compl (ZSeg.val v + 1)
    have h1 : 1 - (ZSeg.val v + 1) = -ZSeg.val v := by ring
    rw [h1] at hc
    have hbot := (wall_eq_bot (E := E)).mp (by rw [wall_inf]; exact hc.inf_eq_bot)
    have htop := (wall_eq_top (E := E)).mp (by rw [wall_sup]; exact hc.sup_eq_top)
    have heq : E.mean (fun w => compErr ((hlegA w).A k (ZSeg.val v + 1)) ((hlegA w).A' k (-ZSeg.val v))) =
        ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v))).dim +
        (1 - ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v))).dim) := by
      unfold compErr Cut.dim
      have h1a := E.cut_dim_approx ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v)))
      have h2a := E.cut_dim_approx ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v)))
      rw [← E.mean_dim, ← E.mean_sub E.dim_approx h2a, ← E.mean_add h1a (approx_sub E.dim_approx h2a)]
      exact congrArg E.mean (funext fun (w : Ω) => by
        change ((hlegA w).A k (ZSeg.val v + 1) ⊓ (hlegA w).A' k (-ZSeg.val v)).dim +
          (V.dim - ((hlegA w).A k (ZSeg.val v + 1) ⊔ (hlegA w).A' k (-ZSeg.val v)).dim) =
          (((a k w).cut (hintToReal (ZSeg.val v + 1))) ⊓ ((a' k w).cut (hintToReal (-ZSeg.val v)))).dim +
          (V.dim - (((a k w).cut (hintToReal (ZSeg.val v + 1))) ⊔ ((a' k w).cut (hintToReal (-ZSeg.val v)))).dim)
        rw [hA_eq w, hA'_eq w]; rfl)
    rw [heq]
    change W1.Much p.val (((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val - 0) 1 at hbot
    change W1.Much p.val (((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val - 1) 1 at htop
    rw [sub_zero] at hbot
    change W1.Much p.val (((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val +
      (1 - ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val)) 1
    exact much_add hbot (much_of_abs_le htop (by rw [abs_sub_comm]))
  have hstepComp_much (k : HFin N) :
      W1.Much p.val (E.mean (fun w => (hlegA w).stepCompErr k)).val 1 := by
    let fComp : ZSeg (-R) R → E.Ω → G.R := fun v w =>
      compErr ((hlegA w).A k (ZSeg.val v + 1)) ((hlegA w).A' k (-ZSeg.val v))
    have hswap : E.mean (fun w : E.Ω => (hlegA w).stepCompErr k) =
        hsum (I := ZSeg (-R) R) (fun v => E.mean (fun w => fComp v w)) := by
      unfold CutSeq.stepCompErr
      exact (mean_hsum_eq_B (f := fComp) smV (hcomp_pair_app k)).symm
    rw [hswap]
    exact hsum_much_of_pointwise smV hcV (approx_div E.mass (approx_ravg_of_pair (f := fComp) (hcomp_pair_app k))) (hcomp_pt k)
  have hcumComp_much (j : HFin (N + 1)) :
      W1.Much p.val (E.mean (fun w => cumCompErr (hlegA w) j)).val 1 := by
    let fSC : HFin N → E.Ω → G.R := fun k w => (hlegA w).stepCompErr k
    have hle : E.mean (fun w : E.Ω => cumCompErr (hlegA w) j) ≤
        hsum (I := HFin N) (fun k => E.mean (fun w => fSC k w)) := by
      rw [mean_hsum_eq_B (f := fSC) smN hstep_comp_pair_app]
      refine E.mean_mono (approx_cumCompErr_w j)
        (approx_hsum_right (f := fSC) smN hstep_comp_pair_app) fun w => ?_
      unfold cumCompErr
      obtain ⟨uw, huw⟩ := approx_ite (LabCore.Lab.internal_nat_lt (hval_internal N) (internalConst (HFin N) (B := fixed ℕ) (hval j)))
          (hlegA w).stepCompErr_approx (approx_const (HFin N) 0)
      have hite_w : ∃ u, Approx (I := HFin N) (fun k => if hval k < hval j then (hlegA w).stepCompErr k else 0) u :=
        ⟨uw, fun k => by have h := huw k; dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩
      exact hsum_le smN hite_w (hlegA w).stepCompErr_approx fun k => by
        split_ifs
        · exact le_rfl
        · exact (hlegA w).stepCompErr_nonneg k
    have hnn : 0 ≤ E.mean (fun w : E.Ω => cumCompErr (hlegA w) j) := by
      rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) (approx_cumCompErr_w j) fun w => (hlegA w).cumCompErr_nonneg j
    exact much_of_le hnn hle (hsum_much_of_pointwise smN hcN (approx_div E.mass (approx_ravg_of_pair (f := fSC) hstep_comp_pair_app)) hstepComp_much)
  have hports_E_pt (r k : HFin N) (v u : ZSeg (-R) R) :
      W1.Much p.val (E.mean (fun w => portsLeak ((hlegA w).E r v)
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u)))).val 1 := by
    have hc := (hwave k).compl (ZSeg.val u + 1)
    have h1 : 1 - (ZSeg.val u + 1) = -ZSeg.val u := by ring
    rw [h1] at hc
    have hp1 := (hwave r).split (hwave k) (ZSeg.val v) (ZSeg.val u + 1)
    have hp2 := (hwave r).symm.split (hwave k) (-ZSeg.val v) (ZSeg.val u + 1)
    rw [h1] at hp1 hp2
    have hp_inf : Ports ((a r).high p (ZSeg.val v) ⊓ (a' r).high p (-ZSeg.val v))
        ((a k).high p (ZSeg.val u + 1)) ((a' k).high p (-ZSeg.val u)) :=
      Ports.inf hc hp1 hp2
    rw [Ray.high, Ray.high, Ray.high, Ray.high, ← wall_inf, Ports, ← wall_inf, ← wall_inf, ← wall_sup, wall_le] at hp_inf
    have heq_m : E.mean (fun w => portsLeak ((hlegA w).E r v)
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u))) =
        (((a r).cut (hintToReal (ZSeg.val v)) ⊓ (a' r).cut (hintToReal (-ZSeg.val v))).leak
          ((((a r).cut (hintToReal (ZSeg.val v)) ⊓ (a' r).cut (hintToReal (-ZSeg.val v))) ⊓
              (a k).cut (hintToReal (ZSeg.val u + 1))) ⊔
            (((a r).cut (hintToReal (ZSeg.val v)) ⊓ (a' r).cut (hintToReal (-ZSeg.val v))) ⊓
              (a' k).cut (hintToReal (-ZSeg.val u))))) :=
      congrArg E.mean (funext fun (w : Ω) => by unfold portsLeak CutSeq.E; rw [hA_eq w, hA'_eq w, hA_eq w, hA'_eq w]; rfl)
    rw [heq_m]; exact hp_inf
  have hports_A'_pt (r k : HFin N) (v u : ZSeg (-R) R) :
      W1.Much p.val (E.mean (fun w => portsLeak ((hlegA w).A' r (1 - ZSeg.val v))
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u)))).val 1 := by
    have hp := (hwave r).symm.split (hwave k) (1 - ZSeg.val v) (ZSeg.val u + 1)
    have h1 : 1 - (ZSeg.val u + 1) = -ZSeg.val u := by ring
    rw [h1] at hp
    rw [Ray.high, Ray.high, Ray.high, Ports, ← wall_inf, ← wall_inf, ← wall_sup, wall_le] at hp
    have heq_m : E.mean (fun w => portsLeak ((hlegA w).A' r (1 - ZSeg.val v))
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u))) =
        (((a' r).cut (hintToReal (1 - ZSeg.val v))).leak
          (((a' r).cut (hintToReal (1 - ZSeg.val v)) ⊓ (a k).cut (hintToReal (ZSeg.val u + 1))) ⊔
            ((a' r).cut (hintToReal (1 - ZSeg.val v)) ⊓ (a' k).cut (hintToReal (-ZSeg.val u))))) :=
      congrArg E.mean (funext fun (w : Ω) => by unfold portsLeak; rw [hA'_eq w, hA_eq w, hA'_eq w]; rfl)
    rw [heq_m]; exact hp
  have hsum_ports_E_much (r : HFin N) :
      W1.Much p.val (E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))).val 1 := by
    let fPE : I3 → E.Ω → G.R := fun q w => portsLeak ((hlegA w).E r (left q))
      ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
      ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q))))
    have hT := triple_sum_eq (Zfam := fun w v => (hlegA w).E r v) (hports_E_pair_app r) r
    have hle : E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) ≤
        hsum (I := I3) (fun q => E.mean (fun w => fPE q w)) := by
      rw [mean_hsum_eq_B (f := fPE) smI3 (hports_E_pair_app r)]
      refine E.mean_mono hT.2.2.1 (approx_hsum_right (f := fPE) smI3 (hports_E_pair_app r)) fun w => hT.2.1 w
    have hnn : 0 ≤ E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) := by
      rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) hT.2.2.1 fun w => (hlegA w).cumPortsErr_E_sum_nonneg r
    exact much_of_le hnn hle
      (hsum_much_of_pointwise smI3 hcI3 (approx_div E.mass (approx_ravg_of_pair (f := fPE) (hports_E_pair_app r)))
        fun q => hports_E_pt r (left (right q)) (left q) (right (right q)))
  have hsum_ports_A'_much (r : HFin N) :
      W1.Much p.val (E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r)))).val 1 := by
    let fPA' : I3 → E.Ω → G.R := fun q w => portsLeak ((hlegA w).A' r (1 - ZSeg.val (left q)))
      ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
      ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q))))
    have hT := triple_sum_eq (Zfam := fun w v => (hlegA w).A' r (1 - ZSeg.val v)) (hports_A'_pair_app r) r
    have hle : E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) ≤
        hsum (I := I3) (fun q => E.mean (fun w => fPA' q w)) := by
      rw [mean_hsum_eq_B (f := fPA') smI3 (hports_A'_pair_app r)]
      refine E.mean_mono hT.2.2.1 (approx_hsum_right (f := fPA') smI3 (hports_A'_pair_app r)) fun w => hT.2.1 w
    have hnn : 0 ≤ E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) := by
      rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) hT.2.2.1 fun w => by
        rw [← hsum_zero smV]; exact hsum_le smV (approx_const _ 0) (hT.2.2.2 w) fun v => (hlegA w).cumPortsErr_nonneg _ _
    exact much_of_le hnn hle
      (hsum_much_of_pointwise smI3 hcI3 (approx_div E.mass (approx_ravg_of_pair (f := fPA') (hports_A'_pair_app r)))
        fun q => hports_A'_pt r (left (right q)) (left q) (right (right q)))
  refine ⟨hzero_eq, hzbox, ?_⟩
  refine ⟨by rw [hzero_eq]; exact Ray.Near.refl 0, fun j _ => ray_whole_mild (hwhole j), fun r => ?_, hpair_app⟩
  apply Ray.near_of_high (hwhole (hval r + 1)) ((hwhole (hval r)).add (hwave r).fst)
  intro t
  have hr_cast : hFinOfClamp N (hval r) = hFinCast r :=
    hFin_val_inj (by rw [hFinOfClamp_val, hFinCast_val, min_eq_left (hFin_val_lt r).le])
  have hr_succ : hFinOfClamp N (hval r + 1) = hFinSucc r :=
    hFin_val_inj (by rw [hFinOfClamp_val, hFinSucc_val, min_eq_left (nat_succ_le_of_lt (hFin_val_lt r))])
  have hstep_eq (w : Ω) : stepFlag (hlegA w) r = a r w := by
    apply R12EngineLift.Flag.ext; intro x
    rw [← (stepFlag_zOn (hlegA w) r).integral x, ← ((hbox r).1 w).integral x, stepFlag_cut_int, hA_eq]
  obtain ⟨w0⟩ := ‹Nonempty Ω›
  let cM : G.R := cardM (hlegA w0)
  let cV : G.R := res G (hnatToReal (hcard (ZSeg (-R) R)))
  have hcM_gr : W1.Grow p.val cM.val 1 := hcM w0
  have hTE := triple_sum_eq (Zfam := fun w v => (hlegA w).E r v) (hports_E_pair_app r) r
  have hTA' := triple_sum_eq (Zfam := fun w v => (hlegA w).A' r (1 - ZSeg.val v)) (hports_A'_pair_app r) r
  have hbwd_le : ((path (hval r + 1)).cut (hintToReal t)).leak ((path (hval r) + a r).cut (hintToReal t)) ≤
      cM * (E.mean (fun w => (hlegA w).stepCompErr r) +
        (2 * cM) * E.mean (fun w => cumCompErr (hlegA w) (hFinSucc r)) +
        cM * E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))) := by
    have h1 : ((path (hval r + 1)).cut (hintToReal t)).leak ((path (hval r) + a r).cut (hintToReal t)) ≤
        E.mean (fun w => cardM (hlegA w) * stepLiftErr (hlegA w) r) := by
      refine E.mean_mono (E.cut_leak_approx _ _) (herr_app r).1 fun (w : Ω) => ?_
      change subLeak ((dpFlag (hlegA w) (hFinOfClamp N (hval r + 1))).cut (hintToReal t))
        ((flagAdd (dpFlag (hlegA w) (hFinOfClamp N (hval r))) (a r w)).cut (hintToReal t)) ≤ _
      rw [hr_succ, hr_cast, ← hstep_eq w, flagAdd_comm, dpFlag_cut_int]
      exact dpFlag_step_add_le_bwd (hlegA w) r t
    refine h1.trans_eq ?_
    have ha1 : ∃ u, Approx (I := E.Ω) (fun w => (hlegA w).stepCompErr r) u :=
      approx_slice_left (f := fun k w => (hlegA w).stepCompErr k) hstep_comp_pair_app r
    have ha2 : ∃ u, Approx (I := E.Ω) (fun w => cumCompErr (hlegA w) (hFinSucc r)) u :=
      approx_cumCompErr_w (hFinSucc r)
    have ha3 : ∃ u, Approx (I := E.Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) u :=
      hTE.2.2.1
    rw [← E.mean_mul (2 * cM) ha2, ← E.mean_mul cM ha3,
      ← E.mean_add ha1 (approx_mul _ ha2), ← E.mean_add (approx_add ha1 (approx_mul _ ha2)) (approx_mul _ ha3),
      ← E.mean_mul cM (approx_add (approx_add ha1 (approx_mul _ ha2)) (approx_mul _ ha3))]
    exact congrArg E.mean (funext fun (w : Ω) => by unfold stepLiftErr; rw [hcardM_eq w w0])
  have hfwd_le : ((path (hval r) + a r).cut (hintToReal t)).leak ((path (hval r + 1)).cut (hintToReal t)) ≤
      cV * ((1 + 2 * cM) * E.mean (fun w => (hlegA w).stepCompErr r) +
        (cM + 2 * cM ^ 2) * E.mean (fun w => cumCompErr (hlegA w) (hFinCast r)) +
        cM ^ 2 * E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))) +
      cM ^ 2 * E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) := by
    have h1 : ((path (hval r) + a r).cut (hintToReal t)).leak ((path (hval r + 1)).cut (hintToReal t)) ≤
        E.mean (fun w => stepFwdErr (hlegA w) r) := by
      refine E.mean_mono (E.cut_leak_approx _ _) (herr_app r).2 fun (w : Ω) => ?_
      change subLeak ((flagAdd (dpFlag (hlegA w) (hFinOfClamp N (hval r))) (a r w)).cut (hintToReal t))
        ((dpFlag (hlegA w) (hFinOfClamp N (hval r + 1))).cut (hintToReal t)) ≤ _
      rw [hr_succ, hr_cast, ← hstep_eq w, flagAdd_comm, dpFlag_cut_int]
      exact dpFlag_step_add_le_fwd (hlegA w) r t
    refine h1.trans_eq ?_
    have ha1 : ∃ u, Approx (I := E.Ω) (fun w => (hlegA w).stepCompErr r) u :=
      approx_slice_left (f := fun k w => (hlegA w).stepCompErr k) hstep_comp_pair_app r
    have ha2 : ∃ u, Approx (I := E.Ω) (fun w => cumCompErr (hlegA w) (hFinCast r)) u :=
      approx_cumCompErr_w (hFinCast r)
    have ha3 : ∃ u, Approx (I := E.Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) u :=
      hTE.2.2.1
    have ha4 : ∃ u, Approx (I := E.Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) u :=
      hTA'.2.2.1
    rw [← E.mean_mul (1 + 2 * cM) ha1, ← E.mean_mul (cM + 2 * cM ^ 2) ha2,
      ← E.mean_mul (cM ^ 2) ha3, ← E.mean_mul (cM ^ 2) ha4,
      ← E.mean_add (approx_mul _ ha1) (approx_mul _ ha2),
      ← E.mean_add (approx_add (approx_mul _ ha1) (approx_mul _ ha2)) (approx_mul _ ha3),
      ← E.mean_mul cV (approx_add (approx_add (approx_mul _ ha1) (approx_mul _ ha2)) (approx_mul _ ha3)),
      ← E.mean_add (approx_mul cV (approx_add (approx_add (approx_mul _ ha1) (approx_mul _ ha2)) (approx_mul _ ha3))) (approx_mul _ ha4)]
    exact congrArg E.mean (funext fun (w : Ω) => by
      unfold stepFwdErr
      have hconst_sum := hsum_const smV ((1 + 2 * cM) * (hlegA w).stepCompErr r +
        (cM + 2 * cM ^ 2) * cumCompErr (hlegA w) (hFinCast r) +
        cM ^ 2 * hsum (I := ZSeg (-R) R) (fun v' => cumPortsErr (hlegA w) ((hlegA w).E r v') (hFinCast r)))
      have hmul_sum := hsum_mul_left smV (cM ^ 2) (hTA'.2.2.2 w)
      dsimp only [cV]
      rw [← hconst_sum, ← hmul_sum, ← hsum_add smV (approx_const _ _) (approx_mul _ (hTA'.2.2.2 w))]
      exact congrArg (hsum (I := ZSeg (-R) R)) (funext fun v => by rw [hcardM_eq w w0]; ring))
  have hmul_much {c x : G.R} (hc : W1.Grow p.val c.val 1) (hx : W1.Much p.val x.val 1) :
      W1.Much p.val (c * x).val 1 := by
    change W1.Much p.val (c.val * x.val) 1; rw [mul_comm]; exact much_mul_grow hx hc
  have hadd_much {x y : G.R} (hx : W1.Much p.val x.val 1) (hy : W1.Much p.val y.val 1) :
      W1.Much p.val (x + y).val 1 := much_add hx hy
  have hgr_2cM : W1.Grow p.val (2 * cM).val 1 := by
    change W1.Grow p.val (2 * cM.val) 1; exact grow_mul_nat 2 hcM_gr
  have hgr_12cM : W1.Grow p.val (1 + 2 * cM).val 1 := by
    change W1.Grow p.val (1 + 2 * cM.val) 1; exact grow_add (grow_one p.val) (grow_mul_nat 2 hcM_gr)
  have hgr_cM2 : W1.Grow p.val (cM ^ 2).val 1 := by
    have hsqM : (cM ^ 2).val = cM.val * cM.val := by rw [sq]; rfl
    rw [hsqM]; exact grow_mul hcM_gr hcM_gr
  have hgr_cM_2cM2 : W1.Grow p.val (cM + 2 * cM ^ 2).val 1 := by
    have hsqM : (cM ^ 2).val = cM.val * cM.val := by rw [sq]; rfl
    change W1.Grow p.val (cM.val + 2 * (cM ^ 2).val) 1
    rw [hsqM]; exact grow_add hcM_gr (grow_mul_nat 2 (grow_mul hcM_gr hcM_gr))
  have hbwd_much : W1.Much p.val (((path (hval r + 1)).cut (hintToReal t)).leak ((path (hval r) + a r).cut (hintToReal t))).val 1 :=
    much_of_le (Cut.leak_nonneg _ _) hbwd_le
      (hmul_much hcM_gr (hadd_much (hadd_much (hstepComp_much r) (hmul_much hgr_2cM (hcumComp_much (hFinSucc r))))
        (hmul_much hcM_gr (hsum_ports_E_much r))))
  have hfwd_much : W1.Much p.val (((path (hval r) + a r).cut (hintToReal t)).leak ((path (hval r + 1)).cut (hintToReal t))).val 1 :=
    much_of_le (Cut.leak_nonneg _ _) hfwd_le
      (hadd_much (hmul_much hcV (hadd_much (hadd_much (hmul_much hgr_12cM (hstepComp_much r))
        (hmul_much hgr_cM_2cM2 (hcumComp_much (hFinCast r)))) (hmul_much hgr_cM2 (hsum_ports_E_much r))))
        (hmul_much hgr_cM2 (hsum_ports_A'_much r)))
  exact le_antisymm ((wall_le (E := E)).mpr hbwd_much) ((wall_le (E := E)).mpr hfwd_much)

private abbrev WriteTheta (Ω : Obj.{0}) := ProdObj Bit (ProdObj Page (ProdObj Bit Ω))

private theorem write_atom_leg {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    (d : Deck (room Ω pos)) :
    (∀ (Q : Probe) (θ : Q → WriteTheta Ω) (k : Q → Bank) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun p => Law.code ((d.atom (ifst (θ p)) (ifst (isnd (θ p))) (ifst (isnd (isnd (θ p)))) (k p) (isnd (isnd (isnd (θ p))))).cut (hintToReal (t p))).zone)) ∧
    (∀ (Q : Probe) (θ : Q → WriteTheta Ω) (k : Q → Bank) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun p => Law.code ((d.atom (ifst (θ p)) (ifst (isnd (θ p))) (rev (ifst (isnd (isnd (θ p))))) (k p) (isnd (isnd (isnd (θ p))))).cut (hintToReal (t p))).zone)) := by
  have hAtom_leg : ∀ (Q : Probe) (θ : Q → WriteTheta Ω) (k : Q → Bank) (t : Q → fixed ℤ),
      IsInternal (A := Q.obj) θ → IsInternal (A := Q.obj) k → IsInternal (A := Q.obj) t →
      C.zoneSpace.plot (I := Q) (fun p => Law.code ((d.atom (ifst (θ p)) (ifst (isnd (θ p))) (ifst (isnd (isnd (θ p)))) (k p) (isnd (isnd (isnd (θ p))))).cut (hintToReal (t p))).zone) := by
    intro Q θ k t hθ hk ht
    let I := ProdObj Bit (ProdObj Page (ProdObj Bit Bank))
    have hAtom_fam : LegalRayFam (I := I) (fun u => d.atom (ifst u) (ifst (isnd u)) (ifst (isnd (isnd u))) (isnd (isnd (isnd u)))) := by
      have hx_fam : LegalRayFam (I := I) (fun u => d.x (ipair (ifst u) (isnd (isnd (isnd u))))
          (side (ieval (ifst (isnd u)) (isnd (isnd (isnd u)))) (ifst (isnd (isnd u))))) :=
        d.legal.comp (StackOps.internal_ipair
          (internalComp internal_readName (internalComp (internal_oneSet Pairing)
            (StackOps.internal_ipair (StackOps.internal_ifst _ _)
              (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) (StackOps.internal_isnd _ _))))))
          (internal_side
            (internal_arr_eval (internalComp (StackOps.internal_ifst _ _) (StackOps.internal_isnd _ _))
              (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) (StackOps.internal_isnd _ _))))
            (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) (StackOps.internal_isnd _ _)))))
      refine hx_fam.bend_param (fun u => dial G (ieval (ifst (isnd u)) (isnd (isnd (isnd u)))) (ifst (isnd (isnd u))))
        fun P vi z hvi hz => internal_effect
          (internal_arr_eval (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) hvi))
            (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) hvi))))
          (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) hvi)))
          hz
    have hv_int : IsInternal (A := Q.obj) (B := I)
        (fun p => ipair (ifst (θ p)) (ipair (ifst (isnd (θ p))) (ipair (ifst (isnd (isnd (θ p)))) (k p)))) :=
      StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) hθ)
        (StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) hθ))
          (StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) hθ))) hk))
    have hl_int : IsInternal (A := Q.obj) (B := Ω) (fun p => isnd (isnd (isnd (θ p)))) :=
      internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) hθ))
    have hpl := (hAtom_fam Q _ _ hv_int hl_int).1 Q (iid Q.obj) (fun p => hintToReal (t p)) (internal_hintToReal ht)
    have heq : (fun p => Law.code ((d.atom (ifst (θ p)) (ifst (isnd (θ p))) (ifst (isnd (isnd (θ p)))) (k p) (isnd (isnd (isnd (θ p))))).cut (hintToReal (t p))).zone) =
        fun p => Law.code ((d.atom (ifst (ipair (ifst (θ (ieval (iid Q.obj) p))) (ipair (ifst (isnd (θ (ieval (iid Q.obj) p)))) (ipair (ifst (isnd (isnd (θ (ieval (iid Q.obj) p))))) (k (ieval (iid Q.obj) p))))))
          (ifst (isnd (ipair (ifst (θ (ieval (iid Q.obj) p))) (ipair (ifst (isnd (θ (ieval (iid Q.obj) p)))) (ipair (ifst (isnd (isnd (θ (ieval (iid Q.obj) p))))) (k (ieval (iid Q.obj) p)))))))
          (ifst (isnd (isnd (ipair (ifst (θ (ieval (iid Q.obj) p))) (ipair (ifst (isnd (θ (ieval (iid Q.obj) p)))) (ipair (ifst (isnd (isnd (θ (ieval (iid Q.obj) p))))) (k (ieval (iid Q.obj) p))))))))
          (isnd (isnd (isnd (ipair (ifst (θ (ieval (iid Q.obj) p))) (ipair (ifst (isnd (θ (ieval (iid Q.obj) p)))) (ipair (ifst (isnd (isnd (θ (ieval (iid Q.obj) p))))) (k (ieval (iid Q.obj) p))))))))
          (isnd (isnd (isnd (θ (ieval (iid Q.obj) p)))))).cut (hintToReal (t p))).zone :=
      funext fun p => by rw [idEval Q.obj p, ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair]
    rw [heq]; exact hpl
  refine ⟨hAtom_leg, fun Q θ k t hθ hk ht => ?_⟩
  have hθ' : IsInternal (A := Q.obj) (B := WriteTheta Ω)
      (fun p => ipair (ifst (θ p)) (ipair (ifst (isnd (θ p))) (ipair (rev (ifst (isnd (isnd (θ p))))) (isnd (isnd (isnd (θ p))))))) :=
    StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) hθ)
      (StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) hθ))
        (StackOps.internal_ipair (internalComp internal_rev (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) hθ))))
          (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) hθ)))))
  have h1 := hAtom_leg Q _ k t hθ' hk ht
  have heq : (fun p => Law.code ((d.atom (ifst (θ p)) (ifst (isnd (θ p))) (rev (ifst (isnd (isnd (θ p))))) (k p) (isnd (isnd (isnd (θ p))))).cut (hintToReal (t p))).zone) =
      fun p => Law.code ((d.atom (ifst (ipair (ifst (θ p)) (ipair (ifst (isnd (θ p))) (ipair (rev (ifst (isnd (isnd (θ p))))) (isnd (isnd (isnd (θ p))))))))
        (ifst (isnd (ipair (ifst (θ p)) (ipair (ifst (isnd (θ p))) (ipair (rev (ifst (isnd (isnd (θ p))))) (isnd (isnd (isnd (θ p)))))))))
        (ifst (isnd (isnd (ipair (ifst (θ p)) (ipair (ifst (isnd (θ p))) (ipair (rev (ifst (isnd (isnd (θ p))))) (isnd (isnd (isnd (θ p))))))))))
        (k p) (isnd (isnd (isnd (ipair (ifst (θ p)) (ipair (ifst (isnd (θ p))) (ipair (rev (ifst (isnd (isnd (θ p))))) (isnd (isnd (isnd (θ p))))))))))).cut (hintToReal (t p))).zone := by
    funext p
    have hcongr : ∀ (a1 a2 : Bit) (b1 b2 : Page) (c1 c2 : Bit) (w1 w2 : Ω),
        a1 = a2 → b1 = b2 → c1 = c2 → w1 = w2 →
        Law.code ((d.atom a1 b1 c1 (k p) w1).cut (hintToReal (t p))).zone =
        Law.code ((d.atom a2 b2 c2 (k p) w2).cut (hintToReal (t p))).zone :=
      fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 => by subst h1; subst h2; subst h3; subst h4; rfl
    exact hcongr _ _ _ _ _ _ _ _
      (ifst_ipair _ _).symm
      (by rw [isnd_ipair, ifst_ipair])
      (by rw [isnd_ipair, isnd_ipair, ifst_ipair])
      (by rw [isnd_ipair, isnd_ipair, isnd_ipair])
  rw [heq]; exact h1

private def writeCutSeq {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (x : d.Box rawRad) (θ : WriteTheta Ω) : CutSeq V N atomRad where
  A := fun k t => (d.atom (ifst θ) (ifst (isnd θ)) (ifst (isnd (isnd θ))) k (isnd (isnd (isnd θ)))).cut (hintToReal t)
  A' := fun k t => (d.atom (ifst θ) (ifst (isnd θ)) (rev (ifst (isnd (isnd θ)))) k (isnd (isnd (isnd θ)))).cut (hintToReal t)
  anti := fun k _ _ h => (d.atom _ _ _ k _).antitone (hintToReal_mono h)
  anti' := fun k _ _ h => (d.atom _ _ _ k _).antitone (hintToReal_mono h)
  low := fun k t ht => (Box.atom x _ _ _ k _).within.low (hintToReal_mono ht)
  high := fun k t ht => (Box.atom x _ _ _ k _).within.high (lt_of_not_ge fun h => not_lt_of_ge (hintToReal_le_iff.mp h) ht)
  low' := fun k t ht => (Box.atom x _ _ _ k _).within.low (hintToReal_mono ht)
  high' := fun k t ht => (Box.atom x _ _ _ k _).within.high (lt_of_not_ge fun h => not_lt_of_ge (hintToReal_le_iff.mp h) ht)
  nnR := nat_z_nn _
  modN := q_mod_deep (by decide)
  modR := by rw [atomRad, nat_z_real]; exact q_mod_deep (by decide)
  legalA := fun Q k t hk ht => (write_atom_leg d).1 Q (fun _ => θ) k t (internalConst Q.obj θ) hk ht
  legalA' := fun Q k t hk ht => (write_atom_leg d).2 Q (fun _ => θ) k t (internalConst Q.obj θ) hk ht

private def writePath {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (x : d.Box rawRad) (b : Bit) (q : Page) (s : Bit) (j : Hy ℕ) : (room Ω pos).Ray :=
  ⟨fun w => dpFlag (writeCutSeq x (ipair b (ipair q (ipair s w)))) (hFinOfClamp N j), fun Q u => by
    let θ0 : WriteTheta Ω := ipair live (ipair spread (ipair plus (Classical.choice ‹Nonempty Ω›)))
    have hdp_fam := dpFlag_legal_family (writeCutSeq x) θ0 (write_atom_leg d).1 (write_atom_leg d).2
    have hθ : IsInternal (A := Q.obj) (B := WriteTheta Ω) (fun p => ipair b (ipair q (ipair s (ieval u p)))) :=
      StackOps.internal_ipair (internalConst Q.obj b)
        (StackOps.internal_ipair (internalConst Q.obj q) (StackOps.internal_ipair (internalConst Q.obj s) ⟨u, rfl⟩))
    exact hdp_fam Q _ (fun _ => hFinOfClamp N j) hθ (internalConst Q.obj _)⟩

private theorem writePath_legal {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (x : d.Box rawRad) :
    LegalRayFam (I := ProdObj Row Bit)
      (fun p => writePath x (ifst (ifst p)) (ifst (isnd (ifst p))) (isnd p) (hval (isnd (isnd (ifst p))))) := by
  let θ0 : WriteTheta Ω := ipair live (ipair spread (ipair plus (Classical.choice ‹Nonempty Ω›)))
  have hdp_fam := dpFlag_legal_family (writeCutSeq x) θ0 (write_atom_leg d).1 (write_atom_leg d).2
  intro Q v l hv hl
  have hθ : IsInternal (A := Q.obj) (B := WriteTheta Ω)
      (fun p => ipair (ifst (ifst (v p))) (ipair (ifst (isnd (ifst (v p)))) (ipair (isnd (v p)) (l p)))) :=
    StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_ifst _ _) hv))
      (StackOps.internal_ipair (internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_ifst _ _) hv)))
        (StackOps.internal_ipair (internalComp (StackOps.internal_isnd _ _) hv) hl))
  have hr : IsInternal (A := Q.obj) (B := EndPos) (fun p => hFinOfClamp N (hval (isnd (isnd (ifst (v p)))))) :=
    internalComp (internal_hFinOfClamp N) (internalComp (hval_internal (N + 1))
      (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_ifst _ _) hv))))
  exact hdp_fam Q _ _ hθ hr

private def writeSeq {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (x : d.Box rawRad) (b : Bit) (q : Page) (s : Bit) (w : Ω) : CutSeq V N atomRad :=
  writeCutSeq x (ipair b (ipair q (ipair s w)))

private theorem write_err_app {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    (hlegA : Ω → CutSeq V N atomRad)
    (hA_w : ∀ {J : Obj.{0}} {w : J → Ω} {k : J → Bank} {t : J → Hy ℤ},
      IsInternal w → IsInternal k → IsInternal (A := J) (B := fixed ℤ) t →
      LegalFam (I := J) (fun j => ((hlegA (w j)).A (k j) (t j)).zone))
    (hA'_w : ∀ {J : Obj.{0}} {w : J → Ω} {k : J → Bank} {t : J → Hy ℤ},
      IsInternal w → IsInternal k → IsInternal (A := J) (B := fixed ℤ) t →
      LegalFam (I := J) (fun j => ((hlegA (w j)).A' (k j) (t j)).zone)) :
    (∀ k : Bank, ∃ u, Approx (I := ProdObj (ZSeg (-atomRad) atomRad) Ω)
      (fun p => compErr ((hlegA (right p)).A k (ZSeg.val (left p) + 1))
        ((hlegA (right p)).A' k (-ZSeg.val (left p)))) u) ∧
    (∃ u, Approx (I := ProdObj Bank Ω) (fun p => (hlegA (right p)).stepCompErr (left p)) u) ∧
    (∀ r : Bank, ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω)
      (fun p => portsLeak ((hlegA (right p)).E r (left (left p)))
        ((hlegA (right p)).A (left (right (left p))) (ZSeg.val (right (right (left p))) + 1))
        ((hlegA (right p)).A' (left (right (left p))) (-ZSeg.val (right (right (left p)))))) u) ∧
    (∀ r : Bank, ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω)
      (fun p => portsLeak ((hlegA (right p)).A' r (1 - ZSeg.val (left (left p))))
        ((hlegA (right p)).A (left (right (left p))) (ZSeg.val (right (right (left p))) + 1))
        ((hlegA (right p)).A' (left (right (left p))) (-ZSeg.val (right (right (left p)))))) u) ∧
    (∀ r : Bank,
      (∃ u, Approx (I := Ω) (fun w => cardM (hlegA w) * stepLiftErr (hlegA w) r) u) ∧
      (∃ u, Approx (I := Ω) (fun w => stepFwdErr (hlegA w) r) u)) := by
  have hN_mod : G.Mod (hnatToReal N) := q_mod_deep (by decide)
  have hR_mod : G.Mod (hintToReal atomRad) := by rw [atomRad, nat_z_real]; exact q_mod_deep (by decide)
  have hcomp_app {J : Obj.{0}} (tJ : Testable J) {A B : J → V.Sub}
      (lA : LegalFam (fun j => (A j).zone)) (lB : LegalFam (fun j => (B j).zone)) :
      ∃ u, Approx (I := J) (fun j => compErr (A j) (B j)) u := by
    have h1 := legalSubVal_dim tJ (legalFam_inf_sub lA lB)
    have h2 := approx_sub (approx_const J V.dim) (legalSubVal_dim tJ (legalFam_sup_sub lA lB))
    obtain ⟨u, hu⟩ := approx_add h1 h2
    refine ⟨u, fun j => ?_⟩
    have hj := hu j; dsimp only at hj ⊢
    have hceq : compErr (A j) (B j) = (A j ⊓ B j).dim + (V.dim - (A j ⊔ B j).dim) := rfl
    rwa [hceq]
  have hports_app {J : Obj.{0}} (tJ : Testable J) {Z D D' : J → V.Sub}
      (lZ : LegalFam (fun j => (Z j).zone)) (lD : LegalFam (fun j => (D j).zone)) (lD' : LegalFam (fun j => (D' j).zone)) :
      ∃ u, Approx (I := J) (fun j => portsLeak (Z j) (D j) (D' j)) u := by
    have h1 := legalSubVal_dim tJ lZ
    have h2 := legalSubVal_dim tJ (legalFam_sup_sub (legalFam_inf_sub lZ lD) (legalFam_inf_sub lZ lD'))
    obtain ⟨u, hu⟩ := approx_sub h1 h2
    refine ⟨u, fun j => ?_⟩
    have hj := hu j; dsimp only at hj ⊢
    have hpeq : portsLeak (Z j) (D j) (D' j) = (Z j).dim - ((Z j ⊓ D j) ⊔ (Z j ⊓ D' j)).dim := by
      unfold portsLeak subLeak
      rw [inf_eq_right.mpr (sup_le inf_le_left inf_le_left)]
    rwa [hpeq]
  have smN : G.Small (HFin N) := small_hFin hN_mod
  have smV : G.Small (ZSeg (-atomRad) atomRad) := zseg_small (by rw [hintToReal_neg]; exact mod_neg hR_mod) hR_mod
  have tV : Testable (ZSeg (-atomRad) atomRad) := small_testable smV
  have tN : Testable (HFin N) := small_testable smN
  have hcomp_kV : ∀ (k : Bank), ∃ u, Approx (I := ProdObj (ZSeg (-atomRad) atomRad) Ω)
      (fun p => compErr ((hlegA (right p)).A k (ZSeg.val (left p) + 1))
        ((hlegA (right p)).A' k (-ZSeg.val (left p)))) u := fun k =>
    hcomp_app (testable_prod tV ‹Testable Ω›)
      (hA_w in_right (internalConst _ k) (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y)
        (internalComp CutSeq.zsegVal_internal in_left) (internalConst _ (B := fixed ℤ) 1)))
      (hA'_w in_right (internalConst _ k) (internal_int_neg (internalComp CutSeq.zsegVal_internal in_left)))
  have hcomp_NkV : ∃ u, Approx (I := ProdObj (ProdObj Bank Ω) (ZSeg (-atomRad) atomRad))
      (fun p => compErr ((hlegA (right (left p))).A (left (left p)) (ZSeg.val (right p) + 1))
        ((hlegA (right (left p))).A' (left (left p)) (-ZSeg.val (right p)))) u :=
    hcomp_app (testable_prod (testable_prod tN ‹Testable Ω›) tV)
      (hA_w (internalComp in_right in_left) (internalComp in_left in_left)
        (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y)
          (internalComp CutSeq.zsegVal_internal in_right) (internalConst _ (B := fixed ℤ) 1)))
      (hA'_w (internalComp in_right in_left) (internalComp in_left in_left)
        (internal_int_neg (internalComp CutSeq.zsegVal_internal in_right)))
  have hstep_comp : ∃ u, Approx (I := ProdObj Bank Ω) (fun p => (hlegA (right p)).stepCompErr (left p)) u := by
    obtain ⟨u, hu⟩ := approx_hsum smV hcomp_NkV
    exact ⟨u, fun p => by
      have hp := hu p; dsimp only at hp ⊢
      have heq : (hlegA (right p)).stepCompErr (left p) =
          hsum (I := ZSeg (-atomRad) atomRad) (fun v => compErr ((hlegA (right (left (zip p v)))).A (left (left (zip p v))) (ZSeg.val (right (zip p v)) + 1))
            ((hlegA (right (left (zip p v)))).A' (left (left (zip p v))) (-ZSeg.val (right (zip p v))))) := by
        unfold CutSeq.stepCompErr; refine congrArg (hsum (I := ZSeg (-atomRad) atomRad)) (funext fun v => by simp only [left_zip, right_zip])
      rwa [heq]⟩
  have hports_E (r : Bank) : ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω)
      (fun p => portsLeak ((hlegA (right p)).E r (left (left p)))
        ((hlegA (right p)).A (left (right (left p))) (ZSeg.val (right (right (left p))) + 1))
        ((hlegA (right p)).A' (left (right (left p))) (-ZSeg.val (right (right (left p)))))) u := by
    let J := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω
    have tJ : Testable J := testable_prod (testable_prod tV (testable_prod tN tV)) ‹Testable Ω›
    have hv1 : IsInternal (A := J) (B := fixed ℤ) (fun p => ZSeg.val (left (left p))) :=
      internalComp CutSeq.zsegVal_internal (internalComp in_left in_left)
    have hk2 : IsInternal (A := J) (B := Bank) (fun p => left (right (left p))) :=
      internalComp in_left (internalComp in_right in_left)
    have hv2 : IsInternal (A := J) (B := fixed ℤ) (fun p => ZSeg.val (right (right (left p)))) :=
      internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right in_left))
    have lE : LegalFam (I := J) (fun p => ((hlegA (right p)).E r (left (left p))).zone) :=
      legalFam_inf_sub (hA_w in_right (internalConst J r) hv1) (hA'_w in_right (internalConst J r) (internal_int_neg hv1))
    exact hports_app tJ lE
      (hA_w in_right hk2 (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y) hv2 (internalConst J (B := fixed ℤ) 1)))
      (hA'_w in_right hk2 (internal_int_neg hv2))
  have hports_A' (r : Bank) : ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω)
      (fun p => portsLeak ((hlegA (right p)).A' r (1 - ZSeg.val (left (left p))))
        ((hlegA (right p)).A (left (right (left p))) (ZSeg.val (right (right (left p))) + 1))
        ((hlegA (right p)).A' (left (right (left p))) (-ZSeg.val (right (right (left p)))))) u := by
    let J := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω
    have tJ : Testable J := testable_prod (testable_prod tV (testable_prod tN tV)) ‹Testable Ω›
    have hv1 : IsInternal (A := J) (B := fixed ℤ) (fun p => 1 - ZSeg.val (left (left p))) :=
      ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x - y) (internalConst J (B := fixed ℤ) 1)
        (internalComp CutSeq.zsegVal_internal (internalComp in_left in_left))
    have hk2 : IsInternal (A := J) (B := Bank) (fun p => left (right (left p))) :=
      internalComp in_left (internalComp in_right in_left)
    have hv2 : IsInternal (A := J) (B := fixed ℤ) (fun p => ZSeg.val (right (right (left p)))) :=
      internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right in_left))
    exact hports_app tJ (hA'_w in_right (internalConst J r) hv1)
      (hA_w in_right hk2 (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y) hv2 (internalConst J (B := fixed ℤ) 1)))
      (hA'_w in_right hk2 (internal_int_neg hv2))
  have hcumComp_app (j : EndPos) : ∃ u, Approx (I := Ω) (fun w => cumCompErr (hlegA w) j) u := by
    have hp := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (in_right (I := Ω) (J := Bank)))
      (internalConst (ProdObj Ω Bank) (B := fixed ℕ) (hval j))
    obtain ⟨u0, hu0⟩ := hstep_comp
    obtain ⟨u1, hu1⟩ := internalComp ⟨u0, rfl⟩ (zip_internal (in_right (I := Ω) (J := Bank)) in_left)
    have h1 : ∃ u, Approx (I := ProdObj Ω Bank) (fun p => (hlegA (left p)).stepCompErr (right p)) u :=
      ⟨u1, fun p => by rw [← congrFun hu1 p]; simpa only [left_zip, right_zip] using hu0 (zip (right p) (left p))⟩
    obtain ⟨u2, hu2⟩ := approx_ite hp h1 (approx_const _ 0)
    obtain ⟨u3, hu3⟩ := approx_hsum smN ⟨u2, hu2⟩
    exact ⟨u3, fun w => by
      have hw := hu3 w; dsimp only at hw ⊢
      convert hw using 2
      exact congrArg (hsum (I := Bank)) (funext fun k => by
        by_cases h1 : hval k < hval j
        · rw [ite_eq_left h1, ite_eq_left (by simpa only [right_zip] using h1), left_zip, right_zip]
        · rw [ite_eq_right h1, ite_eq_right (by simpa only [right_zip] using h1)])⟩
  have hcumPorts_sum_app (r : Bank) (Zfam : Ω → ZSeg (-atomRad) atomRad → V.Sub)
      (hP : ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-atomRad) atomRad) (ProdObj Bank (ZSeg (-atomRad) atomRad))) Ω)
        (fun p => portsLeak (Zfam (right p) (left (left p)))
          ((hlegA (right p)).A (left (right (left p))) (ZSeg.val (right (right (left p))) + 1))
          ((hlegA (right p)).A' (left (right (left p))) (-ZSeg.val (right (right (left p)))))) u) :
      ∃ u, Approx (I := Ω) (fun w => hsum (I := ZSeg (-atomRad) atomRad) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r))) u := by
    obtain ⟨u0, hu0⟩ := hP
    let J1 := ProdObj Ω (ZSeg (-atomRad) atomRad)
    let J2 := ProdObj J1 Bank
    let J3 := ProdObj J2 (ZSeg (-atomRad) atomRad)
    obtain ⟨u1, hu1⟩ := internalComp ⟨u0, rfl⟩
      (zip_internal (zip_internal (internalComp in_right (internalComp in_left in_left))
        (zip_internal (internalComp in_right in_left) in_right))
        (internalComp in_left (internalComp in_left in_left)))
    have ha3 : ∃ u, Approx (I := J3) (fun p => portsLeak (Zfam (left (left (left p))) (right (left (left p))))
        ((hlegA (left (left (left p)))).A (right (left p)) (ZSeg.val (right p) + 1))
        ((hlegA (left (left (left p)))).A' (right (left p)) (-ZSeg.val (right p)))) u :=
      ⟨u1, fun p => by
        rw [← congrFun hu1 p]
        simpa only [left_zip, right_zip] using hu0 (zip (zip (right (left (left p))) (zip (right (left p)) (right p))) (left (left (left p))))⟩
    obtain ⟨u2, hu2⟩ := approx_hsum smV ha3
    have ha2 : ∃ u, Approx (I := J2) (fun p => (hlegA (left (left p))).stepPortsErr (Zfam (left (left p)) (right (left p))) (right p)) u :=
      ⟨u2, fun p => by
        have hp := hu2 p; dsimp only at hp ⊢
        have heq : (hlegA (left (left p))).stepPortsErr (Zfam (left (left p)) (right (left p))) (right p) =
            hsum (I := ZSeg (-atomRad) atomRad) (fun v => portsLeak (Zfam (left (left (left (zip p v)))) (right (left (left (zip p v)))))
              ((hlegA (left (left (left (zip p v))))).A (right (left (zip p v))) (ZSeg.val (right (zip p v)) + 1))
              ((hlegA (left (left (left (zip p v))))).A' (right (left (zip p v))) (-ZSeg.val (right (zip p v))))) := by
          unfold CutSeq.stepPortsErr; refine congrArg (hsum (I := ZSeg (-atomRad) atomRad)) (funext fun v => by simp only [left_zip, right_zip])
        rwa [heq]⟩
    have hp_lt := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (in_right (I := J1) (J := Bank)))
      (internalConst J2 (B := fixed ℕ) (hval (hFinCast r)))
    obtain ⟨u2', hu2'⟩ := approx_ite hp_lt ha2 (approx_const _ 0)
    obtain ⟨u1', hu1'⟩ := approx_hsum smN ⟨u2', hu2'⟩
    have ha1 : ∃ u, Approx (I := J1) (fun p => cumPortsErr (hlegA (left p)) (Zfam (left p) (right p)) (hFinCast r)) u :=
      ⟨u1', fun p => by
        have hp := hu1' p; dsimp only at hp ⊢
        convert hp using 2
        exact congrArg (hsum (I := Bank)) (funext fun k => by
          by_cases h1 : hval k < hval (hFinCast r)
          · rw [ite_eq_left h1, ite_eq_left (by simpa only [right_zip] using h1), left_zip, right_zip]
          · rw [ite_eq_right h1, ite_eq_right (by simpa only [right_zip] using h1)])⟩
    obtain ⟨uF, huF⟩ := approx_hsum smV ha1
    exact ⟨uF, fun w => by
      have hw := huF w; dsimp only at hw ⊢
      convert hw using 2
      exact congrArg (hsum (I := ZSeg (-atomRad) atomRad)) (funext fun v => by
        have hl : left (zip w v) = w := left_zip w v
        have hr : right (zip w v) = v := right_zip w v
        rw [hl, hr])⟩
  have herr_app (r : Bank) :
      (∃ u, Approx (I := Ω) (fun w => cardM (hlegA w) * stepLiftErr (hlegA w) r) u) ∧
      (∃ u, Approx (I := Ω) (fun w => stepFwdErr (hlegA w) r) u) := by
    let cM : G.R := cardM (hlegA (Classical.choice ‹Nonempty Ω›))
    let cV : G.R := res G (hnatToReal (hcard (ZSeg (-atomRad) atomRad)))
    have hsc := approx_slice_left (f := fun k w => (hlegA w).stepCompErr k) hstep_comp r
    have hcc_s := hcumComp_app (hFinSucc r)
    have hcc_c := hcumComp_app (hFinCast r)
    have hpe := hcumPorts_sum_app r (fun w v => (hlegA w).E r v) (hports_E r)
    have hpa := hcumPorts_sum_app r (fun w v => (hlegA w).A' r (1 - ZSeg.val v)) (hports_A' r)
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := approx_mul cM (approx_add (approx_add hsc (approx_mul (2 * cM) hcc_s)) (approx_mul cM hpe))
      exact ⟨u, fun w => by
        have hw := hu w; dsimp only at hw ⊢
        have heq : cardM (hlegA w) * stepLiftErr (hlegA w) r =
            cM * ((hlegA w).stepCompErr r + 2 * cM * cumCompErr (hlegA w) (hFinSucc r) +
              cM * hsum (I := ZSeg (-atomRad) atomRad) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) := by
          unfold stepLiftErr; rfl
        rwa [heq]⟩
    · obtain ⟨u, hu⟩ := approx_add
        (approx_mul cV (approx_add (approx_add (approx_mul (1 + 2 * cM) hsc) (approx_mul (cM + 2 * cM ^ 2) hcc_c))
          (approx_mul (cM ^ 2) hpe)))
        (approx_mul (cM ^ 2) hpa)
      exact ⟨u, fun w => by
        have hw := hu w; dsimp only at hw ⊢
        have hconst := hsum_const smV ((1 + 2 * cM) * (hlegA w).stepCompErr r +
          (cM + 2 * cM ^ 2) * cumCompErr (hlegA w) (hFinCast r) +
          cM ^ 2 * hsum (I := ZSeg (-atomRad) atomRad) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))
        have hA'_w_app : ∃ u', Approx (I := ZSeg (-atomRad) atomRad) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r)) u' := by
          -- Reuse `approx_slice_left` from `hcumPorts_sum_app`'s `ha1`!
          obtain ⟨u0, hu0⟩ := hports_A' r
          let J1 := ProdObj Ω (ZSeg (-atomRad) atomRad)
          let J2 := ProdObj J1 Bank
          let J3 := ProdObj J2 (ZSeg (-atomRad) atomRad)
          obtain ⟨u1, hu1⟩ := internalComp ⟨u0, rfl⟩
            (zip_internal (zip_internal (internalComp in_right (internalComp in_left in_left))
              (zip_internal (internalComp in_right in_left) in_right))
              (internalComp in_left (internalComp in_left in_left)))
          have ha3 : ∃ u, Approx (I := J3) (fun p => portsLeak ((hlegA (left (left (left p)))).A' r (1 - ZSeg.val (right (left (left p)))))
              ((hlegA (left (left (left p)))).A (right (left p)) (ZSeg.val (right p) + 1))
              ((hlegA (left (left (left p)))).A' (right (left p)) (-ZSeg.val (right p)))) u :=
            ⟨u1, fun p => by
              rw [← congrFun hu1 p]
              simpa only [left_zip, right_zip] using hu0 (zip (zip (right (left (left p))) (zip (right (left p)) (right p))) (left (left (left p))))⟩
          obtain ⟨u2, hu2⟩ := approx_hsum smV ha3
          have ha2 : ∃ u, Approx (I := J2) (fun p => (hlegA (left (left p))).stepPortsErr ((hlegA (left (left p))).A' r (1 - ZSeg.val (right (left p)))) (right p)) u :=
            ⟨u2, fun p => by
              have hp := hu2 p; dsimp only at hp ⊢
              unfold CutSeq.stepPortsErr
              have heq : (fun v : ZSeg (-atomRad) atomRad => portsLeak ((hlegA (left (left p))).A' r (1 - ZSeg.val (right (left p))))
                  ((hlegA (left (left p))).A (right p) (ZSeg.val v + 1))
                  ((hlegA (left (left p))).A' (right p) (-ZSeg.val v))) =
                  fun v => portsLeak ((hlegA (left (left (left (zip p v))))).A' r (1 - ZSeg.val (right (left (left (zip p v))))))
                    ((hlegA (left (left (left (zip p v))))).A (right (left (zip p v))) (ZSeg.val (right (zip p v)) + 1))
                    ((hlegA (left (left (left (zip p v))))).A' (right (left (zip p v))) (-ZSeg.val (right (zip p v)))) :=
                funext fun v => by simp only [left_zip, right_zip]
              rwa [heq]⟩
          have hp_lt := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (in_right (I := J1) (J := Bank)))
            (internalConst J2 (B := fixed ℕ) (hval (hFinCast r)))
          obtain ⟨u2', hu2'⟩ := approx_ite hp_lt ha2 (approx_const _ 0)
          obtain ⟨u1', hu1'⟩ := approx_hsum smN ⟨u2', hu2'⟩
          have ha1 : ∃ u, Approx (I := J1) (fun p => cumPortsErr (hlegA (left p)) ((hlegA (left p)).A' r (1 - ZSeg.val (right p))) (hFinCast r)) u :=
            ⟨u1', fun p => by
              have hp := hu1' p; dsimp only at hp ⊢
              convert hp using 2
              exact congrArg (hsum (I := Bank)) (funext fun k => by
                by_cases h1 : hval k < hval (hFinCast r)
                · rw [ite_eq_left h1, ite_eq_left (by simpa only [right_zip] using h1), left_zip, right_zip]
                · rw [ite_eq_right h1, ite_eq_right (by simpa only [right_zip] using h1)])⟩
          exact approx_slice_left (f := fun w' v => cumPortsErr (hlegA w') ((hlegA w').A' r (1 - ZSeg.val v)) (hFinCast r)) ha1 w
        have heq : stepFwdErr (hlegA w) r =
            cV * ((1 + 2 * cM) * (hlegA w).stepCompErr r + (cM + 2 * cM ^ 2) * cumCompErr (hlegA w) (hFinCast r) +
              cM ^ 2 * hsum (I := ZSeg (-atomRad) atomRad) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) +
            cM ^ 2 * hsum (I := ZSeg (-atomRad) atomRad) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r)) := by
          unfold stepFwdErr
          rw [← hconst, ← hsum_mul_left smV (cM ^ 2) hA'_w_app,
            ← hsum_add smV (approx_const _ _) (approx_mul _ hA'_w_app)]
          have hcM : cardM (hlegA w) = cM := rfl
          exact congrArg (hsum (I := ZSeg (-atomRad) atomRad)) (funext fun v => by rw [hcM]; ring)
        rwa [heq]⟩
  exact ⟨hcomp_kV, hstep_comp, hports_E, hports_A', herr_app⟩

private theorem write_fold {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (x : d.Box rawRad) (b : Bit) (q : Page) (s : Bit) :
    writePath x b q s 0 = 0 ∧ (∀ j, (writePath x b q s j).ZBox pathRad) ∧ Fold (peak G) (d.atom b q s) (writePath x b q s) := by
  let E := room Ω pos
  have hN_gr : W1.Grow (peak G).val (hnatToReal N) 1 := q_grow_peak (by decide)
  have hR_gr : W1.Grow (peak G).val (hintToReal atomRad) 1 := by
    rw [atomRad, nat_z_real]; exact q_grow_peak (by decide)
  have nnR : 0 ≤ atomRad := nat_z_nn _
  have hP_leg := writePath_legal x
  have hNR_le : hnatToInt N * atomRad ≤ pathRad := by
    rw [← hintToReal_le_iff, hintToReal_mul_B, nat_z_real, atomRad, pathRad, nat_z_real, nat_z_real]
    have hm : (W3.XTR.qScale 507200001 (by omega)).Mod (Q 506000000 * Q 507200000) :=
      mod_mul (q_mod_of_le (hj := by omega) (by omega)) (q_mod_of_le (hj := by omega) (by omega))
    exact (le_abs_self _).trans (q_bound (i := 507200001) (j := 507300000) (hi := by omega) (by omega) hm)
  have hθw : IsInternal (A := Ω) (B := WriteTheta Ω) (fun w => ipair b (ipair q (ipair s w))) :=
    StackOps.internal_ipair (internalConst Ω b)
      (StackOps.internal_ipair (internalConst Ω q) (StackOps.internal_ipair (internalConst Ω s) (internalId Ω)))
  obtain ⟨hcomp_kV, hstep_comp, hports_E, hports_A', herr_app⟩ := write_err_app (writeSeq x b q s)
    (fun hw hk ht Q u => (write_atom_leg d).1 Q _ _ _
      (internalComp (B := Ω) hθw (internalComp hw ⟨u, rfl⟩)) (internalComp hk ⟨u, rfl⟩) (internalComp ht ⟨u, rfl⟩))
    (fun hw hk ht Q u => (write_atom_leg d).2 Q _ _ _
      (internalComp (B := Ω) hθw (internalComp hw ⟨u, rfl⟩)) (internalComp hk ⟨u, rfl⟩) (internalComp ht ⟨u, rfl⟩))
  have hdp_pair_app (Z : E.Ray) :
      (∃ u, Approx (fun k : Bank => (d.atom b q s k).pair Z) u) ∧
      (∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ j : Hy ℕ, j ≤ N →
        G.EqMod (ieval u j) ((writePath x b q s j).pair Z).val) := by
    let _ : HFinite Bank := finite_fin bankSize
    let _ : Testable Bank := small_testable (small_bank G)
    let _ : Nonempty Bank := nonempty_bank
    have lP_e : LegalRayFam (I := EndPos) (fun e => writePath x b q s (hval e)) := by
      have heq : (fun e : EndPos => writePath x b q s (hval e)) =
          fun e => writePath x (ifst (ifst (ipair (ipair b (ipair q e)) s)))
            (ifst (isnd (ifst (ipair (ipair b (ipair q e)) s))))
            (isnd (ipair (ipair b (ipair q e)) s))
            (hval (isnd (isnd (ifst (ipair (ipair b (ipair q e)) s))))) :=
        funext fun e => by simp only [ifst_ipair, isnd_ipair]
      rw [heq]
      exact hP_leg.comp (StackOps.internal_ipair
        (StackOps.internal_ipair (internalConst EndPos b) (StackOps.internal_ipair (internalConst EndPos q) (internalId EndPos)))
        (internalConst EndPos s))
    exact ⟨(d.legal_atom_bank b q s).pair_approx Z, lP_e.pair_approx_nat (Deck.bank_mod_deep G) Z⟩
  have hAtom_congr : ∀ (a1 a2 : Bit) (b1 b2 : Page) (c1 c2 : Bit) (w1 w2 : Ω) (k : Bank) (t : fixed ℤ),
      a1 = a2 → b1 = b2 → c1 = c2 → w1 = w2 →
      ((d.atom a1 b1 c1 k).val w1).cut (hintToReal t) =
        ((d.atom a2 b2 c2 k).val w2).cut (hintToReal t) :=
    fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => by subst h1; subst h2; subst h3; subst h4; rfl
  have hres := dpRayPath_fold_exact (p := peak G) (N := N) (R := atomRad)
    hN_gr hR_gr nnR d.bay (d.atom b q s) (d.atom b q (rev s))
    (fun k => d.atom_wave b q s k) (fun k => ⟨Box.atom x b q s k, Box.atom x b q (rev s) k⟩)
    (writeSeq x b q s)
    (fun (w : Ω) k t => hAtom_congr _ _ _ _ _ _ _ _ k t
      (ifst_ipair _ _)
      (by rw [isnd_ipair, ifst_ipair])
      (by rw [isnd_ipair, isnd_ipair, ifst_ipair])
      (by change isnd (isnd (isnd (ipair (A := Bit) (B := ProdObj Page (ProdObj Bit Ω)) b (ipair q (ipair s w))))) = w
          rw [isnd_ipair, isnd_ipair, isnd_ipair]))
    (fun (w : Ω) k t => hAtom_congr _ _ _ _ _ _ _ _ k t
      (ifst_ipair _ _)
      (by rw [isnd_ipair, ifst_ipair])
      (congrArg rev (by rw [isnd_ipair, isnd_ipair, ifst_ipair]))
      (by change isnd (isnd (isnd (ipair (A := Bit) (B := ProdObj Page (ProdObj Bit Ω)) b (ipair q (ipair s w))))) = w
          rw [isnd_ipair, isnd_ipair, isnd_ipair]))
    (fun j => (writePath x b q s j).legal)
    hdp_pair_app hcomp_kV hstep_comp hports_E hports_A' herr_app
  exact ⟨hres.1, fun j => (hres.2.1 j).mono hNR_le, hres.2.2⟩

/-- Build programs via `dpRayPath_fold_exact` (fixed room, **ZERO `Writes O`**!!). -/
theorem write {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (x : d.Box rawRad) : Ready d :=
  ready x (writePath x) (writePath_legal x)
    (fun b q s j => (write_fold x b q s).2.1 j)
    (fun b q s => by rw [(write_fold x b q s).1]; exact Ray.Near.refl 0)
    (fun b q s i => (write_fold x b q s).2.2.step i)

end PlayBuildSec

/-! ## 3. `Play/Move`: `Wed`, `Expense`, `Mirror`, `Safe` -/

section PlayMoveSec
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {B : HXSysGlobal H μ} [EngineHxLaws B] {D : Lab B}

variable {L : Hy ℝ} {c : Cable E (peak G) D (peak H) L}
variable {d : Deck E} {e : Deck D}

def Wed (d : Deck E) (c : Cable E (peak G) D (peak H) L) (e : Deck D) : Prop :=
  ∀ t, c.Wire (d.tok t) (e.tok t)

theorem send {Y : Tok → D.Ray} (l : LegalRayFam Y)
    (h : ∀ t, c.Wire (d.tok t) (Y t)) :
    ∃ e : Deck D, e.tok = Y ∧ d.Wed c e :=
  ⟨⟨c.bay d.bay, Y, l, fun _ _ => Cable.Twin.out ⟨d.wave _ _, h _, h _⟩⟩, rfl, h⟩

theorem Wed.duo (h : d.Wed c e) (t : Tok) :
    c.Twin d.bay (d.tok t) (d.tok (twin t)) (e.tok t) (e.tok (twin t)) :=
  ⟨d.duo t, h t, h _⟩

theorem Wed.path (h : d.Wed c e) (b : Bit) (q : Page) (s : Bit) (j : Hy ℕ) :
    c.Twin d.bay (d.path b q s j) (d.path b q (rev s) j)
      (e.path b q s j) (e.path b q (rev s) j) :=
  ⟨d.path_wave _ _ _ _, h _, h _⟩

theorem Wed.atom (h : d.Wed c e) (b : Bit) (q : Page) (s : Bit) (i : Bank) :
    c.Twin d.bay (d.atom b q s i) (d.atom b q (rev s) i)
      (e.atom b q s i) (e.atom b q (rev s) i) :=
  ⟨d.atom_wave _ _ _ _, (h _).bend rfl (dial_tame _ _) (dial_whole _ _),
    (h _).bend rfl (dial_tame _ _) (dial_whole _ _)⟩

theorem Wed.plays (h : d.Wed c e) (p : d.Plays) : e.Plays where
  zero b q s := (h.path b q s 0).eq Cable.Wire.zero (p.zero b q s)
  step b q s i := ((h.path b q s (hval i)).add (h.atom b q s i) (h.path b q s (hval i + 1)) (p.step b q s i).symm).symm

/-- Bound bent energies and squared distances between tokens at scale `polish.v`. -/
structure Expense (d : Deck E) (e : Deck D) (L : Hy ℝ) : Prop where
  mild : polish.Mod L
  nn : 0 ≤ L
  energy (t : Tok) {f : Curve G} {g : Curve H} (eq : f.run = g.run) (m : f.Tame (peak G)) :
    W1.AlmostLE polish.v ((e.tok t).bend g).energy.val (L * ((d.tok t).bend f).energy.val)
  d2 (t u : Tok) :
    W1.AlmostLE polish.v ((e.tok t).d2 (e.tok u)).val (L * ((d.tok t).d2 (d.tok u)).val)

private theorem grow_polish_of_peak (G : Scale) [PlayerDials.Deep G] {x : Hy ℝ}
    (h : W1.Grow (peak G).val x 1) : polish.Mod x := by
  have hp_mod : G.Mod polish.v := polish_mod_deep G
  have h1 : W1.Grow polish.v (peak G).val 1 := by
    have hlt : |polish.v - (peak G).val| < 1 := by
      have h0 := ScaleExt.tiny_iff.mp (res_approx hp_mod) 0; simpa only [pow_zero, inv_one] using h0
    have hle : |(peak G).val| ≤ |polish.v| + 1 := by
      have h := abs_sub_abs_le_abs_sub (peak G).val polish.v
      rw [abs_sub_comm] at h; linarith
    refine ⟨2, ?_⟩
    rw [abs_one, mul_one]
    have hm2 : (2 : Hy ℝ) ≤ max 2 |polish.v| := le_max_left _ _
    have hma : |polish.v| ≤ max 2 |polish.v| := le_max_right _ _
    nlinarith
  exact grow_changeBase h1 h

private theorem almostLE_change_B {p q a b : Hy ℝ} (hq : W1.Grow p q 1)
    (h : W1.AlmostLE p a b) : W1.AlmostLE q a b :=
  much_change hq h

private theorem almostLE_of_almostEq_B {p a b : Hy ℝ} (h : W1.AlmostEq p a b) :
    W1.AlmostLE p a b := by
  change W1.Much p (max (a - b) 0) 1
  exact much_of_abs_le h (by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _))

private theorem almostLE_trans_B {p a b c : Hy ℝ}
    (h1 : W1.AlmostLE p a b) (h2 : W1.AlmostLE p b c) : W1.AlmostLE p a c := by
  change W1.Much p (max (a - b) 0) 1 at h1
  change W1.Much p (max (b - c) 0) 1 at h2
  change W1.Much p (max (a - c) 0) 1
  exact much_of_abs_le (much_add h1 h2) (by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    exact max_le (by linarith [le_max_left (a - b) 0, le_max_left (b - c) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _)))

private theorem almostLE_mul_left_B {p L a b : Hy ℝ} (hLnn : 0 ≤ L) (hL : W1.Grow p L 1)
    (h : W1.AlmostLE p a b) : W1.AlmostLE p (L * a) (L * b) := by
  change W1.Much p (max (a - b) 0) 1 at h
  change W1.Much p (max (L * a - L * b) 0) 1
  have hm : max (L * a - L * b) 0 = L * max (a - b) 0 := by
    rw [← mul_sub]
    rcases le_total (a - b) 0 with h1 | h1
    · rw [max_eq_right h1, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hLnn h1)]
    · rw [max_eq_left h1, max_eq_left (mul_nonneg hLnn h1)]
  rw [hm, mul_comm]; exact much_mul_grow h hL

private theorem almostLE_polish_of_peak (G : Scale) [PlayerDials.Deep G] {x y : Hy ℝ}
    (h : W1.AlmostLE (peak G).val x y) : W1.AlmostLE polish.v x y := by
  have hp_mod : G.Mod polish.v := polish_mod_deep G
  have h1 : W1.Grow (peak G).val polish.v 1 := by
    have hlt : |polish.v - (peak G).val| < 1 := by
      have h0 := ScaleExt.tiny_iff.mp (res_approx hp_mod) 0; simpa only [pow_zero, inv_one] using h0
    have hle : |polish.v| ≤ |(peak G).val| + 1 := by
      have h := abs_sub_abs_le_abs_sub polish.v (peak G).val; linarith
    refine ⟨2, ?_⟩
    rw [abs_one, mul_one]
    have hm2 : (2 : Hy ℝ) ≤ max 2 |(peak G).val| := le_max_left _ _
    have hma : |(peak G).val| ≤ max 2 |(peak G).val| := le_max_right _ _
    nlinarith
  exact almostLE_change_B h1 h

theorem Wed.expense (h : d.Wed c e)
    (dist : ∀ t u, W1.AlmostLE (peak G).val ((e.tok t).d2 (e.tok u)).val
      (L * ((d.tok t).d2 (d.tok u)).val)) :
    d.Expense e L where
  mild := grow_polish_of_peak G c.budget.2
  nn := c.budget.1
  energy t _ _ eq m := almostLE_polish_of_peak G ((h.duo t).energy eq m)
  d2 t u := almostLE_polish_of_peak G (dist t u)

theorem Expense.trans {E' : Lab C} {d' : Deck E'} {M : Hy ℝ}
    (h : d.Expense d' M) (k : d'.Expense e L) : d.Expense e (L * M) where
  mild := mod_mul k.mild h.mild
  nn := mul_nonneg k.nn h.nn
  energy t _ _ eq m := by
    rw [mul_assoc]
    exact almostLE_trans_B (k.energy t eq m) (almostLE_mul_left_B k.nn k.mild (h.energy t rfl m))
  d2 t u := by
    rw [mul_assoc]
    exact almostLE_trans_B (k.d2 t u) (almostLE_mul_left_B k.nn k.mild (h.d2 t u))

/-- Preserve matches between tokens along a sample permutation. -/
def Mirror {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {Ω' : Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω'] {W : B.Obj} {pos' : 0 < W.dim}
    (d : Deck (room Ω pos)) (e : Deck (room Ω' pos'))
    (g : HPerm Ω) (g' : HPerm Ω') : Prop :=
  ∀ t u, Ray.Near (peak G) ((d.tok t).pull g) (d.tok u) →
    Ray.Near (peak H) ((e.tok t).pull g') (e.tok u)

/-- Token cuts allowed. -/
def Safe (d : Deck E) (ok : ∀ w, (E.V w).Sub → Prop) : Prop :=
  ∀ t w i, ok w ((d.tok t w).cut i)

end PlayMoveSec

/-! ## 4. `Play/Dance`: `flash`, `slice`, `dance` -/

section PlayDanceSec
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

/-- Joint legality of `g.emit R (f a)` for any `ProjGlass` and legal ray family `f`! -/
theorem projGlass_emit_legal {D : Lab C} {p : G.R} (g : ProjGlass E D p) (R : Reel p)
    {I : Obj.{0}} {f : I → E.Ray} (hf : LegalRayFam f) :
    LegalRayFam (I := I) (fun a => g.emit R (f a)) := by
  intro Q v l hv hl
  obtain ⟨sg, htop, hbot, hins⟩ := integer_grain R.nn R.mod
  refine ⟨fun Q2 w u hu => ?_, fun _ => sg, internalConst Q.obj sg.points, fun q => ?_⟩
  · have hceil : IsInternal (A := Q2.obj) (B := fixed ℤ) (fun q => hyMap (fun x : ℝ => ⌈x⌉) (u q)) :=
      unaryInternalP (fun x : ℝ => ⌈x⌉) hu
    obtain ⟨ul, hul⟩ := internalComp hl ⟨w, rfl⟩
    let P_prod : Probe := ⟨ProdObj Q2.obj E.Ω, testable_prod Q2.test E.test⟩
    have hv_w : IsInternal (A := Q2.obj) (B := I) (fun q => v (ieval w q)) :=
      internalComp hv ⟨w, rfl⟩
    have hv_prod : IsInternal (A := P_prod.obj) (B := I) (fun a => v (ieval w (left a))) :=
      internalComp (B := Q2.obj) hv_w (in_left (I := Q2.obj) (J := E.Ω))
    have hc_prod : IsInternal (A := P_prod.obj) (B := fixed ℝ)
        (fun a => hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a)))) :=
      internal_hintToReal (internalComp (B := Q2.obj) hceil (in_left (I := Q2.obj) (J := E.Ω)))
    have ha_pl : C.zoneSpace.plot (I := P_prod)
        (fun a => Law.code (((f (v (ieval w (left a)))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a))))) (right a)).zone) := by
      have h1 := (hf P_prod (fun a => v (ieval w (left a))) (fun a => right a)
        hv_prod (in_right (I := Q2.obj) (J := E.Ω))).1 P_prod (iid P_prod.obj)
        (fun a => hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a)))) hc_prod
      have heq : (fun a : P_prod => Law.code (((f (v (ieval w (left a)))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a))))) (right a)).zone) =
          fun a => Law.code ((f (v (ieval w (left (ieval (iid P_prod.obj) a)))) (right (ieval (iid P_prod.obj) a))).cut
            (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a))))).zone := by
        funext a
        have hcongr : ∀ a1 a2 : P_prod.obj, a1 = a2 →
            Law.code ((f (v (ieval w (left a1))) (right a1)).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a))))).zone =
            Law.code ((f (v (ieval w (left a2))) (right a2)).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u (left a))))).zone :=
          fun _ _ h => by subst h; rfl
        exact hcongr a (ieval (iid P_prod.obj) a) (idEval P_prod.obj a).symm
      change C.zoneSpace.plot (I := P_prod) _
      rw [heq]; exact h1
    have hR_cut_leg : C.zoneSpace.plot (I := Q2)
        (fun q => Law.code (g.showCut ((f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q)))) (l (ieval w q))).zone) := by
      have h1 := g.plot_param ul (fun q => (f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q)))) ha_pl
      have heq : (fun q => Law.code (g.showCut ((f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q)))) (l (ieval w q))).zone) =
          fun q => Law.code (g.showCut ((f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q)))) (ieval ul q)).zone := by
        funext q
        have hcongr : ∀ w1 w2 : D.Ω, w1 = w2 →
            Law.code (g.showCut ((f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q)))) w1).zone =
            Law.code (g.showCut ((f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q)))) w2).zone :=
          fun _ _ h => by subst h; rfl
        exact hcongr _ _ (congrFun hul q)
      rw [heq]; exact h1
    have htop_leg : C.zoneSpace.plot (I := Q2) (fun q => Law.code (⊤ : (D.V (l (ieval w q))).Sub).zone) := by
      have heq : (fun q => Law.code (⊤ : (D.V (l (ieval w q))).Sub).zone) =
          fun q => Law.code (D.V (ieval ul q)).num := by
        funext q
        have hcongr : ∀ w1 w2 : D.Ω, w1 = w2 → Law.code (D.V w1).num = Law.code (D.V w2).num :=
          fun _ _ h => by subst h; rfl
        exact hcongr _ _ (congrFun hul q)
      rw [heq]; exact D.legal_num Q2 ul
    have hbot_leg : C.zoneSpace.plot (I := Q2) (fun q => Law.code (⊥ : (D.V (l (ieval w q))).Sub).zone) := by
      have heq : (fun q => Law.code (⊥ : (D.V (l (ieval w q))).Sub).zone) =
          fun q => Law.code (D.V (ieval ul q)).den := by
        funext q
        have hcongr : ∀ w1 w2 : D.Ω, w1 = w2 → Law.code (D.V w1).den = Law.code (D.V w2).den :=
          fun _ _ h => by subst h; rfl
        exact hcongr _ _ (congrFun hul q)
      rw [heq]; exact D.legal_den Q2 ul
    obtain ⟨ple, hple⟩ := internal_int_le_P hceil (internalConst Q2.obj (B := fixed ℤ) (-R.r))
    obtain ⟨plt, hplt⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x < y)
      (internalConst Q2.obj (B := fixed ℤ) R.r) hceil
    have hplt_iff (q : Q2) : Truth (ieval plt q) ↔ R.r < hyMap (fun x : ℝ => ⌈x⌉) (u q) := by
      rw [← congrFun hplt q]
      obtain ⟨j, f1, f2, hf1, hf2⟩ := hy_pair_germ R.r (hyMap (fun x : ℝ => ⌈x⌉) (u q))
      rw [← hf1, ← hf2, hyMap₂_germ]
      have ht (p : Sample → Prop) : Truth (germ j p) ↔ ∀ᶠ k in Conjectures.Bsd.ShaAvArenaV2.NSA.base j, p k := by
        unfold Truth
        have h1 : (germEquiv Prop (germ j p)).val = (gc Prop True).val ↔ germ j p = germ j (fun _ => True) := by
          rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
          exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
            fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
        rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
      rw [ht]; exact (hyPred₂_iff (· < ·)).symm
    have h1 : C.zoneSpace.plot (I := Q2)
        (fun q => Law.code ((if R.r < hyMap (fun x : ℝ => ⌈x⌉) (u q) then (⊥ : D.Cut)
          else g.showCut ((f (v (ieval w q))).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (u q))))) (l (ieval w q))).zone) :=
      C.zoneSpace.patch plt hbot_leg hR_cut_leg
        (fun q hq => by split_ifs with h <;> first | rfl | exact absurd ((hplt_iff q).mp hq) h)
        (fun q hq => by split_ifs with h <;> first | rfl | exact absurd ((hplt_iff q).mpr h) hq)
    have h2 : C.zoneSpace.plot (I := Q2)
        (fun q => Law.code ((g.click R (f (v (ieval w q))) (hyMap (fun x : ℝ => ⌈x⌉) (u q))) (l (ieval w q))).zone) :=
      C.zoneSpace.patch ple htop_leg h1
        (fun q hq => by unfold ProjGlass.click; split_ifs with h <;> first | rfl | exact absurd ((hple q).mp hq) h)
        (fun q hq => by unfold ProjGlass.click; split_ifs with h <;> first | rfl | exact absurd ((hple q).mpr h) hq)
    exact h2
  · have hz := g.zbox R (f (v q)) (l q)
    constructor
    · intro x y h
      by_cases a : hintToReal R.r < x
      · rw [hz.within.high a]; exact bot_le
      by_cases b : x ≤ -hintToReal R.r
      · have hy_top : (g.emit R (f (v q)) (l q)).cut y = ⊤ :=
          hz.within.low (by rw [hintToReal_neg]; exact h _ hbot b)
        rw [hy_top]; exact le_top
      rw [← hz.integral x]
      exact (g.emit R (f (v q)) (l q)).antitone (h _ (hins x (le_of_not_ge b) (le_of_not_gt a)) (le_ceilR x))
    · intro x h; exact hz.within.low (by rw [hintToReal_neg]; exact h _ hbot)
    · intro x h; exact hz.within.high (h _ htop)

/-- Glass move. -/
theorem flash {D : Lab C} {d : Deck E} {r : Hy ℤ} (box : d.Box r)
    (n : 0 ≤ r) (m : polish.Mod (hintToReal r)) (g : ProjGlass E D (peak G)) :
    ∃ e : Deck D, d.Wed (glassCable g.toGlass) e ∧ e.Box r ∧ d.Expense e 1 := by
  have hgr : W1.Grow (peak G).val (hintToReal r) 1 := by
    have hp_mod : G.Mod polish.v := polish_mod_deep G
    have h1 : W1.Grow (peak G).val polish.v 1 := by
      have hlt : |polish.v - (peak G).val| < 1 := by
        have h0 := ScaleExt.tiny_iff.mp (res_approx hp_mod) 0; simpa only [pow_zero, inv_one] using h0
      have hle : |polish.v| ≤ |(peak G).val| + 1 := by
        have h := abs_sub_abs_le_abs_sub polish.v (peak G).val; linarith
      refine ⟨2, ?_⟩
      rw [abs_one, mul_one]
      have hm2 : (2 : Hy ℝ) ≤ max 2 |(peak G).val| := le_max_left _ _
      have hma : |(peak G).val| ≤ max 2 |(peak G).val| := le_max_right _ _
      nlinarith
    exact grow_changeBase h1 m
  let R : Reel (peak G) := ⟨r, n, hgr⟩
  obtain ⟨e, eq, w⟩ := send (c := glassCable g.toGlass) (Y := fun t => g.emit R (d.tok t))
    (projGlass_emit_legal g R d.legal) (fun t => g.wire R (box t))
  refine ⟨e, w, fun t => ?_, w.expense ?_⟩
  · rw [eq]; exact g.zbox R _
  · intro t u
    rw [Ray.d2_formula, Ray.d2_formula, one_mul]
    have he1 := glass_energy g.toGlass (w t)
    have he2 := glass_energy g.toGlass (w u)
    have hp := glass_pair g.toGlass (w t) (w u)
    have hdiff : ((e.tok t).energy + (e.tok u).energy - 2 * (e.tok t).pair (e.tok u)).val -
        ((d.tok t).energy + (d.tok u).energy - 2 * (d.tok t).pair (d.tok u)).val =
        (((e.tok t).energy.val - (d.tok t).energy.val) + ((e.tok u).energy.val - (d.tok u).energy.val)) +
        (-2) * (((e.tok t).pair (e.tok u)).val - ((d.tok t).pair (d.tok u)).val) := by
      change ((e.tok t).energy.val + (e.tok u).energy.val - 2 * ((e.tok t).pair (e.tok u)).val) -
        ((d.tok t).energy.val + (d.tok u).energy.val - 2 * ((d.tok t).pair (d.tok u)).val) = _
      ring
    have hm : W1.Much (peak G).val
        (((e.tok t).energy + (e.tok u).energy - 2 * (e.tok t).pair (e.tok u)).val -
          ((d.tok t).energy + (d.tok u).energy - 2 * (d.tok t).pair (d.tok u)).val) 1 := by
      rw [hdiff]
      exact much_add (much_add he1 he2) (by
        rw [mul_comm (-2)]
        exact much_mul_grow hp (by
          refine ⟨1, ?_⟩; rw [pow_one, abs_one, mul_one, abs_neg, abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2)]
          exact le_max_left _ _))
    exact almostLE_of_almostEq_B hm

section SliceMove
variable {d : Deck E} {R R' : E.Ray} {i j : Hy ℤ} (s : Slice d.bay R R' i j)

/-- Joint legality of `s.tray.see (f a)` for any legal ray family `f`. -/
theorem tray_see_legal {I : Obj.{0}} {f : I → E.Ray} (hf : LegalRayFam f) :
    LegalRayFam (I := I) (fun a => s.tray.see (f a)) := by
  intro Q v l hv hl
  obtain ⟨hpl, sg, hsg_int, hsg_gr⟩ := hf Q v l hv hl
  obtain ⟨ul, hul⟩ := hl
  refine ⟨fun P w t ht => ?_, sg, hsg_int, fun q => ?_⟩
  · obtain ⟨wArr, hwArr⟩ := internalComp ⟨ul, rfl⟩ ⟨w, rfl⟩
    have hlw (p : P) : l (ieval w p) = ieval wArr p := by
      rw [← congrFun hwArr p, ← congrFun hul (ieval w p)]
    have hwire : Plot (I := P) (fun p => (E.V (l (ieval w p))).wire) := by
      have heq : (fun p => (E.V (l (ieval w p))).wire) = fun p => (E.V (ieval wArr p)).wire :=
        funext fun p => congrArg HXSysGlobal.Obj.wire (congrArg E.V (hlw p))
      rw [heq]; exact E.legal_wire P wArr
    have hX := hpl P w t ht
    have hhi : C.zoneSpace.plot (I := P) (fun p => Law.code (s.tray.box (l (ieval w p))).hi.zone) := by
      have heq : (fun p => Law.code (s.tray.box (l (ieval w p))).hi.zone) =
          fun p => Law.code (s.tray.box (ieval wArr p)).hi.zone := by
        funext p
        have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
            Law.code (s.tray.box w1).hi.zone = Law.code (s.tray.box w2).hi.zone := fun _ _ h => by subst h; rfl
        exact hcongr _ _ (hlw p)
      rw [heq]; exact s.tray.legal_hi P wArr
    have hlo : C.zoneSpace.plot (I := P) (fun p => Law.code (s.tray.box (l (ieval w p))).lo.zone) := by
      have heq : (fun p => Law.code (s.tray.box (l (ieval w p))).lo.zone) =
          fun p => Law.code (s.tray.box (ieval wArr p)).lo.zone := by
        funext p
        have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
            Law.code (s.tray.box w1).lo.zone = Law.code (s.tray.box w2).lo.zone := fun _ _ h => by subst h; rfl
        exact hcongr _ _ (hlw p)
      rw [heq]; exact s.tray.legal_lo P wArr
    have hprod := EnginePlot.Coherent.legal_prod hwire hwire
    have hfst := EnginePlot.Coherent.legal_fst hwire hwire
    have hsnd := EnginePlot.Coherent.legal_snd hwire hwire
    have hsub := EnginePlot.Coherent.legal_hsub hprod hwire hfst hsnd
    have hadd := EnginePlot.Coherent.legal_hadd hprod hwire hfst hsnd
    have hp1 := C.legal_prodZone _ _ _ _ hwire hwire hX hhi
    have hc1 := C.legal_cutZone _ _ _ _ hprod hwire hp1 hsub
    have hinf := C.legal_imageZone _ _ _ _ hprod hwire hc1 hfst
    have hp2 := C.legal_prodZone _ _ _ _ hwire hwire hinf hlo
    exact C.legal_imageZone _ _ _ _ hprod hwire hp2 hadd
  · exact ⟨fun h => SectorOps.down_mono (s.tray.box (l q)) ((hsg_gr q).le h),
      fun h => by
        change SectorOps.down (s.tray.box (l q)) ((f (v q) (l q)).cut _) = ⊤
        rw [(hsg_gr q).full h]
        apply SectorOps.up_injective (s.tray.box (l q))
        rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (s.tray.box (l q)).le]; rfl,
      fun h => by
        change SectorOps.down (s.tray.box (l q)) ((f (v q) (l q)).cut _) = ⊥
        rw [(hsg_gr q).empty h]
        apply SectorOps.up_injective (s.tray.box (l q))
        rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl⟩

/-- Slice move. -/
def slice : Deck s.tray.lab where
  bay := s.cable.bay d.bay
  tok t := s.tray.see (d.tok t)
  legal := tray_see_legal s d.legal
  wave _ _ := (s.twin (d.wave _ _)).out

theorem slice_wed : d.Wed s.cable (slice s) := fun t => Slice.linked s (d.duo t)

theorem slice_expense : d.Expense (slice s) s.tray.share⁻¹.val := by
  apply (slice_wed s).expense
  intro t u; dsimp only [slice]
  exact s.d2 (d.duo t) (d.duo u)

end SliceMove

/-- Slice and dither; mirrors for permutations preserving slicing variable. -/
theorem dance {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {d : Deck (room Ω pos)} (p : d.Plays) (box : d.Box pathRad)
    {R R' : (room Ω pos).Ray} {i j : Hy ℤ} (s : Slice d.bay R R' i j)
    {t : Tilt G} [Testable (t.Hand Ω)]
    (P : Projector (peak G) s.tray t) :
    ∃ e : Deck P.lab, (slice s).Expense e 1 ∧ e.Box pathRad ∧ e.Plays ∧
      ∀ g : HPerm Ω, Ray.Near (peak G) (R.pull g) R → d.Mirror e g (everyPerm t.Col g) := by
  have b : (slice s).Box pathRad := fun _ => tray_zbox s.tray (box _)
  have hpr_nn : 0 ≤ pathRad := nat_z_nn _
  have hpr_mod : polish.Mod (hintToReal pathRad) := by
    unfold pathRad; rw [nat_z_real]; exact q_mod_of_le (hj := by omega) (by omega)
  obtain ⟨e, w, eb, ex⟩ := flash b hpr_nn hpr_mod P.glass
  refine ⟨e, ex, eb, w.plays ((slice_wed s).plays p), fun g h a b' k => ?_⟩
  exact P.follow (w a) (w b') (s.follows h (d.duo a).fst (d.duo b').fst k)

end PlayDanceSec
end PlayDeck.Deck
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

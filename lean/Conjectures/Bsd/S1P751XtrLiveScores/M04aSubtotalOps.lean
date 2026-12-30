import Conjectures.Bsd.S1P751XtrLiveScores.M03dFrameCore
import Conjectures.Bsd.S1P751XtrLiveScores.M04DpCore

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   General Knobs.subtotal calculus (masked closure, singleton reduction, disjoint additivity,
   and Fubini fiber reindexing) in pure HXSysGlobal + EngineHxLaws. -/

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
open SubOps HomOps PiOps SectorOps
open scoped Classical

namespace SubtotalOps

theorem truth_germ (j : Stage) (f : Sample → Prop) :
    Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
  unfold Truth
  have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔
      germ j f = germ j (fun _ => True) := by
    rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
    refine ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
      fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
  rw [h1, germ_eq]
  exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩

theorem base_reidx {j : Stage} (r : Reidx j) {p : Sample → Prop} :
    (∀ᶠ i in base r.stage, p (r i)) ↔ ∀ᶠ i in base j, p i := by
  rw [← truth_germ, ← truth_germ]
  exact iff_of_eq (congrArg Truth (congrArg (germEquiv Prop).symm (g_reidx r p)))

section Core
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]

def ipredAnd {I : Obj.{0}} (p q : IPred I) : IPred I :=
  (ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∧ b) ⟨p, rfl⟩ ⟨q, rfl⟩).choose

theorem truth_ipredAnd {I : Obj.{0}} (p q : IPred I) (i : I) :
    Truth (ieval (ipredAnd p q) i) ↔ Truth (ieval p i) ∧ Truth (ieval q i) := by
  have h := (ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∧ b) ⟨p, rfl⟩ ⟨q, rfl⟩).choose_spec
  have heq : ieval (ipredAnd p q) i = hyMap₂ (· ∧ ·) (ieval p i) (ieval q i) := (congrFun h i).symm
  rw [heq]
  obtain ⟨j, fp, fq, hp, hq⟩ := hy_pair_germ (ieval p i) (ieval q i)
  rw [← hp, ← hq, hyMap₂_germ, truth_germ, truth_germ, truth_germ]
  exact ⟨fun h1 => ⟨h1.mono fun _ hk => hk.1, h1.mono fun _ hk => hk.2⟩, fun ⟨h1, h2⟩ => h1.and h2⟩

def ipredOr {I : Obj.{0}} (p q : IPred I) : IPred I :=
  (ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∨ b) ⟨p, rfl⟩ ⟨q, rfl⟩).choose

theorem truth_ipredOr {I : Obj.{0}} (p q : IPred I) (i : I) :
    Truth (ieval (ipredOr p q) i) ↔ Truth (ieval p i) ∨ Truth (ieval q i) := by
  have h := (ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∨ b) ⟨p, rfl⟩ ⟨q, rfl⟩).choose_spec
  have heq : ieval (ipredOr p q) i = hyMap₂ (· ∨ ·) (ieval p i) (ieval q i) := (congrFun h i).symm
  rw [heq]
  obtain ⟨j, fp, fq, hp, hq⟩ := hy_pair_germ (ieval p i) (ieval q i)
  rw [← hp, ← hq, hyMap₂_germ, truth_germ, truth_germ, truth_germ]
  exact ⟨fun h1 => (Ultrafilter.eventually_or (f := uf.map (trim j))).mp h1,
    fun h1 => h1.elim (fun a => a.mono fun _ => Or.inl) (fun b => b.mono fun _ => Or.inr)⟩

/-- Singleton reduction: if `p` holds exclusively at `i0`, then `Knobs.subtotal A p = Knobs.eval _ i0`. -/
theorem subtotal_singleton {I : Obj.{0}} (sm : G.Small I) (A : κ.Wire) (p : IPred I) (i0 : I)
    (hp : ∀ i, Truth (ieval p i) ↔ i = i0) :
    Knobs.subtotal A p = Knobs.eval (fun _ : I => A) i0 := by
  letI : κ.Ar I := κ.arity sm
  have hpeq : p = Knobs.plusIPred i0 (Knobs.emptyIPred I) := by
    apply ipred_ext; intro i
    rw [hp i, truth_plusIPred, eq_false (truth_emptyIPred i), or_false]
  rw [hpeq, κ.coherent.subtotal_plus A (truth_emptyIPred i0), κ.coherent.subtotal_empty, add_zero]

/-- Internal enumeration of any nonempty small `I` by `HFin (hcard I)` with initial-segment `IPred`s. -/
theorem exists_enum_segments {I : Obj.{0}} (sm : G.Small I) [ne : Nonempty I] :
    ∃ (e : Arr (HFin (hcard I)) I) (seg : Arr (HFin (hcard I + 1)) (IPred I)),
      Function.Bijective (ieval e) ∧
      (∀ z : HFin (hcard I + 1), hval z = 0 → ieval seg z = Knobs.emptyIPred I) ∧
      (∀ z : HFin (hcard I + 1), hval z = hcard I → ieval seg z = Knobs.fullIPred I) ∧
      (∀ (k : HFin (hcard I)) (z0 z1 : HFin (hcard I + 1)),
        hval z0 = hval k → hval z1 = hval k + 1 →
        ¬ Truth (ieval (ieval seg z0) (ieval e k)) ∧
        ieval seg z1 = Knobs.plusIPred (ieval e k) (ieval seg z0)) := by
  let n := hcard I
  obtain ⟨j0, α, hI0⟩ := obj_single_tok I
  obtain ⟨i0⟩ := ne
  obtain ⟨r0, i0s, _⟩ := exists_pay ((tok_payload i0).trans hI0)
  let j := r0.stage
  let αj := fun s => α (r0 s)
  let hI := atStage hI0 r0
  have hfin : ∀ᶠ s in base j, Finite (αj s) := (finiteAt hI).mp sm.1
  have hn : n = germ j (fun s => max (Nat.card (αj s)) 1) := by
    dsimp only [n]
    rw [cardAt hI]
    exact germ_eq.mpr (hfin.mono fun s hs =>
      (Nat.max_eq_left (Nat.card_pos_iff.mpr ⟨⟨i0s s⟩, hs⟩)).symm)
  have hn1 : n + 1 = germ j (fun s => max (Nat.card (αj s)) 1 + 1) := by
    rw [hn, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (fun x y : ℕ => x + y) _ _ = _
    rw [hyMap₂_germ]
  let bij : ∀ s, Fin (max (Nat.card (αj s)) 1) → αj s := fun s =>
    if h : Finite (αj s) then
      letI := Fintype.ofFinite (αj s)
      have hc : max (Nat.card (αj s)) 1 = Nat.card (αj s) :=
        Nat.max_eq_left (Nat.card_pos_iff.mpr ⟨⟨i0s s⟩, h⟩)
      fun i => (Fintype.equivFin (αj s)).symm (i.cast (hc.trans Nat.card_eq_fintype_card))
    else fun _ => i0s s
  let invBij : ∀ s, αj s → ℕ := fun s a =>
    if h : Finite (αj s) then
      letI := Fintype.ofFinite (αj s)
      (Fintype.equivFin (αj s) a).val
    else 0
  let e : Arr (HFin n) I := pack (arrTok (fin_token hn) hI) bij
  let seg : Arr (HFin (n + 1)) (IPred I) :=
    pack (arrTok (fin_token hn1) (arrTok hI (fixedTok Prop j)))
      (fun s (m : Fin (max (Nat.card (αj s)) 1 + 1)) a => invBij s a < m.val)
  have he_pay : payload e = pay j bij := payPack _ _
  have hseg_pay : payload seg =
      pay j (fun s (m : Fin (max (Nat.card (αj s)) 1 + 1)) a => invBij s a < m.val) := payPack _ _
  have hbij_ev : ∀ᶠ s in base j, Function.Bijective (bij s) := by
    filter_upwards [hfin] with s hs
    dsimp only [bij]; rw [dite_eq_left hs]
    letI := Fintype.ofFinite (αj s)
    have hc : max (Nat.card (αj s)) 1 = Nat.card (αj s) :=
      Nat.max_eq_left (Nat.card_pos_iff.mpr ⟨⟨i0s s⟩, hs⟩)
    exact ((Fintype.equivFin (αj s)).symm.bijective).comp
      (Fin.castOrderIso (hc.trans Nat.card_eq_fintype_card)).bijective
  refine ⟨e, seg, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b hab
      obtain ⟨r1, as0, ha0⟩ := exists_pay ((tok_payload a).trans (fin_token hn))
      obtain ⟨r2, bs, hb0⟩ := exists_pay ((tok_payload b).trans (atStage (fin_token hn) r1))
      let r := r1.comp r2; let as := fun s => as0 (r2 s)
      have ha : payload a = pay r.stage as := payAt ha0.symm r2
      have hb : payload b = pay r.stage bs := hb0.symm
      have hea := evalPay (atStage hI r) (payAt he_pay r) ha
      have heb := evalPay (atStage hI r) (payAt he_pay r) hb
      have heq := pay_eq.mp (hea.symm.trans ((congrArg payload hab).trans heb))
      apply payload_inj; rw [ha, hb]
      exact pay_eq.mpr (((base_reidx r).mpr hbij_ev).and heq |>.mono fun _ ⟨h1, h2⟩ => h1.1 h2)
    · intro x
      obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload x).trans hI)
      let invs : ∀ s, Fin (max (Nat.card (αj (r s))) 1) := fun s =>
        if h : Function.Bijective (bij (r s)) then (Equiv.ofBijective _ h).symm (xs s)
        else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
      let invPack : HFin n := pack (atStage (fin_token hn) r) invs
      have hinv_pay : payload invPack = pay r.stage invs := payPack _ _
      refine ⟨invPack, ?_⟩
      apply payload_inj
      rw [evalPay (atStage hI r) (payAt he_pay r) hinv_pay, hx.symm]
      apply pay_eq.mpr
      filter_upwards [(base_reidx r).mpr hbij_ev] with s hs
      dsimp only [invs]; rw [dite_eq_left hs]
      exact (Equiv.ofBijective _ hs).apply_symm_apply (xs s)
  · intro z hz
    apply ipred_ext; intro i
    rw [eq_false (truth_emptyIPred i), iff_false]
    obtain ⟨r1, zs0, hzs0⟩ := exists_pay ((tok_payload z).trans (fin_token hn1))
    obtain ⟨r2, is, his0⟩ := exists_pay ((tok_payload i).trans (atStage hI r1))
    let r := r1.comp r2; let zs := fun s => zs0 (r2 s)
    have hzs : payload z = pay r.stage zs := payAt hzs0.symm r2
    have his : payload i = pay r.stage is := his0.symm
    have hz0 : ∀ᶠ s in base r.stage, (zs s).val = 0 := by
      rw [valPay (reindexNat hn1 r) hzs, show (0 : Hy ℕ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm] at hz
      exact germ_eq.mp hz
    have he1 := evalPay (arrTok (atStage hI r) (fixedTok Prop r.stage)) (payAt hseg_pay r) hzs
    have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 his)
    rw [he2, truth_germ]
    intro hlt
    have hbot : ∀ᶠ s in base r.stage, False := (hz0.and hlt).mono fun s ⟨h1, h2⟩ => by omega
    exact (Eventually.exists hbot).choose_spec
  · intro z hz
    apply ipred_ext; intro i
    rw [eq_true (truth_fullIPred i), iff_true]
    obtain ⟨r1, zs0, hzs0⟩ := exists_pay ((tok_payload z).trans (fin_token hn1))
    obtain ⟨r2, is, his0⟩ := exists_pay ((tok_payload i).trans (atStage hI r1))
    let r := r1.comp r2; let zs := fun s => zs0 (r2 s)
    have hzs : payload z = pay r.stage zs := payAt hzs0.symm r2
    have his : payload i = pay r.stage is := his0.symm
    have hzn : ∀ᶠ s in base r.stage, (zs s).val = max (Nat.card (αj (r s))) 1 := by
      change hval z = n at hz
      rw [valPay (reindexNat hn1 r) hzs, reindexNat hn r] at hz
      exact germ_eq.mp hz
    have he1 := evalPay (arrTok (atStage hI r) (fixedTok Prop r.stage)) (payAt hseg_pay r) hzs
    have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 his)
    rw [he2, truth_germ]
    filter_upwards [(base_reidx r).mpr hfin, hzn] with s hfs hzs_eq
    dsimp only [invBij]; rw [dite_eq_left hfs, hzs_eq]
    letI := Fintype.ofFinite (αj (r s))
    have hlt : (Fintype.equivFin (αj (r s)) (is s)).val < Nat.card (αj (r s)) := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.equivFin (αj (r s)) (is s)).isLt
    exact lt_of_lt_of_le hlt (Nat.le_max_left _ _)
  · intro k z0 z1 hz0 hz1
    obtain ⟨r1, ks0, hks0⟩ := exists_pay ((tok_payload k).trans (fin_token hn))
    obtain ⟨r2, z0s0, hz0s0⟩ := exists_pay ((tok_payload z0).trans (atStage (fin_token hn1) r1))
    obtain ⟨r3, z1s, hz1s0⟩ := exists_pay ((tok_payload z1).trans (atStage (atStage (fin_token hn1) r1) r2))
    let r := (r1.comp r2).comp r3
    let ks := fun s => ks0 (r2 (r3 s))
    let z0s := fun s => z0s0 (r3 s)
    have hks : payload k = pay r.stage ks := payAt (payAt hks0.symm r2) r3
    have hz0s : payload z0 = pay r.stage z0s := payAt hz0s0.symm r3
    have hz1s : payload z1 = pay r.stage z1s := hz1s0.symm
    have heq0 : ∀ᶠ s in base r.stage, (z0s s).val = (ks s).val := by
      rw [valPay (reindexNat hn1 r) hz0s, valPay (reindexNat hn r) hks] at hz0
      exact germ_eq.mp hz0
    have heq1 : ∀ᶠ s in base r.stage, (z1s s).val = (ks s).val + 1 := by
      rw [valPay (reindexNat hn1 r) hz1s, valPay (reindexNat hn r) hks,
        show (1 : Hy ℕ) = germ r.stage (fun _ => 1) from (germ_const _ _).symm] at hz1
      change germ r.stage (fun s => (z1s s).val) = hyMap₂ (fun x y : ℕ => x + y) _ _ at hz1
      rw [hyMap₂_germ] at hz1
      exact germ_eq.mp hz1
    constructor
    · intro htr
      have hek := evalPay (atStage hI r) (payAt he_pay r) hks
      have hs0 := evalPay (arrTok (atStage hI r) (fixedTok Prop r.stage)) (payAt hseg_pay r) hz0s
      have hev := fixedPay (evalPay (fixedTok Prop r.stage) hs0 hek)
      rw [hev, truth_germ] at htr
      have hbot : ∀ᶠ s in base r.stage, False :=
        (((base_reidx r).mpr hfin).and (heq0.and htr)).mono fun s ⟨hfs, h0, hlt⟩ => by
          dsimp only [invBij, bij] at hlt
          rw [dite_eq_left hfs, dite_eq_left hfs] at hlt
          letI := Fintype.ofFinite (αj (r s))
          simp only [Equiv.apply_symm_apply] at hlt
          dsimp only [Fin.cast] at hlt
          omega
      exact (Eventually.exists hbot).choose_spec
    · apply ipred_ext; intro i
      rw [truth_plusIPred]
      obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI r))
      let qr := r.comp q
      have hs0 := evalPay (arrTok (atStage hI qr) (fixedTok Prop qr.stage))
        (payAt hseg_pay qr) (payAt hz0s q)
      have hs1 := evalPay (arrTok (atStage hI qr) (fixedTok Prop qr.stage))
        (payAt hseg_pay qr) (payAt hz1s q)
      have hv0 := fixedPay (evalPay (fixedTok Prop qr.stage) hs0 his.symm)
      have hv1 := fixedPay (evalPay (fixedTok Prop qr.stage) hs1 his.symm)
      have hek := evalPay (atStage hI qr) (payAt he_pay qr) (payAt hks q)
      rw [hv0, hv1, truth_germ, truth_germ]
      have hi_eq : i = ieval e k ↔ ∀ᶠ s in base qr.stage, is s = bij (qr s) (ks (q s)) := by
        constructor
        · intro h; exact pay_eq.mp (his.trans ((congrArg payload h).trans hek))
        · intro h; apply payload_inj; rw [his.symm, hek]; exact pay_eq.mpr h
      rw [hi_eq]
      have hiff : ∀ᶠ s in base qr.stage,
          (invBij (qr s) (is s) < (z1s (q s)).val) ↔
          (is s = bij (qr s) (ks (q s)) ∨ invBij (qr s) (is s) < (z0s (q s)).val) := by
        filter_upwards [(base_reidx qr).mpr hfin, (base_reidx q).mpr heq0, (base_reidx q).mpr heq1] with s hfs h0 h1
        dsimp only [invBij, bij]; rw [dite_eq_left hfs, dite_eq_left hfs, h0, h1]
        letI := Fintype.ofFinite (αj (qr s))
        have hbij_iff : is s = (Fintype.equivFin (αj (qr s))).symm
            ((ks (q s)).cast ((Nat.max_eq_left (Nat.card_pos_iff.mpr ⟨⟨i0s (qr s)⟩, hfs⟩)).trans Nat.card_eq_fintype_card)) ↔
            (Fintype.equivFin (αj (qr s)) (is s)).val = (ks (q s)).val := by
          constructor
          · intro he; rw [he, Equiv.apply_symm_apply]; rfl
          · intro hv
            apply (Fintype.equivFin (αj (qr s))).injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hv
        rw [hbij_iff]
        omega
      constructor
      · intro h
        exact (Ultrafilter.eventually_or (f := uf.map (trim qr.stage))).mp
          ((hiff.and h).mono fun _ ⟨h1, h2⟩ => h1.mp h2)
      · intro h
        rcases h with h1 | h2
        · exact (hiff.and h1).mono fun _ ⟨a, b⟩ => a.mpr (Or.inl b)
        · exact (hiff.and h2).mono fun _ ⟨a, b⟩ => a.mpr (Or.inr b)

/-- Masked subtotal closure: if `U i ≤ W` for every `i` with `p i`, then
    `C.imageZone (C.piZone sm U) (Knobs.subtotal A p) ≤ W`. -/
theorem zone_image_subtotal_mask_le {I : Obj.{0}} (sm : G.Small I) {A : κ.Wire}
    {U : I → C.Zone A} (hU : LegalFam U) (p : IPred I) (W : C.Zone A)
    (hUW : ∀ i, Truth (ieval p i) → U i ≤ W) :
    C.imageZone (C.piZone sm U) (Knobs.subtotal A p) ≤ W := by
  letI : κ.Ar I := κ.arity sm
  by_cases hne : Nonempty I
  · obtain ⟨e, seg, _, h0, hn, hstep⟩ := exists_enum_segments sm
    let n := hcard I
    have mn : G.Mod (hnatToReal n) := sm.2
    let piU : C.Zone (Knobs.pi (fun _ : I => A)) := C.piZone sm U
    let f : HFin (n + 1) → G.R := fun z =>
      C.length (C.zoneSup (C.imageZone piU (Knobs.subtotal A (ipredAnd p (ieval seg z)))) W) -
      C.length W
    have hf_app : ∃ u : Arr (HFin (n + 1)) (fixed ℝ), Approx f u := by
      have hpred : IsInternal (A := HFin (n + 1)) (B := IPred I) (fun z => ipredAnd p (ieval seg z)) := by
        obtain ⟨j, α, hI⟩ := obj_single_tok I
        obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload p).trans (arrTok hI (fixedTok Prop j)))
        have hn1 : n + 1 = germ (obj_single_tok (HFin (n + 1))).choose (fun _ => 0) ∨ True := Or.inr trivial
        obtain ⟨j2, β, hN1⟩ := obj_single_tok (HFin (n + 1))
        let jm := r1.stage.joint j2
        let q1 := Reidx.grow (Stage.le_joint_left r1.stage j2)
        let q2 := Reidx.grow (Stage.le_joint_right r1.stage j2)
        have hIm := atStage (atStage hI r1) q1
        have hN1m := atStage hN1 q2
        obtain ⟨r3, segs, hsegs⟩ := exists_pay ((tok_payload seg).trans
          (arrTok hN1m (arrTok hIm (fixedTok Prop jm))))
        let hN := atStage hN1m r3
        let hI' := atStage hIm r3
        let ps' := fun s a => ps (q1 (r3 s)) a
        let arr : Arr (HFin (n + 1)) (IPred I) :=
          pack (arrTok hN (arrTok hI' (fixedTok Prop r3.stage)))
            (fun s z a => ps' s a ∧ segs s z a)
        have harr_pay : payload arr = pay r3.stage (fun s z a => ps' s a ∧ segs s z a) := payPack _ _
        refine ⟨arr, funext fun z => ?_⟩
        apply ipred_ext; intro i
        rw [truth_ipredAnd]
        obtain ⟨q1', zs0, hzs0⟩ := exists_pay ((tok_payload z).trans hN)
        obtain ⟨q2', is, his0⟩ := exists_pay ((tok_payload i).trans (atStage hI' q1'))
        let q := q1'.comp q2'; let zs := fun s => zs0 (q2' s)
        have hzs : payload z = pay q.stage zs := payAt hzs0.symm q2'
        have his : payload i = pay q.stage is := his0.symm
        have he1 := evalPay (arrTok (atStage hI' q) (fixedTok Prop q.stage)) (payAt harr_pay q) hzs
        have he2 := fixedPay (evalPay (fixedTok Prop q.stage) he1 his)
        have hp_ev := fixedPay (evalPay (fixedTok Prop q.stage) (payAt (payAt (payAt hps.symm q1) r3) q) his)
        have hseg1 := evalPay (arrTok (atStage hI' q) (fixedTok Prop q.stage)) (payAt hsegs.symm q) hzs
        have hseg2 := fixedPay (evalPay (fixedTok Prop q.stage) hseg1 his)
        rw [he2, hp_ev, hseg2, truth_germ, truth_germ, truth_germ]
        exact ⟨fun ⟨a, b⟩ => a.and b, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
      have smN1 : G.Small (HFin (n + 1)) :=
        ⟨(finite_fin (n + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mn (mod_one G)⟩
      let Q : Probe := ⟨HFin (n + 1), small_testable smN1⟩
      have hbu : EnginePlot.BoxedU (P := Q) (I := fun _ => IPred I) (fun q : Q => ipredAnd p (ieval seg q)) :=
        boxedU_of_internal hpred
      have hsub : κ.arrSpace.plot (I := Q) (fun q : Q => Law.code (Knobs.subtotal A (ipredAnd p (ieval seg q)))) :=
        EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => I)
          (indexPlot_const Q I) (fun _ => κ.arity sm) (κ.allWire.legal_all A Q) hbu
      have him := C.legal_imageZone (P := Q) (fun _ : Q => Knobs.pi (fun _ : I => A)) (fun _ : Q => A)
        (fun _ : Q => piU) (fun q : Q => Knobs.subtotal A (ipredAnd p (ieval seg q)))
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        ((C.zoneAll _).legal_all piU Q) hsub
      have hprod := C.legal_prodZone (P := Q) (fun _ : Q => A) (fun _ : Q => A) _ (fun _ : Q => W)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all W Q)
      have hsup := C.legal_imageZone (P := Q) (fun _ : Q => Knobs.prod A A) (fun _ : Q => A) _ (fun _ : Q => Knobs.add A)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod ((κ.allArr _ _).legal_all _ Q)
      obtain ⟨a, ha⟩ := C.legal_length (P := Q) (fun _ : Q => A) _ (κ.allWire.legal_all _ Q) hsup
      exact approx_sub ⟨a, ha⟩ (approx_const (HFin (n + 1)) (C.length W))
    -- Prove every step `f (z1) - f (z0) = 0`!
    have hstep_zero : ∀ (k : HFin n) (z0 z1 : HFin (n + 1)),
        hval z0 = hval k → hval z1 = hval k + 1 → f z1 = f z0 := by
      intro k z0 z1 hz0 hz1
      obtain ⟨hnot, hplus⟩ := hstep k z0 z1 hz0 hz1
      have hsup_eq : C.zoneSup (C.imageZone piU (Knobs.subtotal A (ipredAnd p (ieval seg z1)))) W =
          C.zoneSup (C.imageZone piU (Knobs.subtotal A (ipredAnd p (ieval seg z0)))) W := by
        by_cases hpk : Truth (ieval p (ieval e k))
        · have hpeq : ipredAnd p (ieval seg z1) =
              Knobs.plusIPred (ieval e k) (ipredAnd p (ieval seg z0)) := by
            apply ipred_ext; intro i
            rw [truth_ipredAnd, hplus, truth_plusIPred, truth_plusIPred, truth_ipredAnd]
            constructor
            · rintro ⟨hp, rfl | hs⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hp, hs⟩
            · rintro (rfl | ⟨hp, hs⟩)
              · exact ⟨hpk, Or.inl rfl⟩
              · exact ⟨hp, Or.inr hs⟩
          have hnot' : ¬ Truth (ieval (ipredAnd p (ieval seg z0)) (ieval e k)) := by
            rw [truth_ipredAnd]; exact fun h => hnot h.2
          have hsub_eq := κ.coherent.subtotal_plus A hnot'
          rw [← hpeq] at hsub_eq
          apply C.ext; ext y
          rw [C.repr_zoneSup, C.repr_zoneSup]
          have hWA : LegalFam (fun _ : I => A) := fun Q _ => κ.allWire.legal_all A Q
          constructor
          · rintro ⟨a, ha, w, hw, rfl⟩
            obtain ⟨x, hx, rfl⟩ := (C.repr_image piU _ a).mp ha
            rw [hsub_eq, C.act_add_map]
            have hx_eval : C.act (Knobs.eval (fun _ : I => A) (ieval e k)) x ∈ C.repr ⊤ W :=
              hUW (ieval e k) hpk ⊤ (((C.repr_pi (s := ⊤) sm sm hWA hU x).mp hx) (ieval e k))
            exact ⟨C.act (Knobs.subtotal A (ipredAnd p (ieval seg z0))) x,
              (C.repr_image piU _ _).mpr ⟨x, hx, rfl⟩,
              C.act (Knobs.eval (fun _ : I => A) (ieval e k)) x + w,
              (C.repr ⊤ W).add_mem hx_eval hw, by abel⟩
          · rintro ⟨a, ha, w, hw, rfl⟩
            obtain ⟨x, hx, rfl⟩ := (C.repr_image piU _ a).mp ha
            have hx_eval : C.act (Knobs.eval (fun _ : I => A) (ieval e k)) x ∈ C.repr ⊤ W :=
              hUW (ieval e k) hpk ⊤ (((C.repr_pi (s := ⊤) sm sm hWA hU x).mp hx) (ieval e k))
            refine ⟨C.act (Knobs.subtotal A (ipredAnd p (ieval seg z1))) x,
              (C.repr_image piU _ _).mpr ⟨x, hx, rfl⟩,
              w - C.act (Knobs.eval (fun _ : I => A) (ieval e k)) x,
              (C.repr ⊤ W).sub_mem hw hx_eval, ?_⟩
            rw [hsub_eq, C.act_add_map]; abel
        · have hpeq : ipredAnd p (ieval seg z1) = ipredAnd p (ieval seg z0) := by
            apply ipred_ext; intro i
            rw [truth_ipredAnd, truth_ipredAnd, hplus, truth_plusIPred]
            exact ⟨fun ⟨hp, h⟩ => ⟨hp, h.resolve_left (fun he => hpk (he ▸ hp))⟩,
              fun ⟨hp, h⟩ => ⟨hp, Or.inr h⟩⟩
          rw [hpeq]
      dsimp only [f]; rw [hsup_eq]
    -- Telescope `f` from `0` to `n` via `hsum_hFin_step`!
    have htel := hsum_hFin_step' mn (f := f) hf_app
    have h0_eq : f (hFinZero n) = 0 := by
      dsimp only [f]
      have hp0 : ipredAnd p (ieval seg (hFinZero n)) = Knobs.emptyIPred I := by
        apply ipred_ext; intro i
        rw [truth_ipredAnd, h0 _ (hFinZero_val n), eq_false (truth_emptyIPred i), and_false]
      rw [hp0, κ.coherent.subtotal_empty]
      have him0 : C.imageZone piU (0 : κ.Arr _ A) = C.botZone A := by
        apply C.ext; ext y; rw [C.repr_image, C.repr_bot, AddSubgroup.mem_bot]
        exact ⟨fun ⟨x, _, h⟩ => by rw [C.act_zero_map] at h; exact h.symm,
          fun h => ⟨0, (C.repr ⊤ piU).zero_mem, by rw [C.act_zero_map, h]⟩⟩
      rw [him0, show C.zoneSup (C.botZone A) W = W from le_antisymm
        (C.zoneSup_le (fun s x hx => by rw [C.repr_bot] at hx; exact hx ▸ (C.repr s W).zero_mem) le_rfl)
        (C.le_zoneSup_right _ _), sub_self]
    have hdiff_zero : hsum (I := HFin n) (fun k => f (hFinSucc k) - f (hFinCast k)) = 0 := by
      have hfun : (fun k : HFin n => f (hFinSucc k) - f (hFinCast k)) = fun _ => 0 := funext fun k => by
        rw [hstep_zero k (hFinCast k) (hFinSucc k) (hFinCast_val k) (hFinSucc_val k), sub_self]
      rw [hfun, hsum_const ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩ 0, mul_zero]
    rw [hdiff_zero, h0_eq, sub_zero] at htel
    have hpn : ipredAnd p (ieval seg (hFinLast n)) = p := by
      apply ipred_ext; intro i
      rw [truth_ipredAnd, hn _ (hFinLast_val n), eq_true (truth_fullIPred i), and_true]
    have hfn : C.length (C.zoneSup (C.imageZone piU (Knobs.subtotal A p)) W) - C.length W = 0 := by
      have h1 : f (hFinLast n) = 0 := htel.symm
      dsimp only [f] at h1; rwa [hpn] at h1
    have hdet := (C.detect ⊤ W (C.zoneSup (C.imageZone piU (Knobs.subtotal A p)) W)
      (C.le_zoneSup_right _ _ ⊤)).mpr (by rw [hfn]; exact much_zero G.v)
    exact (C.le_zoneSup_left _ _).trans (subzone_top hdet)
  · -- Empty `I`: `p = emptyIPred I`, so `subtotal A p = 0`, image is `botZone ≤ W`!
    have hpe : p = Knobs.emptyIPred I := by apply ipred_ext; intro i; exact (hne ⟨i⟩).elim
    rw [hpe, κ.coherent.subtotal_empty]
    apply subzone_top
    intro y hy
    obtain ⟨x, _, rfl⟩ := (C.repr_image _ _ y).mp hy
    rw [C.act_zero_map]
    exact (C.repr ⊤ W).zero_mem

/-- Disjoint additivity of `Knobs.subtotal` on any zone `U : C.Zone (Knobs.pi (fun _ : I => A))`. -/
theorem act_subtotal_disjoint {I : Obj.{0}} (sm : G.Small I) {A : κ.Wire}
    (U : C.Zone (Knobs.pi (fun _ : I => A))) (p q : IPred I)
    (hdisj : ∀ i, ¬ (Truth (ieval p i) ∧ Truth (ieval q i))) :
    ∀ x ∈ C.repr ⊤ U,
      C.act (Knobs.subtotal A (ipredOr p q)) x =
      C.act (Knobs.subtotal A p) x + C.act (Knobs.subtotal A q) x := by
  letI : κ.Ar I := κ.arity sm
  by_cases hne : Nonempty I
  · obtain ⟨e, seg, _, h0, hn, hstep⟩ := exists_enum_segments sm
    let n := hcard I
    have mn : G.Mod (hnatToReal n) := sm.2
    let δ : HFin (n + 1) → κ.Arr (Knobs.pi (fun _ : I => A)) A := fun z =>
      Knobs.subtotal A (ipredOr p (ipredAnd q (ieval seg z))) -
      Knobs.subtotal A p -
      Knobs.subtotal A (ipredAnd q (ieval seg z))
    let f : HFin (n + 1) → G.R := fun z => C.length (C.imageZone U (δ z))
    -- Construct internal representation of `z ↦ ipredAnd q (seg z)` and `z ↦ ipredOr p (ipredAnd q (seg z))`
    have hpred1 : IsInternal (A := HFin (n + 1)) (B := IPred I) (fun z => ipredAnd q (ieval seg z)) := by
      obtain ⟨j, α, hI⟩ := obj_single_tok I
      obtain ⟨r1, qs, hqs⟩ := exists_pay ((tok_payload q).trans (arrTok hI (fixedTok Prop j)))
      obtain ⟨j2, β, hN1⟩ := obj_single_tok (HFin (n + 1))
      let jm := r1.stage.joint j2
      let q1 := Reidx.grow (Stage.le_joint_left r1.stage j2)
      let q2 := Reidx.grow (Stage.le_joint_right r1.stage j2)
      obtain ⟨r3, segs, hsegs⟩ := exists_pay ((tok_payload seg).trans
        (arrTok (atStage hN1 q2) (arrTok (atStage (atStage hI r1) q1) (fixedTok Prop jm))))
      let arr : Arr (HFin (n + 1)) (IPred I) :=
        pack (arrTok (atStage (atStage hN1 q2) r3) (arrTok (atStage (atStage (atStage hI r1) q1) r3) (fixedTok Prop r3.stage)))
          (fun s z a => qs (q1 (r3 s)) a ∧ segs s z a)
      have harr_pay : payload arr = pay r3.stage (fun s z a => qs (q1 (r3 s)) a ∧ segs s z a) := payPack _ _
      refine ⟨arr, funext fun z => ?_⟩
      apply ipred_ext; intro i; rw [truth_ipredAnd]
      obtain ⟨r1', zs0, hzs0⟩ := exists_pay ((tok_payload z).trans (atStage (atStage hN1 q2) r3))
      obtain ⟨r2', is, his0⟩ := exists_pay ((tok_payload i).trans (atStage (atStage (atStage (atStage hI r1) q1) r3) r1'))
      let r := r1'.comp r2'; let zs := fun s => zs0 (r2' s)
      have hzs : payload z = pay r.stage zs := payAt hzs0.symm r2'
      have his : payload i = pay r.stage is := his0.symm
      have he1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI r1) q1) r3) r) (fixedTok Prop r.stage))
        (payAt harr_pay r) hzs
      have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 his)
      have hq_ev := fixedPay (evalPay (fixedTok Prop r.stage) (payAt (payAt (payAt hqs.symm q1) r3) r) his)
      have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI r1) q1) r3) r) (fixedTok Prop r.stage))
        (payAt hsegs.symm r) hzs
      have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 his)
      rw [he2, hq_ev, hs2, truth_germ, truth_germ, truth_germ]
      exact ⟨fun ⟨a, b⟩ => a.and b, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
    have hpred2 : IsInternal (A := HFin (n + 1)) (B := IPred I) (fun z => ipredOr p (ipredAnd q (ieval seg z))) := by
      obtain ⟨u1, hu1⟩ := hpred1
      obtain ⟨j, α, hI⟩ := obj_single_tok I
      obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload p).trans (arrTok hI (fixedTok Prop j)))
      obtain ⟨j2, β, hN1⟩ := obj_single_tok (HFin (n + 1))
      let jm := r1.stage.joint j2
      let q1 := Reidx.grow (Stage.le_joint_left r1.stage j2)
      let q2 := Reidx.grow (Stage.le_joint_right r1.stage j2)
      obtain ⟨r3, u1s, hu1s⟩ := exists_pay ((tok_payload u1).trans
        (arrTok (atStage hN1 q2) (arrTok (atStage (atStage hI r1) q1) (fixedTok Prop jm))))
      let arr : Arr (HFin (n + 1)) (IPred I) :=
        pack (arrTok (atStage (atStage hN1 q2) r3) (arrTok (atStage (atStage (atStage hI r1) q1) r3) (fixedTok Prop r3.stage)))
          (fun s z a => ps (q1 (r3 s)) a ∨ u1s s z a)
      have harr_pay : payload arr = pay r3.stage (fun s z a => ps (q1 (r3 s)) a ∨ u1s s z a) := payPack _ _
      refine ⟨arr, funext fun z => ?_⟩
      apply ipred_ext; intro i; rw [truth_ipredOr, congrFun hu1 z]
      obtain ⟨r1', zs0, hzs0⟩ := exists_pay ((tok_payload z).trans (atStage (atStage hN1 q2) r3))
      obtain ⟨r2', is, his0⟩ := exists_pay ((tok_payload i).trans (atStage (atStage (atStage (atStage hI r1) q1) r3) r1'))
      let r := r1'.comp r2'; let zs := fun s => zs0 (r2' s)
      have hzs : payload z = pay r.stage zs := payAt hzs0.symm r2'
      have his : payload i = pay r.stage is := his0.symm
      have he1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI r1) q1) r3) r) (fixedTok Prop r.stage))
        (payAt harr_pay r) hzs
      have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 his)
      have hp_ev := fixedPay (evalPay (fixedTok Prop r.stage) (payAt (payAt (payAt hps.symm q1) r3) r) his)
      have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI r1) q1) r3) r) (fixedTok Prop r.stage))
        (payAt hu1s.symm r) hzs
      have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 his)
      rw [he2, hp_ev, hs2, truth_germ, truth_germ, truth_germ]
      exact ⟨fun h => h.elim (fun a => a.mono fun _ => Or.inl) (fun b => b.mono fun _ => Or.inr),
        fun h => (Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp h⟩
    have hf_app : ∃ u : Arr (HFin (n + 1)) (fixed ℝ), Approx f u := by
      have smN1 : G.Small (HFin (n + 1)) :=
        ⟨(finite_fin (n + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mn (mod_one G)⟩
      let Q : Probe := ⟨HFin (n + 1), small_testable smN1⟩
      have hs1 := EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => I)
        (indexPlot_const Q I) (fun _ => κ.arity sm) (κ.allWire.legal_all A Q) (boxedU_of_internal hpred1)
      have hs2 := EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => I)
        (indexPlot_const Q I) (fun _ => κ.arity sm) (κ.allWire.legal_all A Q) (boxedU_of_internal hpred2)
      have hsp := (κ.allArr _ _).legal_all (Knobs.subtotal A p) Q
      have hsub1 := EnginePlot.Coherent.legal_hsub (L := κ.toKnobs) (P := Q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hs2 hsp
      have hsub2 := EnginePlot.Coherent.legal_hsub (L := κ.toKnobs) (P := Q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hsub1 hs1
      have him := C.legal_imageZone (P := Q) (fun _ : Q => Knobs.pi (fun _ : I => A)) (fun _ : Q => A)
        (fun _ : Q => U) (fun q : Q => δ q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all U Q) hsub2
      exact C.legal_length (P := Q) (fun _ : Q => A) _ (κ.allWire.legal_all _ Q) him
    -- At every step `k`, `δ (hFinSucc k) = δ (hFinCast k)` identically!
    have hstep_eq : ∀ k : HFin n, δ (hFinSucc k) = δ (hFinCast k) := by
      intro k
      obtain ⟨hnot, hplus⟩ := hstep k (hFinCast k) (hFinSucc k) (hFinCast_val k) (hFinSucc_val k)
      dsimp only [δ]
      by_cases hqk : Truth (ieval q (ieval e k))
      · have hnpk : ¬ Truth (ieval p (ieval e k)) := fun hp => hdisj _ ⟨hp, hqk⟩
        have h1 : ipredAnd q (ieval seg (hFinSucc k)) =
            Knobs.plusIPred (ieval e k) (ipredAnd q (ieval seg (hFinCast k))) := by
          apply ipred_ext; intro i
          rw [truth_ipredAnd, hplus, truth_plusIPred, truth_plusIPred, truth_ipredAnd]
          exact ⟨fun ⟨hq, h⟩ => h.elim Or.inl (fun hs => Or.inr ⟨hq, hs⟩),
            fun h => h.elim (fun he => ⟨he ▸ hqk, Or.inl he⟩) (fun ⟨hq, hs⟩ => ⟨hq, Or.inr hs⟩)⟩
        have h2 : ipredOr p (ipredAnd q (ieval seg (hFinSucc k))) =
            Knobs.plusIPred (ieval e k) (ipredOr p (ipredAnd q (ieval seg (hFinCast k)))) := by
          apply ipred_ext; intro i
          rw [truth_ipredOr, h1, truth_plusIPred, truth_plusIPred, truth_ipredOr]
          tauto
        have hn1 : ¬ Truth (ieval (ipredAnd q (ieval seg (hFinCast k))) (ieval e k)) := by
          rw [truth_ipredAnd]; exact fun h => hnot h.2
        have hn2 : ¬ Truth (ieval (ipredOr p (ipredAnd q (ieval seg (hFinCast k)))) (ieval e k)) := by
          rw [truth_ipredOr]; exact fun h => h.elim hnpk hn1
        rw [h2, h1, κ.coherent.subtotal_plus A hn1, κ.coherent.subtotal_plus A hn2]
        abel
      · have h1 : ipredAnd q (ieval seg (hFinSucc k)) = ipredAnd q (ieval seg (hFinCast k)) := by
          apply ipred_ext; intro i
          rw [truth_ipredAnd, truth_ipredAnd, hplus, truth_plusIPred]
          exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.resolve_left (fun he => hqk (he ▸ hq))⟩, fun ⟨hq, h⟩ => ⟨hq, Or.inr h⟩⟩
        rw [h1]
    have htel := hsum_hFin_step' mn (f := f) hf_app
    have hdiff : hsum (I := HFin n) (fun k => f (hFinSucc k) - f (hFinCast k)) = 0 := by
      have hfun : (fun k : HFin n => f (hFinSucc k) - f (hFinCast k)) = fun _ => 0 :=
        funext fun k => by dsimp only [f]; rw [hstep_eq k, sub_self]
      rw [hfun, hsum_const ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩ 0, mul_zero]
    have h0_eq : f (hFinZero n) = 0 := by
      have hq0 : ipredAnd q (ieval seg (hFinZero n)) = Knobs.emptyIPred I := by
        apply ipred_ext; intro i; rw [truth_ipredAnd, h0 _ (hFinZero_val n), eq_false (truth_emptyIPred i), and_false]
      have ho0 : ipredOr p (Knobs.emptyIPred I) = p := by
        apply ipred_ext; intro i; rw [truth_ipredOr, eq_false (truth_emptyIPred i), or_false]
      dsimp only [f, δ]
      rw [hq0, ho0, κ.coherent.subtotal_empty, sub_self, sub_zero]
      have him0 : C.imageZone U (0 : κ.Arr _ A) = C.botZone A := by
        apply C.ext; ext y; rw [C.repr_image, C.repr_bot, AddSubgroup.mem_bot]
        exact ⟨fun ⟨x, _, h⟩ => by rw [C.act_zero_map] at h; exact h.symm,
          fun h => ⟨0, (C.repr ⊤ U).zero_mem, by rw [C.act_zero_map, h]⟩⟩
      rw [him0, zone_length_bot]
    rw [hdiff, h0_eq, sub_zero] at htel
    have hqn : ipredAnd q (ieval seg (hFinLast n)) = q := by
      apply ipred_ext; intro i; rw [truth_ipredAnd, hn _ (hFinLast_val n), eq_true (truth_fullIPred i), and_true]
    have hfn : C.length (C.imageZone U (Knobs.subtotal A (ipredOr p q) - Knobs.subtotal A p - Knobs.subtotal A q)) -
        C.length (C.botZone A) = 0 := by
      rw [zone_length_bot, sub_zero]
      have h1 : f (hFinLast n) = 0 := htel.symm
      dsimp only [f, δ] at h1; rwa [hqn] at h1
    have hdet := (C.detect ⊤ (C.botZone A) _ (fun y hy => by rw [C.repr_bot] at hy; exact hy ▸ (C.repr ⊤ _).zero_mem)).mpr
      (by rw [hfn]; exact much_zero G.v)
    intro x hx
    have hmem : C.act (Knobs.subtotal A (ipredOr p q) - Knobs.subtotal A p - Knobs.subtotal A q) x ∈
        C.repr ⊤ (C.botZone A) := hdet ((C.repr_image U _ _).mpr ⟨x, hx, rfl⟩)
    rw [C.repr_bot, AddSubgroup.mem_bot, C.act_sub_map, C.act_sub_map, sub_eq_zero] at hmem
    exact eq_add_of_sub_eq' (hmem.trans (by abel))
  · intro x _
    have hpe : p = Knobs.emptyIPred I := by apply ipred_ext; intro i; exact (hne ⟨i⟩).elim
    have hqe : q = Knobs.emptyIPred I := by apply ipred_ext; intro i; exact (hne ⟨i⟩).elim
    have hoe : ipredOr p q = Knobs.emptyIPred I := by apply ipred_ext; intro i; exact (hne ⟨i⟩).elim
    rw [hoe, hpe, hqe, κ.coherent.subtotal_empty, C.act_zero_map, add_zero]

/-- Fiberwise Fubini reindexing for `Knobs.codiag`:
    for any internal map `f : Arr I J` with fiber predicates `F j := {i | f i = j}`,
    `C.act (codiag I A) x = C.act (codiag J A ∘ tuple (fun j => subtotal A (F j))) x` on any zone `U`. -/
theorem act_codiag_fubini {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J) {A : κ.Wire}
    (U : C.Zone (Knobs.pi (fun _ : I => A))) (f : Arr I J)
    (F : Arr J (IPred I)) (hF : ∀ (j : J) (i : I), Truth (ieval (ieval F j) i) ↔ ieval f i = j) :
    ∀ x ∈ C.repr ⊤ U,
      C.act (Knobs.codiag I A) x =
      C.act (Knobs.Arr.comp (Knobs.codiag J A)
        (Knobs.tuple (fun j : J => Knobs.subtotal A (ieval F j)))) x := by
  letI : κ.Ar I := κ.arity smI
  letI : κ.Ar J := κ.arity smJ
  have hLF : LegalFam (fun j : J => Knobs.subtotal A (ieval F j)) := fun Q u =>
    EnginePlot.Coherent.legal_subtotal (indexPlot_const Q I) (fun _ => κ.arity smI)
      (κ.allWire.legal_all A Q) (boxedU_of_internal (internalComp ⟨F, rfl⟩ ⟨u, rfl⟩))
  let T : κ.Arr (Knobs.pi (fun _ : I => A)) (Knobs.pi (fun _ : J => A)) :=
    Knobs.tuple (fun j : J => Knobs.subtotal A (ieval F j))
  by_cases hneJ : Nonempty J
  · obtain ⟨e, segJ, _, h0J, hnJ, hstepJ⟩ := exists_enum_segments smJ
    let m := hcard J
    have mm : G.Mod (hnatToReal m) := smJ.2
    -- Pull back `segJ : HFin (m + 1) → IPred J` along `f : Arr I J` to get `segI : Arr (HFin (m + 1)) (IPred I)`!
    obtain ⟨segI, hsegI⟩ : ∃ segI : Arr (HFin (m + 1)) (IPred I),
        ∀ (z : HFin (m + 1)) (i : I), Truth (ieval (ieval segI z) i) ↔ Truth (ieval (ieval segJ z) (ieval f i)) := by
      obtain ⟨j0, αI, hI⟩ := obj_single_tok I
      obtain ⟨j1, αJ, hJ⟩ := obj_single_tok J
      obtain ⟨j2, αM, hM⟩ := obj_single_tok (HFin (m + 1))
      let j01 := j0.joint j1
      let q0 := Reidx.grow (Stage.le_joint_left j0 j1)
      let q1 := Reidx.grow (Stage.le_joint_right j0 j1)
      obtain ⟨r1, fs, hfs⟩ := exists_pay ((tok_payload f).trans (arrTok (atStage hI q0) (atStage hJ q1)))
      let jm := r1.stage.joint j2
      let p1 := Reidx.grow (Stage.le_joint_left r1.stage j2)
      let p2 := Reidx.grow (Stage.le_joint_right r1.stage j2)
      obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload segJ).trans
        (arrTok (atStage hM p2) (arrTok (atStage (atStage (atStage hJ q1) r1) p1) (fixedTok Prop jm))))
      let hM' := atStage (atStage hM p2) r2
      let hI' := atStage (atStage (atStage (atStage hI q0) r1) p1) r2
      let segI : Arr (HFin (m + 1)) (IPred I) :=
        pack (arrTok hM' (arrTok hI' (fixedTok Prop r2.stage)))
          (fun s z a => ss s z (fs (p1 (r2 s)) a))
      have hsegI_pay : payload segI = pay r2.stage (fun s z a => ss s z (fs (p1 (r2 s)) a)) := payPack _ _
      refine ⟨segI, fun z i => ?_⟩
      obtain ⟨r1', zs0, hzs0⟩ := exists_pay ((tok_payload z).trans hM')
      obtain ⟨r2', is, his0⟩ := exists_pay ((tok_payload i).trans (atStage hI' r1'))
      let r := r1'.comp r2'; let zs := fun s => zs0 (r2' s)
      have hzs : payload z = pay r.stage zs := payAt hzs0.symm r2'
      have his : payload i = pay r.stage is := his0.symm
      have he1 := evalPay (arrTok (atStage hI' r) (fixedTok Prop r.stage)) (payAt hsegI_pay r) hzs
      have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 his)
      have hfi := evalPay (atStage (atStage (atStage (atStage hJ q1) r1) p1) (r2.comp r))
        (payAt (payAt (payAt hfs.symm p1) r2) r) his
      have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hJ q1) r1) p1) (r2.comp r)) (fixedTok Prop r.stage))
        (payAt hss.symm r) hzs
      have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 hfi)
      rw [Truth, Truth, he2, hs2]
    let γ : HFin (m + 1) → κ.Arr (Knobs.pi (fun _ : I => A)) A := fun z =>
      Knobs.subtotal A (ieval segI z) - Knobs.Arr.comp (Knobs.subtotal A (ieval segJ z)) T
    let g : HFin (m + 1) → G.R := fun z => C.length (C.imageZone U (γ z))
    have hg_app : ∃ u : Arr (HFin (m + 1)) (fixed ℝ), Approx g u := by
      have smM1 : G.Small (HFin (m + 1)) :=
        ⟨(finite_fin (m + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mm (mod_one G)⟩
      let Q : Probe := ⟨HFin (m + 1), small_testable smM1⟩
      have hsI := EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => I)
        (indexPlot_const Q I) (fun _ => κ.arity smI) (κ.allWire.legal_all A Q) (boxedU_of_internal ⟨segI, rfl⟩)
      have hsJ := EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => J)
        (indexPlot_const Q J) (fun _ => κ.arity smJ) (κ.allWire.legal_all A Q) (boxedU_of_internal ⟨segJ, rfl⟩)
      have hcomp := EnginePlot.Coherent.legal_comp (L := κ.toKnobs) (P := Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hsJ ((κ.allArr _ _).legal_all T Q)
      have hsub := EnginePlot.Coherent.legal_hsub (L := κ.toKnobs) (P := Q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hsI hcomp
      have him := C.legal_imageZone (P := Q) (fun _ : Q => Knobs.pi (fun _ : I => A)) (fun _ : Q => A)
        (fun _ : Q => U) (fun q : Q => γ q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all U Q) hsub
      exact C.legal_length (P := Q) (fun _ : Q => A) _ (κ.allWire.legal_all _ Q) him
    have hstep_eq : ∀ k : HFin m, g (hFinSucc k) = g (hFinCast k) := by
      intro k
      obtain ⟨hnot, hplus⟩ := hstepJ k (hFinCast k) (hFinSucc k) (hFinCast_val k) (hFinSucc_val k)
      have him_eq : C.imageZone U (γ (hFinSucc k)) = C.imageZone U (γ (hFinCast k)) := by
        apply C.ext; ext y
        rw [C.repr_image, C.repr_image]
        have hact_eq : ∀ x ∈ C.repr ⊤ U, C.act (γ (hFinSucc k)) x = C.act (γ (hFinCast k)) x := by
          intro x hx
          have hdisj : ∀ i : I, ¬ (Truth (ieval (ieval segI (hFinCast k)) i) ∧ Truth (ieval (ieval F (ieval e k)) i)) := by
            intro i ⟨h1, h2⟩
            rw [hsegI, (hF _ i).mp h2] at h1
            exact hnot h1
          have hor_eq : ieval segI (hFinSucc k) = ipredOr (ieval segI (hFinCast k)) (ieval F (ieval e k)) := by
            apply ipred_ext; intro i
            rw [hsegI, hplus, truth_plusIPred, truth_ipredOr, hsegI, hF]
            tauto
          have hI_add := act_subtotal_disjoint smI U (ieval segI (hFinCast k)) (ieval F (ieval e k)) hdisj x hx
          rw [← hor_eq] at hI_add
          have hWAJ : LegalFam (fun _ : J => A) := fun Q _ => κ.allWire.legal_all A Q
          have hJ_add : C.act (Knobs.Arr.comp (Knobs.subtotal A (ieval segJ (hFinSucc k))) T) x =
              C.act (Knobs.subtotal A (ieval F (ieval e k))) x +
              C.act (Knobs.Arr.comp (Knobs.subtotal A (ieval segJ (hFinCast k))) T) x := by
            rw [hplus, κ.coherent.subtotal_plus A hnot, C.act_comp, C.act_add_map, ← C.act_comp, ← C.act_comp,
              κ.coherent.eval_tuple hWAJ hLF]
          dsimp only [γ]
          rw [C.act_sub_map, C.act_sub_map, hI_add, hJ_add]
          abel
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hact_eq x hx).symm.trans h⟩,
          fun ⟨x, hx, h⟩ => ⟨x, hx, (hact_eq x hx).trans h⟩⟩
      dsimp only [g]; rw [him_eq]
    have htel := hsum_hFin_step' mm (f := g) hg_app
    have hdiff : hsum (I := HFin m) (fun k => g (hFinSucc k) - g (hFinCast k)) = 0 := by
      have hfun : (fun k : HFin m => g (hFinSucc k) - g (hFinCast k)) = fun _ => 0 :=
        funext fun k => by rw [hstep_eq k, sub_self]
      rw [hfun, hsum_const ⟨(finite_fin m).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mm⟩ 0, mul_zero]
    have h0_eq : g (hFinZero m) = 0 := by
      have hsJ0 : ieval segJ (hFinZero m) = Knobs.emptyIPred J := h0J _ (hFinZero_val m)
      have hsI0 : ieval segI (hFinZero m) = Knobs.emptyIPred I := by
        apply ipred_ext; intro i; rw [hsegI, hsJ0, eq_false (truth_emptyIPred _), eq_false (truth_emptyIPred _)]
      dsimp only [g, γ]
      rw [hsI0, hsJ0, κ.coherent.subtotal_empty, κ.coherent.subtotal_empty]
      have him0 : C.imageZone U (0 - Knobs.Arr.comp (0 : κ.Arr _ A) T) = C.botZone A := by
        apply C.ext; ext y; rw [C.repr_image, C.repr_bot, AddSubgroup.mem_bot]
        exact ⟨fun ⟨x, _, h⟩ => by rw [C.act_sub_map, C.act_zero_map, C.act_comp, C.act_zero_map, sub_self] at h; exact h.symm,
          fun h => ⟨0, (C.repr ⊤ U).zero_mem, by rw [C.act_sub_map, C.act_zero_map, C.act_comp, C.act_zero_map, sub_self, h]⟩⟩
      rw [him0, zone_length_bot]
    rw [hdiff, h0_eq, sub_zero] at htel
    have hsJn : ieval segJ (hFinLast m) = Knobs.fullIPred J := hnJ _ (hFinLast_val m)
    have hsIn : ieval segI (hFinLast m) = Knobs.fullIPred I := by
      apply ipred_ext; intro i; rw [hsegI, hsJn, eq_true (truth_fullIPred _), eq_true (truth_fullIPred _)]
    have hgn : C.length (C.imageZone U (Knobs.codiag I A - Knobs.Arr.comp (Knobs.codiag J A) T)) -
        C.length (C.botZone A) = 0 := by
      rw [zone_length_bot, sub_zero]
      have h1 : g (hFinLast m) = 0 := htel.symm
      dsimp only [g, γ] at h1; rwa [hsIn, hsJn] at h1
    have hdet := (C.detect ⊤ (C.botZone A) _ (fun y hy => by rw [C.repr_bot] at hy; exact hy ▸ (C.repr ⊤ _).zero_mem)).mpr
      (by rw [hgn]; exact much_zero G.v)
    intro x hx
    have hmem := hdet ((C.repr_image U _ _).mpr ⟨x, hx, rfl⟩)
    rw [C.repr_bot, AddSubgroup.mem_bot, C.act_sub_map, sub_eq_zero] at hmem
    exact hmem
  · intro x _
    have hneI : ¬ Nonempty I := fun ⟨i⟩ => hneJ ⟨ieval f i⟩
    have hfI : Knobs.fullIPred I = Knobs.emptyIPred I := by apply ipred_ext; intro i; exact (hneI ⟨i⟩).elim
    have hfJ : Knobs.fullIPred J = Knobs.emptyIPred J := by apply ipred_ext; intro j; exact (hneJ ⟨j⟩).elim
    change C.act (Knobs.subtotal A (Knobs.fullIPred I)) x = C.act (Knobs.Arr.comp (Knobs.subtotal A (Knobs.fullIPred J)) T) x
    rw [hfI, hfJ, κ.coherent.subtotal_empty, κ.coherent.subtotal_empty, C.act_zero_map, C.act_comp, C.act_zero_map]

/-- Negation of an `IPred I`. -/
def ipredNot {I : Obj.{0}} (p : IPred I) : IPred I :=
  (ErXtrClean.XTR.Scan.binaryInternal (fun a _ : Prop => ¬ a) ⟨p, rfl⟩ ⟨p, rfl⟩).choose

theorem truth_ipredNot {I : Obj.{0}} (p : IPred I) (i : I) :
    Truth (ieval (ipredNot p) i) ↔ ¬ Truth (ieval p i) := by
  have h := (ErXtrClean.XTR.Scan.binaryInternal (fun a _ : Prop => ¬ a) ⟨p, rfl⟩ ⟨p, rfl⟩).choose_spec
  have heq : ieval (ipredNot p) i = hyMap₂ (fun a _ : Prop => ¬ a) (ieval p i) (ieval p i) := (congrFun h i).symm
  rw [heq]
  obtain ⟨j, fp, hp⟩ := hy_single_germ (ieval p i)
  rw [← hp, hyMap₂_germ, truth_germ, truth_germ]
  constructor
  · intro hnt ht
    exact (Eventually.exists ((hnt.and ht).mono fun _ ⟨x, y⟩ => x y)).choose_spec
  · intro hnot
    exact ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun k => Classical.em (fp k))).resolve_left hnot

/-- Masked subtotal equivalence: if `x ∈ C.piZone sm U` and `U i ≤ W` whenever `p i` and `q i` differ,
    then `C.act (subtotal A p) x - C.act (subtotal A q) x ∈ C.repr ⊤ W`. -/
theorem act_subtotal_mask_sub {I : Obj.{0}} (sm : G.Small I) {A : κ.Wire}
    {U : I → C.Zone A} (hU : LegalFam U) (W : C.Zone A) (p q : IPred I)
    (hdiff : ∀ i, (Truth (ieval p i) ↔ Truth (ieval q i)) ∨ U i ≤ W)
    {x : C.Pin ⊤ (Knobs.pi (fun _ : I => A))} (hx : x ∈ C.repr ⊤ (C.piZone sm U)) :
    C.act (Knobs.subtotal A p) x - C.act (Knobs.subtotal A q) x ∈ C.repr ⊤ W := by
  let pq := ipredAnd p q
  let pOnly := ipredAnd p (ipredNot q)
  let qOnly := ipredAnd q (ipredNot p)
  have hp_eq : p = ipredOr pq pOnly := by
    apply ipred_ext; intro i; rw [truth_ipredOr, truth_ipredAnd, truth_ipredAnd, truth_ipredNot]; tauto
  have hq_eq : q = ipredOr pq qOnly := by
    apply ipred_ext; intro i; rw [truth_ipredOr, truth_ipredAnd, truth_ipredAnd, truth_ipredNot]; tauto
  have hdp : ∀ i, ¬ (Truth (ieval pq i) ∧ Truth (ieval pOnly i)) := by
    intro i ⟨h1, h2⟩; rw [truth_ipredAnd] at h1; rw [truth_ipredAnd, truth_ipredNot] at h2; exact h2.2 h1.2
  have hdq : ∀ i, ¬ (Truth (ieval pq i) ∧ Truth (ieval qOnly i)) := by
    intro i ⟨h1, h2⟩; rw [truth_ipredAnd] at h1; rw [truth_ipredAnd, truth_ipredNot] at h2; exact h2.2 h1.1
  have h1 := act_subtotal_disjoint sm (C.piZone sm U) pq pOnly hdp x hx
  have h2 := act_subtotal_disjoint sm (C.piZone sm U) pq qOnly hdq x hx
  rw [← hp_eq] at h1; rw [← hq_eq] at h2
  rw [h1, h2, add_sub_add_left_eq_sub]
  have hpW : C.act (Knobs.subtotal A pOnly) x ∈ C.repr ⊤ W :=
    zone_image_subtotal_mask_le sm hU pOnly W (fun i hi => by
      rw [truth_ipredAnd, truth_ipredNot] at hi
      exact (hdiff i).resolve_left (fun h => hi.2 (h.mp hi.1))) ⊤ ((C.repr_image _ _ _).mpr ⟨x, hx, rfl⟩)
  have hqW : C.act (Knobs.subtotal A qOnly) x ∈ C.repr ⊤ W :=
    zone_image_subtotal_mask_le sm hU qOnly W (fun i hi => by
      rw [truth_ipredAnd, truth_ipredNot] at hi
      exact (hdiff i).resolve_left (fun h => hi.2 (h.mpr hi.1))) ⊤ ((C.repr_image _ _ _).mpr ⟨x, hx, rfl⟩)
  exact (C.repr ⊤ W).sub_mem hpW hqW

/-- Pullback of `Knobs.subtotal` along an injective internal map `ι : Arr I J`:
    if `pJ` is supported inside `range (ieval ι)` and `pI i ↔ pJ (ι i)`, then on any zone `U` on `pi J A`,
    `C.act (subtotal A pJ) x = C.act (subtotal A pI ∘ tuple (fun i => eval (ι i))) x`. -/
theorem act_subtotal_pullback_inj {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J) {A : κ.Wire}
    (U : C.Zone (Knobs.pi (fun _ : J => A)))
    (ι : Arr I J) (hinj : Function.Injective (ieval ι))
    (pJ : IPred J) (pI : IPred I)
    (hsupp : ∀ j : J, Truth (ieval pJ j) → ∃ i : I, ieval ι i = j)
    (hiff : ∀ i : I, Truth (ieval pI i) ↔ Truth (ieval pJ (ieval ι i))) :
    ∀ x ∈ C.repr ⊤ U,
      C.act (Knobs.subtotal A pJ) x =
      C.act (Knobs.Arr.comp (Knobs.subtotal A pI) (Knobs.tuple (fun i : I => Knobs.eval (fun _ : J => A) (ieval ι i)))) x := by
  letI : κ.Ar I := κ.arity smI
  letI : κ.Ar J := κ.arity smJ
  have hL : LegalFam (fun i : I => Knobs.eval (fun _ : J => A) (ieval ι i)) := fun Q u =>
    EnginePlot.Coherent.legal_eval (indexPlot_const Q J) (fun _ => κ.arity smJ)
      (row_const A) (boxedU_of_internal (internalComp ⟨ι, rfl⟩ ⟨u, rfl⟩))
  let T : κ.Arr (Knobs.pi (fun _ : J => A)) (Knobs.pi (fun _ : I => A)) :=
    Knobs.tuple (fun i : I => Knobs.eval (fun _ : J => A) (ieval ι i))
  by_cases hne : Nonempty I
  · obtain ⟨e, segI, _, h0, hn, hstep⟩ := exists_enum_segments smI
    let n := hcard I
    have mn : G.Mod (hnatToReal n) := smI.2
    -- Push `segI` forward along `ι` to `segJ : Arr (HFin (n + 1)) (IPred J)`: `j ∈ segJ m ↔ ∃ i ∈ segI m, ι i = j`!
    obtain ⟨segJ, hsegJ⟩ : ∃ segJ : Arr (HFin (n + 1)) (IPred J),
        ∀ (m : HFin (n + 1)) (j : J), Truth (ieval (ieval segJ m) j) ↔
          ∃ i : I, Truth (ieval (ieval segI m) i) ∧ ieval ι i = j := by
      obtain ⟨j0, αI, hI⟩ := obj_single_tok I
      obtain ⟨j1, αJ, hJ⟩ := obj_single_tok J
      obtain ⟨j2, αN, hN⟩ := obj_single_tok (HFin (n + 1))
      let j01 := j0.joint j1
      let q0 := Reidx.grow (Stage.le_joint_left j0 j1)
      let q1 := Reidx.grow (Stage.le_joint_right j0 j1)
      obtain ⟨r1, ιs, hιs⟩ := exists_pay ((tok_payload ι).trans (arrTok (atStage hI q0) (atStage hJ q1)))
      let jm := r1.stage.joint j2
      let p1 := Reidx.grow (Stage.le_joint_left r1.stage j2)
      let p2 := Reidx.grow (Stage.le_joint_right r1.stage j2)
      obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload segI).trans
        (arrTok (atStage hN p2) (arrTok (atStage (atStage (atStage hI q0) r1) p1) (fixedTok Prop jm))))
      let hN' := atStage (atStage hN p2) r2
      let hI' := atStage (atStage (atStage (atStage hI q0) r1) p1) r2
      let hJ' := atStage (atStage (atStage (atStage hJ q1) r1) p1) r2
      let segJ : Arr (HFin (n + 1)) (IPred J) :=
        pack (arrTok hN' (arrTok hJ' (fixedTok Prop r2.stage)))
          (fun s m b => ∃ a : αI (q0 (r1 (p1 (r2 s)))), ss s m a ∧ ιs (p1 (r2 s)) a = b)
      have hsegJ_pay : payload segJ = pay r2.stage
          (fun s m b => ∃ a : αI (q0 (r1 (p1 (r2 s)))), ss s m a ∧ ιs (p1 (r2 s)) a = b) := payPack _ _
      refine ⟨segJ, fun m y => ?_⟩
      obtain ⟨r1', ms0, hms0⟩ := exists_pay ((tok_payload m).trans hN')
      obtain ⟨r2', ys, hys0⟩ := exists_pay ((tok_payload y).trans (atStage hJ' r1'))
      let r := r1'.comp r2'; let ms := fun s => ms0 (r2' s)
      have hms : payload m = pay r.stage ms := payAt hms0.symm r2'
      have hys : payload y = pay r.stage ys := hys0.symm
      have he1 := evalPay (arrTok (atStage hJ' r) (fixedTok Prop r.stage)) (payAt hsegJ_pay r) hms
      have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 hys)
      rw [he2, truth_germ]
      constructor
      · intro hex
        obtain ⟨i0⟩ := hne
        obtain ⟨q', i0s, _⟩ := exists_pay ((tok_payload i0).trans (atStage hI' r))
        let hI'' := atStage (atStage hI' r) q'
        let pick : ∀ s, αI (q0 (r1 (p1 (r2 (r (q' s)))))) := fun s =>
          if h : ∃ a, ss (r (q' s)) (ms (q' s)) a ∧ ιs (p1 (r2 (r (q' s)))) a = ys (q' s)
          then h.choose else i0s s
        let i_pack : I := pack hI'' pick
        have hi_pay : payload i_pack = pay q'.stage pick := payPack hI'' pick
        refine ⟨i_pack, ?_, ?_⟩
        · have hs1 := evalPay (arrTok hI'' (fixedTok Prop q'.stage)) (payAt (payAt hss.symm r) q') (payAt hms q')
          have hs2 := fixedPay (evalPay (fixedTok Prop q'.stage) hs1 hi_pay)
          rw [hs2, truth_germ]
          filter_upwards [(base_reidx q').mpr hex] with s hs
          dsimp only [pick]; rw [dite_eq_left hs]; exact hs.choose_spec.1
        · apply payload_inj
          rw [evalPay (atStage (atStage hJ' r) q') (payAt (payAt (payAt (payAt hιs.symm p1) r2) r) q') hi_pay,
            payAt hys q']
          apply pay_eq.mpr
          filter_upwards [(base_reidx q').mpr hex] with s hs
          dsimp only [pick]; rw [dite_eq_left hs]; exact hs.choose_spec.2
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨q', is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI' r))
        have hs1 := evalPay (arrTok (atStage (atStage hI' r) q') (fixedTok Prop q'.stage))
          (payAt (payAt hss.symm r) q') (payAt hms q')
        have hs2 := fixedPay (evalPay (fixedTok Prop q'.stage) hs1 his.symm)
        rw [hs2, truth_germ] at hi
        have heq := pay_eq.mp ((evalPay (atStage (atStage hJ' r) q')
          (payAt (payAt (payAt (payAt hιs.symm p1) r2) r) q') his.symm).symm.trans (payAt hys q'))
        exact (base_reidx q').mp ((hi.and heq).mono fun s ⟨h1, h2⟩ => ⟨is s, h1, h2⟩)
    let δ : HFin (n + 1) → κ.Arr (Knobs.pi (fun _ : J => A)) A := fun m =>
      Knobs.subtotal A (ipredAnd pJ (ieval segJ m)) -
      Knobs.Arr.comp (Knobs.subtotal A (ipredAnd pI (ieval segI m))) T
    let g : HFin (n + 1) → G.R := fun m => C.length (C.imageZone U (δ m))
    have hstep_eq : ∀ k : HFin n, g (hFinSucc k) = g (hFinCast k) := fun k => by
      obtain ⟨hnot, hplus⟩ := hstep k (hFinCast k) (hFinSucc k) (hFinCast_val k) (hFinSucc_val k)
      have hnotJ : ¬ Truth (ieval (ieval segJ (hFinCast k)) (ieval ι (ieval e k))) := by
        rw [hsegJ]; rintro ⟨i, hi, heq⟩; rw [hinj heq] at hi; exact hnot hi
      have hplusJ : ieval segJ (hFinSucc k) = Knobs.plusIPred (ieval ι (ieval e k)) (ieval segJ (hFinCast k)) := by
        apply ipred_ext; intro y
        rw [hsegJ, truth_plusIPred, hsegJ]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [hplus, truth_plusIPred] at hi
          rcases hi with rfl | hi'
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi', rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨ieval e k, by rw [hplus, truth_plusIPred]; exact Or.inl rfl, rfl⟩
          · exact ⟨i, by rw [hplus, truth_plusIPred]; exact Or.inr hi, rfl⟩
      have him_eq : C.imageZone U (δ (hFinSucc k)) = C.imageZone U (δ (hFinCast k)) := by
        apply C.ext; ext y; rw [C.repr_image, C.repr_image]
        have hact : ∀ x ∈ C.repr ⊤ U, C.act (δ (hFinSucc k)) x = C.act (δ (hFinCast k)) x := fun x _ => by
          dsimp only [δ]
          by_cases hpk : Truth (ieval pI (ieval e k))
          · have hpkJ : Truth (ieval pJ (ieval ι (ieval e k))) := (hiff _).mp hpk
            have h1 : ipredAnd pI (ieval segI (hFinSucc k)) =
                Knobs.plusIPred (ieval e k) (ipredAnd pI (ieval segI (hFinCast k))) := by
              apply ipred_ext; intro i; rw [truth_ipredAnd, hplus, truth_plusIPred, truth_plusIPred, truth_ipredAnd]
              exact ⟨fun ⟨a, b⟩ => b.elim Or.inl (fun h => Or.inr ⟨a, h⟩),
                fun h => h.elim (fun he => ⟨he ▸ hpk, Or.inl he⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩)⟩
            have h2 : ipredAnd pJ (ieval segJ (hFinSucc k)) =
                Knobs.plusIPred (ieval ι (ieval e k)) (ipredAnd pJ (ieval segJ (hFinCast k))) := by
              apply ipred_ext; intro y; rw [truth_ipredAnd, hplusJ, truth_plusIPred, truth_plusIPred, truth_ipredAnd]
              exact ⟨fun ⟨a, b⟩ => b.elim Or.inl (fun h => Or.inr ⟨a, h⟩),
                fun h => h.elim (fun he => ⟨he ▸ hpkJ, Or.inl he⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩)⟩
            have hn1 : ¬ Truth (ieval (ipredAnd pI (ieval segI (hFinCast k))) (ieval e k)) := by
              rw [truth_ipredAnd]; exact fun h => hnot h.2
            have hn2 : ¬ Truth (ieval (ipredAnd pJ (ieval segJ (hFinCast k))) (ieval ι (ieval e k))) := by
              rw [truth_ipredAnd]; exact fun h => hnotJ h.2
            have hWAI : LegalFam (fun _ : I => A) := fun Q _ => κ.allWire.legal_all A Q
            rw [h1, h2, κ.coherent.subtotal_plus A hn1, κ.coherent.subtotal_plus A hn2,
              C.act_sub_map, C.act_add_map, C.act_comp, C.act_add_map, ← C.act_comp, ← C.act_comp,
              κ.coherent.eval_tuple hWAI hL, C.act_sub_map]
            abel
          · have hnpkJ : ¬ Truth (ieval pJ (ieval ι (ieval e k))) := mt (hiff _).mpr hpk
            have h1 : ipredAnd pI (ieval segI (hFinSucc k)) = ipredAnd pI (ieval segI (hFinCast k)) := by
              apply ipred_ext; intro i; rw [truth_ipredAnd, truth_ipredAnd, hplus, truth_plusIPred]
              exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_left (fun he => hpk (he ▸ a))⟩, fun ⟨a, b⟩ => ⟨a, Or.inr b⟩⟩
            have h2 : ipredAnd pJ (ieval segJ (hFinSucc k)) = ipredAnd pJ (ieval segJ (hFinCast k)) := by
              apply ipred_ext; intro y; rw [truth_ipredAnd, truth_ipredAnd, hplusJ, truth_plusIPred]
              exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_left (fun he => hnpkJ (he ▸ a))⟩, fun ⟨a, b⟩ => ⟨a, Or.inr b⟩⟩
            rw [h1, h2]
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hact x hx).symm.trans h⟩,
          fun ⟨x, hx, h⟩ => ⟨x, hx, (hact x hx).trans h⟩⟩
      dsimp only [g]; rw [him_eq]
    have hg_app : ∃ u : Arr (HFin (n + 1)) (fixed ℝ), Approx g u := by
      have hp1 : IsInternal (A := HFin (n + 1)) (B := IPred J) (fun m => ipredAnd pJ (ieval segJ m)) := by
        obtain ⟨j0, αJ, hJ⟩ := obj_single_tok J
        obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload pJ).trans (arrTok hJ (fixedTok Prop j0)))
        obtain ⟨j1, αN, hN⟩ := obj_single_tok (HFin (n + 1))
        let jm := r1.stage.joint j1
        let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
        let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
        obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload segJ).trans
          (arrTok (atStage hN q2) (arrTok (atStage (atStage hJ r1) q1) (fixedTok Prop jm))))
        let arr1 : Arr (HFin (n + 1)) (IPred J) :=
          pack (arrTok (atStage (atStage hN q2) r2) (arrTok (atStage (atStage (atStage hJ r1) q1) r2) (fixedTok Prop r2.stage)))
            (fun s m a => ps (q1 (r2 s)) a ∧ ss s m a)
        have harr1_pay : payload arr1 = pay r2.stage (fun s m a => ps (q1 (r2 s)) a ∧ ss s m a) := payPack _ _
        refine ⟨arr1, funext fun m => ?_⟩
        apply ipred_ext; intro y; rw [truth_ipredAnd]
        obtain ⟨r1', ms0, hms0⟩ := exists_pay ((tok_payload m).trans (atStage (atStage hN q2) r2))
        obtain ⟨r2', ys, hys0⟩ := exists_pay ((tok_payload y).trans (atStage (atStage (atStage (atStage hJ r1) q1) r2) r1'))
        let r := r1'.comp r2'; let ms := fun s => ms0 (r2' s)
        have hms : payload m = pay r.stage ms := payAt hms0.symm r2'
        have hys : payload y = pay r.stage ys := hys0.symm
        have he1 := evalPay (arrTok (atStage (atStage (atStage (atStage hJ r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt harr1_pay r) hms
        have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 hys)
        have hp_ev := fixedPay (evalPay (fixedTok Prop r.stage) (payAt (payAt (payAt hps.symm q1) r2) r) hys)
        have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hJ r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt hss.symm r) hms
        have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 hys)
        rw [he2, hp_ev, hs2, truth_germ, truth_germ, truth_germ]
        exact ⟨fun ⟨a, b⟩ => a.and b, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
      have hp2 : IsInternal (A := HFin (n + 1)) (B := IPred I) (fun m => ipredAnd pI (ieval segI m)) := by
        obtain ⟨j0, αI, hI⟩ := obj_single_tok I
        obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload pI).trans (arrTok hI (fixedTok Prop j0)))
        obtain ⟨j1, αN, hN⟩ := obj_single_tok (HFin (n + 1))
        let jm := r1.stage.joint j1
        let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
        let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
        obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload segI).trans
          (arrTok (atStage hN q2) (arrTok (atStage (atStage hI r1) q1) (fixedTok Prop jm))))
        let arr2 : Arr (HFin (n + 1)) (IPred I) :=
          pack (arrTok (atStage (atStage hN q2) r2) (arrTok (atStage (atStage (atStage hI r1) q1) r2) (fixedTok Prop r2.stage)))
            (fun s m a => ps (q1 (r2 s)) a ∧ ss s m a)
        have harr2_pay : payload arr2 = pay r2.stage (fun s m a => ps (q1 (r2 s)) a ∧ ss s m a) := payPack _ _
        refine ⟨arr2, funext fun m => ?_⟩
        apply ipred_ext; intro y; rw [truth_ipredAnd]
        obtain ⟨r1', ms0, hms0⟩ := exists_pay ((tok_payload m).trans (atStage (atStage hN q2) r2))
        obtain ⟨r2', ys, hys0⟩ := exists_pay ((tok_payload y).trans (atStage (atStage (atStage (atStage hI r1) q1) r2) r1'))
        let r := r1'.comp r2'; let ms := fun s => ms0 (r2' s)
        have hms : payload m = pay r.stage ms := payAt hms0.symm r2'
        have hys : payload y = pay r.stage ys := hys0.symm
        have he1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt harr2_pay r) hms
        have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 hys)
        have hp_ev := fixedPay (evalPay (fixedTok Prop r.stage) (payAt (payAt (payAt hps.symm q1) r2) r) hys)
        have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hI r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt hss.symm r) hms
        have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 hys)
        rw [he2, hp_ev, hs2, truth_germ, truth_germ, truth_germ]
        exact ⟨fun ⟨a, b⟩ => a.and b, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
      have smN1 : G.Small (HFin (n + 1)) :=
        ⟨(finite_fin (n + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mn (mod_one G)⟩
      let Q : Probe := ⟨HFin (n + 1), small_testable smN1⟩
      have hs1 := EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => J)
        (indexPlot_const Q J) (fun _ => κ.arity smJ) (κ.allWire.legal_all A Q) (boxedU_of_internal hp1)
      have hs2 := EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q) (I := fun _ => I)
        (indexPlot_const Q I) (fun _ => κ.arity smI) (κ.allWire.legal_all A Q) (boxedU_of_internal hp2)
      have hc2 := EnginePlot.Coherent.legal_comp (L := κ.toKnobs) (P := Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hs2 ((κ.allArr _ _).legal_all T Q)
      have hsub := EnginePlot.Coherent.legal_hsub (L := κ.toKnobs) (P := Q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hs1 hc2
      have him := C.legal_imageZone (P := Q) (fun _ : Q => Knobs.pi (fun _ : J => A)) (fun _ : Q => A)
        (fun _ : Q => U) (fun q : Q => δ q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all U Q) hsub
      exact C.legal_length (P := Q) (fun _ : Q => A) _ (κ.allWire.legal_all _ Q) him
    have h0_eq : g (hFinZero n) = 0 := by
      have h1 : ipredAnd pI (ieval segI (hFinZero n)) = Knobs.emptyIPred I := by
        apply ipred_ext; intro i; rw [truth_ipredAnd, h0 _ (hFinZero_val n), eq_false (truth_emptyIPred i), and_false]
      have h2 : ipredAnd pJ (ieval segJ (hFinZero n)) = Knobs.emptyIPred J := by
        apply ipred_ext; intro y; rw [truth_ipredAnd, hsegJ, eq_false (truth_emptyIPred y), iff_false]
        rintro ⟨_, ⟨i, hi, _⟩⟩; rw [h0 _ (hFinZero_val n)] at hi; exact truth_emptyIPred i hi
      dsimp only [g, δ]; rw [h1, h2, κ.coherent.subtotal_empty, κ.coherent.subtotal_empty]
      have him0 : C.imageZone U (0 - Knobs.Arr.comp (0 : κ.Arr _ A) T) = C.botZone A := by
        apply C.ext; ext y; rw [C.repr_image, C.repr_bot, AddSubgroup.mem_bot]
        exact ⟨fun ⟨x, _, h⟩ => by rw [C.act_sub_map, C.act_zero_map, C.act_comp, C.act_zero_map, sub_self] at h; exact h.symm,
          fun h => ⟨0, (C.repr ⊤ U).zero_mem, by rw [C.act_sub_map, C.act_zero_map, C.act_comp, C.act_zero_map, sub_self, h]⟩⟩
      rw [him0, zone_length_bot]
    have htel := hsum_hFin_step' mn (f := g) hg_app
    have hdiff : hsum (I := HFin n) (fun k => g (hFinSucc k) - g (hFinCast k)) = 0 := by
      have hfun : (fun k : HFin n => g (hFinSucc k) - g (hFinCast k)) = fun _ => 0 :=
        funext fun k => by rw [hstep_eq k, sub_self]
      rw [hfun, hsum_const ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩ 0, mul_zero]
    rw [hdiff, h0_eq, sub_zero] at htel
    have h1n : ipredAnd pI (ieval segI (hFinLast n)) = pI := by
      apply ipred_ext; intro i; rw [truth_ipredAnd, hn _ (hFinLast_val n), eq_true (truth_fullIPred i), and_true]
    have h2n : ipredAnd pJ (ieval segJ (hFinLast n)) = pJ := by
      apply ipred_ext; intro y; rw [truth_ipredAnd, hsegJ]
      exact ⟨fun h => h.1, fun hp => ⟨hp, by
        obtain ⟨i, rfl⟩ := hsupp y hp
        exact ⟨i, by rw [hn _ (hFinLast_val n)]; exact truth_fullIPred i, rfl⟩⟩⟩
    have hgn : C.length (C.imageZone U (Knobs.subtotal A pJ - Knobs.Arr.comp (Knobs.subtotal A pI) T)) -
        C.length (C.botZone A) = 0 := by
      rw [zone_length_bot, sub_zero]
      have h1 : g (hFinLast n) = 0 := htel.symm
      dsimp only [g, δ] at h1; rwa [h1n, h2n] at h1
    have hdet := (C.detect ⊤ (C.botZone A) _ (fun y hy => by rw [C.repr_bot] at hy; exact hy ▸ (C.repr ⊤ _).zero_mem)).mpr
      (by rw [hgn]; exact much_zero G.v)
    intro x hx
    have hmem := hdet ((C.repr_image U _ _).mpr ⟨x, hx, rfl⟩)
    rw [C.repr_bot, AddSubgroup.mem_bot, C.act_sub_map, sub_eq_zero] at hmem
    exact hmem
  · intro x _
    have hpI : pI = Knobs.emptyIPred I := by apply ipred_ext; intro i; exact (hne ⟨i⟩).elim
    have hpJ : pJ = Knobs.emptyIPred J := by
      apply ipred_ext; intro y; rw [eq_false (truth_emptyIPred y), iff_false]
      intro hp; obtain ⟨i, _⟩ := hsupp y hp; exact hne ⟨i⟩
    rw [hpI, hpJ, κ.coherent.subtotal_empty, κ.coherent.subtotal_empty, C.act_zero_map, C.act_comp, C.act_zero_map]

end Core

end SubtotalOps

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

import Conjectures.Bsd.S1P751XtrLiveScores.M04aSubtotalOps

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Original Depth-1 DP Spectral-Sum Graph (G_trZ, R_tr, Ucut) in pure HXSysGlobal + EngineHxLaws:
   exact reversal symmetry, partition of unity, kernel upper bound, and Z-restricted lift lower bound. -/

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
open SubOps HomOps PiOps SectorOps DpCore SubtotalOps
open scoped Classical

namespace DpGraph

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem nat_lt_pred {I : Obj.{0}} {a b : I → Hy ℕ}
    (ha : IsInternal (A := I) (B := fixed ℕ) a) (hb : IsInternal (A := I) (B := fixed ℕ) b) :
    ∃ q : Arr I (fixed Prop), ∀ i, Truth (ieval q i) ↔ a i < b i := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x < y) ha hb
  refine ⟨q, fun i => ?_⟩
  rw [← congrFun hq i]
  obtain ⟨j, fa, fb, ha', hb'⟩ := hy_pair_germ (a i) (b i)
  rw [← ha', ← hb', hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· < ·)).symm

section Setup
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ}

/-- Helper: `prod_small` for `ProdObj I J`. -/
theorem prod_small {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J) :
    G.Small (ProdObj I J) :=
  haveI : HFinite I := ⟨smI.1⟩
  haveI : HFinite J := ⟨smJ.1⟩
  ⟨(finite_prod (I := I) (J := J)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_prod, real_mul_nat]; exact mod_mul smI.2 smJ.2⟩

/-- Coordinate evaluation `WireMap` `objPow sm V → V` at index `i`. -/
def evalWireMap {I : Obj.{0}} (sm : G.Small I) (X : C.Obj) (i : I) :
    WireMap (objPow sm X) X where
  op := Knobs.eval (fun _ : I => X.wire) i
  n {s p} hp := by
    have hW : LegalFam (fun _ : I => X.wire) := fun Q _ => κ.allWire.legal_all X.wire Q
    have hN : LegalFam (fun _ : I => X.num) := fun Q _ => (C.zoneAll _).legal_all X.num Q
    have htop : C.imageZone (objPow sm X).num (Knobs.eval (fun _ : I => X.wire) i) ≤ X.num := by
      apply subzone_top; intro y hy
      obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
      dsimp only [objPow, HXSysGlobal.Obj.pi] at hx
      rw [HXSysGlobal.Obj.piNum_eq sm (fun _ : I => X) (HXSysGlobal.Obj.legal_const X)] at hx
      exact ((C.repr_pi (s := ⊤) sm sm hW hN x).mp hx) i
    exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)
  d {s p} hp := by
    have hW : LegalFam (fun _ : I => X.wire) := fun Q _ => κ.allWire.legal_all X.wire Q
    have hD : LegalFam (fun _ : I => X.den) := fun Q _ => (C.zoneAll _).legal_all X.den Q
    have htop : C.imageZone (objPow sm X).den (Knobs.eval (fun _ : I => X.wire) i) ≤ X.den := by
      apply subzone_top; intro y hy
      obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
      dsimp only [objPow, HXSysGlobal.Obj.pi] at hx
      rw [HXSysGlobal.Obj.piDen_eq sm (fun _ : I => X) (HXSysGlobal.Obj.legal_const X)] at hx
      exact ((C.repr_pi (s := ⊤) sm sm hW hD x).mp hx) i
    exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)

/-- `Knobs.subtotal` as a `WireMap` `objPow sm X → X`. -/
def subtotalWireMap {I : Obj.{0}} (sm : G.Small I) (X : C.Obj) (p : IPred I) :
    WireMap (objPow sm X) X where
  op := Knobs.subtotal X.wire p
  n {s x} hx := by
    have hle := zone_image_subtotal_mask_le sm (fun Q _ => (C.zoneAll _).legal_all X.num Q) p X.num (fun _ _ => le_rfl)
    have hmem : x ∈ C.repr s (C.piZone sm (fun _ : I => X.num)) := by
      rwa [← piNum_eq sm (fun _ : I => X) (HXSysGlobal.Obj.legal_const X)]
    exact hle s ((C.repr_image _ _ _).mpr ⟨x, hmem, rfl⟩)
  d {s x} hx := by
    have hle := zone_image_subtotal_mask_le sm (fun Q _ => (C.zoneAll _).legal_all X.den Q) p X.den (fun _ _ => le_rfl)
    have hmem : x ∈ C.repr s (C.piZone sm (fun _ : I => X.den)) := by
      rwa [← piDen_eq sm (fun _ : I => X) (HXSysGlobal.Obj.legal_const X)]
    exact hle s ((C.repr_image _ _ _).mpr ⟨x, hmem, rfl⟩)

/-- `Knobs.tuple` of a legal family of `WireMap`s `X → Y` into `objPow sm Y`. -/
def tupleWireMap {I : Obj.{0}} (sm : G.Small I) {X Y : C.Obj}
    (f : I → WireMap X Y) (hf : LegalFam (fun i => (f i).op)) :
    WireMap X (objPow sm Y) where
  op := Knobs.tuple (fun i => (f i).op)
  n {s p} hp := by
    letI : κ.Ar I := κ.arity sm
    have hW : LegalFam (fun _ : I => Y.wire) := fun Q _ => κ.allWire.legal_all Y.wire Q
    have hN : LegalFam (fun _ : I => Y.num) := fun Q _ => (C.zoneAll _).legal_all Y.num Q
    have htop : C.imageZone X.num (Knobs.tuple (fun i => (f i).op)) ≤ (objPow sm Y).num := by
      apply subzone_top; intro y hy
      obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
      dsimp only [objPow, HXSysGlobal.Obj.pi]
      rw [HXSysGlobal.Obj.piNum_eq sm (fun _ : I => Y) (HXSysGlobal.Obj.legal_const Y),
        C.repr_pi (s := ⊤) sm sm hW hN]
      intro i
      rw [← C.act_comp, κ.coherent.eval_tuple hW hf]
      exact (f i).n hx
    exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)
  d {s p} hp := by
    letI : κ.Ar I := κ.arity sm
    have hW : LegalFam (fun _ : I => Y.wire) := fun Q _ => κ.allWire.legal_all Y.wire Q
    have hD : LegalFam (fun _ : I => Y.den) := fun Q _ => (C.zoneAll _).legal_all Y.den Q
    have htop : C.imageZone X.den (Knobs.tuple (fun i => (f i).op)) ≤ (objPow sm Y).den := by
      apply subzone_top; intro y hy
      obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
      dsimp only [objPow, HXSysGlobal.Obj.pi]
      rw [HXSysGlobal.Obj.piDen_eq sm (fun _ : I => Y) (HXSysGlobal.Obj.legal_const Y),
        C.repr_pi (s := ⊤) sm sm hW hD]
      intro i
      rw [← C.act_comp, κ.coherent.eval_tuple hW hf]
      exact (f i).d hx
    exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)

theorem tupleWireMap_eval {I : Obj.{0}} (sm : G.Small I) {X Y : C.Obj}
    (f : I → WireMap X Y) (hf : LegalFam (fun i => (f i).op)) (i : I) {s : Obs G} (x : X.El s) :
    (evalWireMap sm Y i).hom ((tupleWireMap sm f hf).hom x) = (f i).hom x := by
  letI : κ.Ar I := κ.arity sm
  have hW : LegalFam (fun _ : I => Y.wire) := fun Q _ => κ.allWire.legal_all Y.wire Q
  obtain ⟨p, hp, rfl⟩ := view_exists x
  change Y.view (C.act (Knobs.eval _ i) (C.act (Knobs.tuple (fun j => (f j).op)) p)) _ =
    Y.view (C.act (f i).op p) _
  exact view_eq_iff.mpr (by rw [← C.act_comp, κ.coherent.eval_tuple hW hf, sub_self]; exact (C.repr s Y.den).zero_mem)

/-- Difference of two `WireMap`s `X → Y`. -/
def subWireMap {X Y : C.Obj} (f g : WireMap X Y) : WireMap X Y where
  op := f.op - g.op
  n {s p} hp := by rw [C.act_sub_map]; exact (C.repr s Y.num).sub_mem (f.n hp) (g.n hp)
  d {s p} hp := by rw [C.act_sub_map]; exact (C.repr s Y.den).sub_mem (f.d hp) (g.d hp)

theorem subWireMap_apply {X Y : C.Obj} (f g : WireMap X Y) {s : Obs G} (x : X.El s) :
    (subWireMap f g).hom x = f.hom x - g.hom x := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  change Y.view (C.act (f.op - g.op) p) _ = Y.view (C.act f.op p - C.act g.op p) _
  exact view_eq_iff.mpr (by rw [C.act_sub_map, sub_self]; exact (C.repr s Y.den).zero_mem)

/-- Single-step spectral decomposition of `Z` into `⋁_{v ∈ ZSeg (-R) R} (Z ⊓ S.E k v)`
    with leak at most `S.stepPortsErr Z k`. -/
theorem step_spectral_decomp (S : CutSeq V N R) (Z : V.Sub) (k : HFin N) :
    subLeak Z (subJoin S.smV (fun v => Z ⊓ S.E k v) (by
      intro Q u
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
        (fun _ => Z.zone) (fun q => (S.E k (ieval u q)).zone)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) (S.legal_E k Q u)
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q))) ≤ S.stepPortsErr Z k := by
  let len := zsegLen (-R) R
  have mlen : G.Mod (hnatToReal len) := by
    have := S.smV.2
    change G.Mod (hnatToReal (hcard (HFin len))) at this
    rwa [card_fin] at this
  have hZE : LegalFam (fun v : ZSeg (-R) R => (Z ⊓ S.E k v).zone) := by
    intro Q u
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
      (fun _ => Z.zone) (fun q => (S.E k (ieval u q)).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) (S.legal_E k Q u)
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  -- For `t : HFin (len + 1)`, define `J t := (Z ⊓ S.A k (-R + t)) ⊔ subJoin_{v < t} (Z ⊓ S.E k v)`!
  -- At `t = 0`: `J 0 = Z ⊓ S.A k (-R) = Z ⊓ ⊤ = Z`.
  -- At `t = len`: `-R + len = R + 1 > R`, so `S.A k (R + 1) = ⊥`, hence `J len = subJoin_v (Z ⊓ S.E k v)`.
  -- At step `v : ZSeg (-R) R`: `J (v + 1) = (Z ⊓ S.A k (val v + 1)) ⊔ (Z ⊓ S.E k v) ⊔ subJoin_{u < v} ...`,
  -- and by `spectral_step_leak`: `subLeak (Z ⊓ S.A k (val v)) ((Z ⊓ S.A k (val v + 1)) ⊔ (Z ⊓ S.E k v)) ≤ portsLeak Z (S.A k (val v + 1)) (S.A' k (-val v))`!
  -- So `dim (J v) - dim (J (v + 1)) ≤ subLeak (J v) (J (v + 1)) ≤ portsLeak Z (S.A k (val v + 1)) (S.A' k (-val v))`!
  have hpref_leg (m : Hy ℕ) : LegalFam (fun v : ZSeg (-R) R => (if hval v < m then Z ⊓ S.E k v else ⊥).zone) := by
    convert legalFam_ite_sub (nat_lt_pred (hval_internal len) (internalConst (ZSeg (-R) R) (B := fixed ℕ) m))
      hZE (legalFam_const_sub ⊥)
  let prefJoin : Hy ℕ → V.Sub := fun m =>
    subJoin S.smV (fun v : ZSeg (-R) R => if hval v < m then Z ⊓ S.E k v else ⊥) (hpref_leg m)
  let J : HFin (len + 1) → V.Sub := fun t =>
    (Z ⊓ S.A k (-R + hnatToInt (hval t))) ⊔ prefJoin (hval t)
  have hJ_le : ∀ t, J t ≤ Z := fun t =>
    sup_le inf_le_left (subJoin_le S.smV fun v => by split_ifs <;> [exact inf_le_left; exact bot_le])
  have hJ0 : J (hFinZero len) = Z := by
    dsimp only [J]
    rw [hFinZero_val len]
    have hz : hnatToInt (0 : Hy ℕ) = 0 := by
      change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std, Int.ofNat_zero]
    rw [hz, add_zero, S.low k (-R) le_rfl, inf_top_eq]
    have hp0 : prefJoin 0 = ⊥ := by
      apply bot_unique; apply subJoin_le S.smV; intro v
      have hnot : ¬ (hval v < 0) := by
        intro hlt; obtain ⟨j, fv, hfv⟩ := hy_single_germ (hval v)
        rw [← hfv, show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hlt
        exact (Eventually.exists (((hyPred₂_iff (· < ·)).mp hlt).mono fun _ h => Nat.not_lt_zero _ h)).choose_spec
      rw [ite_eq_right hnot]
    rw [hp0, sup_bot_eq]
  have hJlen : J (hFinLast len) = subJoin S.smV (fun v => Z ⊓ S.E k v) hZE := by
    dsimp only [J]
    rw [hFinLast_val len]
    have hgt : R < -R + hnatToInt len := by
      obtain ⟨j, fR, hfR⟩ := hy_single_germ R
      have hnn := S.nnR
      have hnn' : ∀ᶠ s in base j, 0 ≤ fR s := by
        rw [← hfR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
        exact (hyPred₂_iff (· ≤ ·)).mp hnn
      dsimp only [len]; rw [← hfR, zsegLen]
      change germ j fR < hyMap (fun z : ℤ => -z) (germ j fR) +
        hyMap (fun n : ℕ => (n : ℤ)) (hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fR)) (germ j fR))
      rw [hyMap_germ, hyMap₂_germ, hyMap_germ]
      change germ j fR < hyMap₂ (fun a b : ℤ => a + b) _ _
      rw [hyMap₂_germ]
      exact (hyPred₂_iff (· < ·)).mpr (hnn'.mono fun s hs => by
        rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [S.high k _ hgt, inf_bot_eq, bot_sup_eq]
    apply le_antisymm
    · apply subJoin_le S.smV; intro v; split_ifs
      · exact le_subJoin S.smV (fun u => Z ⊓ S.E k u) hZE v
      · exact bot_le
    · apply subJoin_le S.smV; intro v
      have hlt : hval v < len := hFin_val_lt v
      have h1 := le_subJoin S.smV (fun u : ZSeg (-R) R => if hval u < len then Z ⊓ S.E k u else ⊥) (hpref_leg len) v
      rwa [ite_eq_left hlt] at h1
  -- Step inequality: `J (hFinCast v).dim - J (hFinSucc v).dim ≤ portsLeak Z (S.A k (val v + 1)) (S.A' k (-val v))`
  have hstep_le (v : ZSeg (-R) R) :
      (J (hFinCast v)).dim - (J (hFinSucc v)).dim ≤
      portsLeak Z (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v)) := by
    have hpref_step : prefJoin (hval v + 1) = prefJoin (hval v) ⊔ (Z ⊓ S.E k v) := by
      apply le_antisymm
      · apply subJoin_le S.smV; intro u; split_ifs with hlt
        · have hle : hval u ≤ hval v := nat_le_of_lt_succ hlt
          rcases hle.lt_or_eq with h1 | h1
          · exact ((le_subJoin S.smV _ _ u).trans le_sup_left).trans' (by rw [ite_eq_left h1])
          · have huv : u = v := hFin_val_inj h1
            rw [huv]; exact le_sup_right
        · exact bot_le
      · refine sup_le (subJoin_le S.smV fun u => ?_) ?_
        · split_ifs with h1
          · have h2 : hval u < hval v + 1 := h1.trans (by
              obtain ⟨j, fv, hfv⟩ := hy_single_germ (hval v)
              rw [← hfv, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
              change germ j fv < hyMap₂ (fun a b : ℕ => a + b) (germ j fv) (germ j (fun _ => 1))
              rw [hyMap₂_germ]
              exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => Nat.lt_succ_self _))
            have h3 := le_subJoin S.smV (fun w : ZSeg (-R) R => if hval w < hval v + 1 then Z ⊓ S.E k w else ⊥) (hpref_leg (hval v + 1)) u
            rwa [ite_eq_left h2] at h3
          · exact bot_le
        · have h2 : hval v < hval v + 1 := by
            obtain ⟨j, fv, hfv⟩ := hy_single_germ (hval v)
            rw [← hfv, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
            change germ j fv < hyMap₂ (fun a b : ℕ => a + b) (germ j fv) (germ j (fun _ => 1))
            rw [hyMap₂_germ]
            exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => Nat.lt_succ_self _)
          have h3 := le_subJoin S.smV (fun w : ZSeg (-R) R => if hval w < hval v + 1 then Z ⊓ S.E k w else ⊥) (hpref_leg (hval v + 1)) v
          rwa [ite_eq_left h2] at h3
    have hsucc_eq : -R + hnatToInt (hval v + 1) = ZSeg.val v + 1 := by
      unfold ZSeg.val
      obtain ⟨j, fv, hfv⟩ := hy_single_germ (hval v)
      have h1 : hnatToInt (hval v + 1) = hnatToInt (hval v) + 1 := by
        rw [← hfv, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm,
          show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
        change hyMap (fun n : ℕ => (n : ℤ)) (hyMap₂ (fun a b : ℕ => a + b) (germ j fv) (germ j (fun _ => 1))) =
          hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun n : ℕ => (n : ℤ)) (germ j fv)) (germ j (fun _ => 1))
        rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => Int.natCast_add _ 1)
      rw [h1]; ring
    have hcast_eq : -R + hnatToInt (hval v) = ZSeg.val v := rfl
    have hsp := spectral_step_leak Z (S.A k (ZSeg.val v)) (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v))
      (S.anti k (by
        obtain ⟨j, fv, hfv⟩ := hy_single_germ (ZSeg.val v)
        rw [← hfv, show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
        change germ j fv ≤ hyMap₂ (fun a b : ℤ => a + b) (germ j fv) (germ j (fun _ => 1))
        rw [hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by omega)))
    -- Note `J (hFinCast v) = (Z ⊓ S.A k (val v)) ⊔ prefJoin (hval v)` and
    -- `J (hFinSucc v) = (Z ⊓ S.A k (val v + 1)) ⊔ (Z ⊓ S.E k v) ⊔ prefJoin (hval v)`!
    have hJ1 : J (hFinCast v) = (Z ⊓ S.A k (ZSeg.val v)) ⊔ prefJoin (hval v) := by
      dsimp only [J]; rw [hFinCast_val v, hcast_eq]
    have hJ2 : J (hFinSucc v) = ((Z ⊓ S.A k (ZSeg.val v + 1)) ⊔ (Z ⊓ S.E k v)) ⊔ prefJoin (hval v) := by
      dsimp only [J]; rw [hFinSucc_val v, hsucc_eq, hpref_step]; ac_rfl
    have hle_diff : (J (hFinCast v)).dim - (J (hFinSucc v)).dim ≤ subLeak (J (hFinCast v)) (J (hFinSucc v)) := by
      unfold subLeak; linarith [sub_dim_mono (inf_le_right : J (hFinCast v) ⊓ J (hFinSucc v) ≤ J (hFinSucc v))]
    have hlk : subLeak (J (hFinCast v)) (J (hFinSucc v)) ≤
        subLeak (Z ⊓ S.A k (ZSeg.val v)) ((Z ⊓ S.A k (ZSeg.val v + 1)) ⊔ (Z ⊓ S.E k v)) := by
      rw [hJ1, hJ2]
      have hsup_lk := subLeak_sup_le (Z ⊓ S.A k (ZSeg.val v)) (prefJoin (hval v))
        ((Z ⊓ S.A k (ZSeg.val v + 1)) ⊔ (Z ⊓ S.E k v)) (prefJoin (hval v))
      simpa only [subLeak_self, add_zero] using hsup_lk
    exact (hle_diff.trans hlk).trans hsp
  -- Telescope `t ↦ -(J t).dim` from `0` to `len` via `hsum_hFin_step`!
  have hJ_leg : LegalFam (fun t : HFin (len + 1) => (J t).zone) := by
    intro Q u
    have hA_leg : C.zoneSpace.plot (I := Q) (fun q => Law.code (S.A k (-R + hnatToInt (hval (ieval u q)))).zone) := by
      have hint : IsInternal (A := Q.obj) (B := fixed ℤ) (fun q => -R + hnatToInt (hval (ieval u q))) := by
        obtain ⟨j, fR, hfR⟩ := hy_single_germ R
        have hlen1 : len + 1 = germ j (fun s => (fR s - (-fR s) + 1).toNat + 1) := by
          dsimp only [len]; rw [← hfR, zsegLen, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
          change hyMap₂ (fun a b : ℕ => a + b) (hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fR)) (germ j fR)) (germ j (fun _ => 1)) = _
          rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]
        obtain ⟨jQ, αQ, hQ⟩ := obj_single_tok Q.obj
        let jm := jQ.joint j
        let q1 := Reidx.grow (Stage.le_joint_left jQ j)
        let q2 := Reidx.grow (Stage.le_joint_right jQ j)
        obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage hQ q1) (fin_token (reindexNat hlen1 q2))))
        let f_int : Arr Q.obj (fixed ℤ) :=
          pack (arrTok (atStage (atStage hQ q1) r) (fixedTok ℤ r.stage))
            (fun s x => -fR (q2 (r s)) + ((us s x).val : ℤ))
        have hf_pay : payload f_int = pay r.stage (fun s x => -fR (q2 (r s)) + ((us s x).val : ℤ)) := payPack _ _
        refine ⟨f_int, funext fun q => ?_⟩
        obtain ⟨p, qs, hqs⟩ := exists_pay ((tok_payload q).trans (atStage (atStage hQ q1) r))
        have e1 := fixedPay (evalPay (fixedTok ℤ p.stage) (payAt hf_pay p) hqs.symm)
        have e2 := evalPay (atStage (fin_token (reindexNat hlen1 q2)) (r.comp p)) (payAt hus.symm p) hqs.symm
        have hv := valPay (reindexNat (reindexNat hlen1 q2) (r.comp p)) e2
        rw [e1, hv, hnatToInt, hyMap_germ, reindexGerm hfR.symm (q2.comp (r.comp p))]
        change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ p.stage _)) (germ p.stage _) = _
        rw [hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
      exact S.legalA Q (fun _ => k) _ (internalConst Q.obj k) hint
    have hZA_leg : C.zoneSpace.plot (I := Q) (fun q => Law.code (Z ⊓ S.A k (-R + hnatToInt (hval (ieval u q)))).zone) := by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
        (fun _ => Z.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        ((C.zoneAll _).legal_all _ Q) hA_leg
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have hP_leg : C.zoneSpace.plot (I := Q) (fun q => Law.code (prefJoin (hval (ieval u q))).zone) := by
      have hpi : C.zoneSpace.plot (I := Q) (fun q => Law.code
          (C.piZone S.smV (A := fun _ : ZSeg (-R) R => V.wire)
            (fun v => (if hval v < hval (ieval u q) then Z ⊓ S.E k v else (⊥ : V.Sub)).zone))) := by
        apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (ZSeg (-R) R)) (fun _ => S.smV)
        · intro P _ _ _; exact κ.allWire.legal_all V.wire P
        · intro P v' k' hk'
          by_cases hne : Nonempty P
          · obtain ⟨p0⟩ := hne
            obtain ⟨ka, hka⟩ := hk'.2 p0 (fun _ => rfl)
            have hkeq : ∀ p : P, k' p = ieval ka p := fun p => payload_inj (hka p)
            have hZE' : C.zoneSpace.plot (I := P) (fun p => Law.code (Z ⊓ S.E k (k' p)).zone) := by
              have : (fun p : P => Law.code (Z ⊓ S.E k (k' p)).zone) =
                  fun p => Law.code (Z ⊓ S.E k (ieval ka p)).zone := funext fun p => by rw [hkeq p]
              rw [this]; exact hZE P ka
            have hk_int : IsInternal (A := P.obj) (B := fixed ℕ) (fun p => hval (k' p)) := by
              have : (fun p : P => hval (k' p)) = fun p => hval (ieval ka p) := funext fun p => by rw [hkeq p]
              rw [this]; exact internalComp (hval_internal len) ⟨ka, rfl⟩
            have hu_int : IsInternal (A := P.obj) (B := fixed ℕ) (fun p => hval (ieval u (ieval v' p))) :=
              internalComp (hval_internal (len + 1)) (internalComp ⟨u, rfl⟩ ⟨v', rfl⟩)
            obtain ⟨qlt, hqlt⟩ := nat_lt_pred hk_int hu_int
            exact C.zoneSpace.patch qlt hZE' ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
              (fun p hp => by dsimp only; rw [ite_eq_left ((hqlt p).mp hp)])
              (fun p hp => by dsimp only; rw [ite_eq_right (fun h => hp ((hqlt p).mpr h))])
          · exact C.zoneSpace.empty hne _
      have hprod := C.legal_prodZone (fun _ => Knobs.pi (fun _ : ZSeg (-R) R => V.wire)) (fun _ => V.wire)
        _ (fun _ => V.num) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hpi ((C.zoneAll _).legal_all _ Q)
      have hinfProd := C.legal_prodZone
        (fun _ => Knobs.prod (Knobs.pi (fun _ : ZSeg (-R) R => V.wire)) V.wire)
        (fun _ => Knobs.prod (Knobs.pi (fun _ : ZSeg (-R) R => V.wire)) V.wire)
        (fun _ => (codiagHom S.smV V).graph.zone) _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hprod
      have hcut := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (Knobs.pi (fun _ : ZSeg (-R) R => V.wire)) V.wire))
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hinfProd ((κ.allArr _ _).legal_all _ Q)
      have hleft := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hcut ((κ.allArr _ _).legal_all _ Q)
      have him := C.legal_imageZone _ _ _ (fun _ => Knobs.snd (Knobs.pi (fun _ : ZSeg (-R) R => V.wire)) V.wire)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hleft ((κ.allArr _ _).legal_all _ Q)
      convert him using 1; funext q; congr 1; exact Hom.image_zone (codiagHom S.smV V) _
    have hprod := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hZA_leg hP_leg
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod
      ((κ.allArr _ _).legal_all _ Q)
  have smLen1 : G.Small (HFin (len + 1)) :=
    ⟨(finite_fin (len + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mlen (mod_one G)⟩
  have hJ_app : ∃ u, Approx (fun t => (J t).dim) u := approx_dim_of_legal (small_testable smLen1) hJ_leg
  have htel := hsum_hFin_step' mlen (f := fun t => -(J t).dim) (by
    obtain ⟨w, hw⟩ := approx_sub (approx_const (HFin (len + 1)) (0 : G.R)) hJ_app
    exact ⟨w, fun t => by simpa only [zero_sub] using hw t⟩)
  have hlhs : -(J (hFinLast len)).dim - -(J (hFinZero len)).dim =
      subLeak Z (subJoin S.smV (fun v => Z ⊓ S.E k v) hZE) := by
    rw [hJ0, hJlen]
    have hle : subJoin S.smV (fun v => Z ⊓ S.E k v) hZE ≤ Z := subJoin_le S.smV fun _ => inf_le_left
    unfold subLeak
    rw [inf_of_le_right hle]; ring
  rw [hlhs] at htel
  rw [← htel]
  -- Pointwise compare summands with `hsum_le`!
  have hstep_app : ∃ u, Approx (fun v : ZSeg (-R) R => -(J (hFinSucc v)).dim - -(J (hFinCast v)).dim) u := by
    obtain ⟨w, hw⟩ := approx_sub (approx_comp hJ_app (hFinCast_internal len)) (approx_comp hJ_app (hFinSucc_internal len))
    exact ⟨w, fun v => by simpa only [neg_sub_neg] using hw v⟩
  exact hsum_le S.smV hstep_app (S.portsLeak_V_approx Z k) fun v => by
    rw [neg_sub_neg]; exact hstep_le v

/-- Kernel bound for `codiagHom S.smV V` restricted to `∏_v S.E k v`: at most `2 * S.stepCompErr k`. -/
theorem step_ker_dim_le (S : CutSeq V N R) (k : HFin N) :
    (subPi S.smV (HXSysGlobal.Obj.legal_const V) (S.E k) (S.legal_E k) ⊓ ker (codiagHom S.smV V)).dim ≤
      2 * S.stepCompErr k := by
  have hr := dim_inf_ker_add_image (codiagHom S.smV V) (subPi S.smV (HXSysGlobal.Obj.legal_const V) (S.E k) (S.legal_E k))
  rw [subPi_dim] at hr
  -- 1. Lower bound on `image.dim = (subJoin_v (S.E k v)).dim ≥ V.dim - stepCompErr k`
  have him_ge : V.dim - S.stepCompErr k ≤ (subJoin S.smV (S.E k) (S.legal_E k)).dim := by
    have h1 := step_spectral_decomp S ⊤ k
    have heq : subJoin S.smV (fun v => (⊤ : V.Sub) ⊓ S.E k v) (legalFam_inf_sub (legalFam_const_sub ⊤) (S.legal_E k)) =
        subJoin S.smV (S.E k) (S.legal_E k) := by
      apply le_antisymm
      · apply subJoin_le S.smV; intro v; rw [top_inf_eq]; exact le_subJoin S.smV (S.E k) (S.legal_E k) v
      · apply subJoin_le S.smV; intro v
        have := le_subJoin S.smV (fun u => (⊤ : V.Sub) ⊓ S.E k u) (legalFam_inf_sub (legalFam_const_sub ⊤) (S.legal_E k)) v
        rwa [top_inf_eq] at this
    rw [heq, top_subLeak] at h1
    have hle_err : S.stepPortsErr ⊤ k ≤ S.stepCompErr k := S.stepPortsErr_top_le_compErr k
    linarith
  -- 2. Upper bound on `∑_v dim (S.E k v) ≤ V.dim + stepCompErr k` via `spectral_slice_dim_le` + telescoping!
  have hsum_le_V : hsum (I := ZSeg (-R) R) (fun v => (S.E k v).dim) ≤ V.dim + S.stepCompErr k := by
    let len := zsegLen (-R) R
    have mlen : G.Mod (hnatToReal len) := by
      have := S.smV.2
      change G.Mod (hnatToReal (hcard (HFin len))) at this
      rwa [card_fin] at this
    have hA_leg : LegalFam (fun t : HFin (len + 1) => (S.A k (-R + hnatToInt (hval t))).zone) := fun Q u => by
      have hint : IsInternal (A := Q.obj) (B := fixed ℤ) (fun q => -R + hnatToInt (hval (ieval u q))) := by
        obtain ⟨j, fR, hfR⟩ := hy_single_germ R
        have hlen1 : len + 1 = germ j (fun s => (fR s - (-fR s) + 1).toNat + 1) := by
          dsimp only [len]; rw [← hfR, zsegLen, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
          change hyMap₂ (fun a b : ℕ => a + b) (hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fR)) (germ j fR)) (germ j (fun _ => 1)) = _
          rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]
        obtain ⟨jQ, αQ, hQ⟩ := obj_single_tok Q.obj
        let jm := jQ.joint j
        let q1 := Reidx.grow (Stage.le_joint_left jQ j)
        let q2 := Reidx.grow (Stage.le_joint_right jQ j)
        obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage hQ q1) (fin_token (reindexNat hlen1 q2))))
        let f_int : Arr Q.obj (fixed ℤ) :=
          pack (arrTok (atStage (atStage hQ q1) r) (fixedTok ℤ r.stage))
            (fun s x => -fR (q2 (r s)) + ((us s x).val : ℤ))
        have hf_pay : payload f_int = pay r.stage (fun s x => -fR (q2 (r s)) + ((us s x).val : ℤ)) := payPack _ _
        refine ⟨f_int, funext fun q => ?_⟩
        obtain ⟨p, qs, hqs⟩ := exists_pay ((tok_payload q).trans (atStage (atStage hQ q1) r))
        have e1 := fixedPay (evalPay (fixedTok ℤ p.stage) (payAt hf_pay p) hqs.symm)
        have e2 := evalPay (atStage (fin_token (reindexNat hlen1 q2)) (r.comp p)) (payAt hus.symm p) hqs.symm
        have hv := valPay (reindexNat (reindexNat hlen1 q2) (r.comp p)) e2
        rw [e1, hv, hnatToInt, hyMap_germ, reindexGerm hfR.symm (q2.comp (r.comp p))]
        change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ p.stage _)) (germ p.stage _) = _
        rw [hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
      exact S.legalA Q (fun _ => k) _ (internalConst Q.obj k) hint
    have smLen1 : G.Small (HFin (len + 1)) :=
      ⟨(finite_fin (len + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mlen (mod_one G)⟩
    have hA_app : ∃ u, Approx (fun t => (S.A k (-R + hnatToInt (hval t))).dim) u :=
      approx_dim_of_legal (small_testable smLen1) hA_leg
    have htel := hsum_hFin_step' mlen (f := fun t => -(S.A k (-R + hnatToInt (hval t))).dim) (by
      obtain ⟨w, hw⟩ := approx_sub (approx_const (HFin (len + 1)) (0 : G.R)) hA_app
      exact ⟨w, fun t => by simpa only [zero_sub] using hw t⟩)
    have hA0 : S.A k (-R + hnatToInt (hval (hFinZero len))) = ⊤ := by
      rw [hFinZero_val len, show hnatToInt (0 : Hy ℕ) = 0 from by
        change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std, Int.ofNat_zero], add_zero]
      exact S.low k (-R) le_rfl
    have hAlen : S.A k (-R + hnatToInt (hval (hFinLast len))) = ⊥ := by
      rw [hFinLast_val len]
      apply S.high k
      obtain ⟨j, fR, hfR⟩ := hy_single_germ R
      have hnn := S.nnR
      have hnn' : ∀ᶠ s in base j, 0 ≤ fR s := by
        rw [← hfR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
        exact (hyPred₂_iff (· ≤ ·)).mp hnn
      dsimp only [len]; rw [← hfR, zsegLen]
      change germ j fR < hyMap (fun z : ℤ => -z) (germ j fR) +
        hyMap (fun n : ℕ => (n : ℤ)) (hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fR)) (germ j fR))
      rw [hyMap_germ, hyMap₂_germ, hyMap_germ]
      change germ j fR < hyMap₂ (fun a b : ℤ => a + b) _ _
      rw [hyMap₂_germ]
      exact (hyPred₂_iff (· < ·)).mpr (hnn'.mono fun s hs => by
        rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [hA0, hAlen, sub_bot_dim, sub_top_dim, neg_zero, zero_sub, neg_neg] at htel
    have hdiff_app : ∃ u, Approx (fun v : ZSeg (-R) R =>
        -(S.A k (-R + hnatToInt (hval (hFinSucc v)))).dim - -(S.A k (-R + hnatToInt (hval (hFinCast v)))).dim) u := by
      obtain ⟨w, hw⟩ := approx_sub (approx_comp hA_app (hFinCast_internal len)) (approx_comp hA_app (hFinSucc_internal len))
      exact ⟨w, fun v => by simpa only [neg_sub_neg] using hw v⟩
    have hcomp_app := S.compErr_V_approx k
    rw [← htel, CutSeq.stepCompErr, ← hsum_add S.smV hdiff_app hcomp_app]
    have hrhs_app := approx_add hdiff_app hcomp_app
    exact hsum_le S.smV (approx_dim_of_legal (small_testable S.smV) (S.legal_E k)) hrhs_app fun v => by
      have hsucc : -R + hnatToInt (hval (hFinSucc v)) = ZSeg.val v + 1 := by
        rw [hFinSucc_val v]; unfold ZSeg.val
        obtain ⟨j, fv, hfv⟩ := hy_single_germ (hval v)
        have h1 : hnatToInt (hval v + 1) = hnatToInt (hval v) + 1 := by
          rw [← hfv, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm,
            show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
          change hyMap (fun n : ℕ => (n : ℤ)) (hyMap₂ (fun a b : ℕ => a + b) _ _) =
            hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun n : ℕ => (n : ℤ)) _) _
          rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
          exact germ_eq.mpr (Eventually.of_forall fun _ => Int.natCast_add _ 1)
        rw [h1]; ring
      have hcast : -R + hnatToInt (hval (hFinCast v)) = ZSeg.val v := by rw [hFinCast_val v]; rfl
      have hle1 : ZSeg.val v ≤ ZSeg.val v + 1 := by
        obtain ⟨j, fv, hfv⟩ := hy_single_germ (ZSeg.val v)
        rw [← hfv, show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
        change germ j fv ≤ hyMap₂ (fun a b : ℤ => a + b) _ _
        rw [hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by omega)
      rw [hsucc, hcast, neg_sub_neg]
      exact spectral_slice_dim_le (S.A k (ZSeg.val v)) (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v))
        (S.anti k hle1)
  change _ + (subJoin S.smV (S.E k) (S.legal_E k)).dim = _ at hr
  linarith

end Setup

end DpGraph

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

import Conjectures.Bsd.S1P751XtrLiveScores.M06dLabSliceAndProject

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Stack closure (`Iso.ofGraphTop`, `Stack.iso`, `Stack.sector`, `Stack.power`),
   Player dials (`Deep`, `catchMax`, `δ`, `clip`, `J`, `N`, `K`, `rawRad`, `atomRad`,
   `live`, `spare`, `rev`), and `Play/Screen` (`tilt`, `Cloudy`, `screen`, `Solid`,
   `Solid.project`). -/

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
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open W3.XTR (hpermApply Bit)
open W1.ScaleSeq (Q QN Qbits)
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open scoped Classical

/-! ## 1. `Stack` Closure via `subzone_top` (`Iso.ofGraphTop`, `Stack.iso`, `Stack.sector`, `Stack.power`) -/

namespace StackOps

section GraphLift
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ}

def iso_refl (X : C.Obj) : Iso X X where
  hom := Hom.descend X X (Knobs.id X.wire)
    (fun {_ _} h => by rwa [C.act_id])
    (fun {_ _} h => by rwa [C.act_id])
  bijective := ⟨fun _ x y h => by
      obtain ⟨p, hp, rfl⟩ := view_exists x
      obtain ⟨q, hq, rfl⟩ := view_exists y
      change X.view (C.act (Knobs.id X.wire) p) _ = X.view (C.act (Knobs.id X.wire) q) _ at h
      rw [view_eq_iff, C.act_id, C.act_id] at h
      exact view_eq_iff.mpr h,
    fun _ y => by
      obtain ⟨q, hq, rfl⟩ := view_exists y
      refine ⟨X.view q hq, ?_⟩
      change X.view (C.act (Knobs.id X.wire) q) _ = X.view q hq
      rw [view_eq_iff, C.act_id, sub_self]
      exact (C.repr _ X.den).zero_mem⟩

def iso_trans {X Y Z : C.Obj} (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z where
  hom := e₂.hom.comp e₁.hom
  bijective := ⟨fun _ _ _ h => e₁.bijective.1 (e₂.bijective.1 h),
    fun _ z => by
      obtain ⟨y, hy⟩ := e₂.bijective.2 z
      obtain ⟨x, hx⟩ := e₁.bijective.2 y
      exact ⟨x, by change e₂.hom (e₁.hom x) = z; rw [hx, hy]⟩⟩

/-- Construct a `Hom X Y` from a subobject `R : (X.prod Y).Sub` that is a graph at `⊤`. -/
def homOfGraphTop {X Y : C.Obj} (R : (X.prod Y).Sub)
    (hdom : C.repr ⊤ X.num ≤ C.repr ⊤ (C.imageZone R.zone (Knobs.fst X.wire Y.wire)))
    (hfun : C.repr ⊤ (C.imageZone (C.zoneInf R.zone (C.prodZone X.den Y.num)) (Knobs.snd X.wire Y.wire)) ≤ C.repr ⊤ Y.den) :
    Hom X Y := by
  have hdom_all : X.num ≤ C.imageZone R.zone (Knobs.fst X.wire Y.wire) := subzone_top hdom
  have hfun_all : C.imageZone (C.zoneInf R.zone (C.prodZone X.den Y.num)) (Knobs.snd X.wire Y.wire) ≤ Y.den :=
    subzone_top hfun
  have hex : ∀ {s : Obs G} (x : X.El s), ∃ y : Y.El s, R.contains (pairEl x y) := fun {s} x => by
    obtain ⟨p, hp, rfl⟩ := view_exists x
    obtain ⟨z, hz, hzp⟩ := (C.repr_image R.zone (Knobs.fst X.wire Y.wire) p).mp (hdom_all s hp)
    have hz_num := (C.repr_prod X.num Y.num z).mp (R.hi s hz)
    refine ⟨Y.view (C.act (Knobs.snd X.wire Y.wire) z) hz_num.2, ?_⟩
    have heq : pairEl (X.view p hp) (Y.view (C.act (Knobs.snd X.wire Y.wire) z) hz_num.2) =
        (X.prod Y).view z (R.hi s hz) := by
      apply prod_ext
      · rw [fst_pair]
        change X.view p hp = X.view (C.act (Knobs.fst X.wire Y.wire) z) _
        rw [view_eq_iff, hzp, sub_self]
        exact (C.repr s X.den).zero_mem
      · rw [snd_pair]; rfl
    rw [heq]; exact ⟨z, hz, rfl⟩
  have huniq : ∀ {s : Obs G} {x : X.El s} {y₁ y₂ : Y.El s},
      R.contains (pairEl x y₁) → R.contains (pairEl x y₂) → y₁ = y₂ := fun {s x y₁ y₂} h1 h2 => by
    obtain ⟨p, hp, rfl⟩ := view_exists x
    obtain ⟨q₁, hq₁, rfl⟩ := view_exists y₁
    obtain ⟨q₂, hq₂, rfl⟩ := view_exists y₂
    have hm1 : C.pairPin p q₁ ∈ C.repr s R.zone := by
      have hxy : C.pairPin p q₁ ∈ C.repr s (X.prod Y).num :=
        (C.repr_prod X.num Y.num _).mpr ⟨by simpa only [C.fst_pairPin] using hp,
          by simpa only [C.snd_pairPin] using hq₁⟩
      exact (Sub.view_mem R hxy).mp h1
    have hm2 : C.pairPin p q₂ ∈ C.repr s R.zone := by
      have hxy : C.pairPin p q₂ ∈ C.repr s (X.prod Y).num :=
        (C.repr_prod X.num Y.num _).mpr ⟨by simpa only [C.fst_pairPin] using hp,
          by simpa only [C.snd_pairPin] using hq₂⟩
      exact (Sub.view_mem R hxy).mp h2
    have hdiff : C.pairPin p q₁ - C.pairPin p q₂ ∈ C.repr s (C.zoneInf R.zone (C.prodZone X.den Y.num)) := by
      rw [C.repr_zoneInf, C.repr_prod]
      refine ⟨(C.repr s R.zone).sub_mem hm1 hm2, ?_, ?_⟩
      · rw [C.act_sub, C.fst_pairPin, C.fst_pairPin, sub_self]; exact (C.repr s X.den).zero_mem
      · rw [C.act_sub, C.snd_pairPin, C.snd_pairPin]; exact (C.repr s Y.num).sub_mem hq₁ hq₂
    have hy : q₁ - q₂ ∈ C.repr s Y.den := by
      have him := hfun_all s ((C.repr_image _ _ _).mpr ⟨C.pairPin p q₁ - C.pairPin p q₂, hdiff, rfl⟩)
      rwa [C.act_sub, C.snd_pairPin, C.snd_pairPin] at him
    exact view_eq_iff.mpr hy
  let f : ∀ {s : Obs G}, X.El s → Y.El s := fun x => (hex x).choose
  have hf_mem : ∀ {s : Obs G} (x : X.El s), R.contains (pairEl x (f x)) := fun x => (hex x).choose_spec
  have hzero_mem : ∀ {s : Obs G}, R.contains (pairEl (0 : X.El s) (0 : Y.El s)) := fun {s} => by
    have h0 : pairEl (0 : X.El s) (0 : Y.El s) = (X.prod Y).view 0 (C.repr s (X.prod Y).num).zero_mem := by
      apply prod_ext
      · rw [fst_pair]
        change X.view 0 _ = X.view (C.act (Knobs.fst X.wire Y.wire) 0) _
        rw [view_eq_iff, C.act_zero, sub_self]; exact (C.repr s X.den).zero_mem
      · rw [snd_pair]
        change Y.view 0 _ = Y.view (C.act (Knobs.snd X.wire Y.wire) 0) _
        rw [view_eq_iff, C.act_zero, sub_self]; exact (C.repr s Y.den).zero_mem
    rw [h0]; exact ⟨0, (C.repr s R.zone).zero_mem, rfl⟩
  have hadd_mem : ∀ {s : Obs G} {x₁ x₂ : X.El s} {y₁ y₂ : Y.El s},
      R.contains (pairEl x₁ y₁) → R.contains (pairEl x₂ y₂) → R.contains (pairEl (x₁ + x₂) (y₁ + y₂)) := by
    intro s x₁ x₂ y₁ y₂ ⟨p₁, hp₁, he₁⟩ ⟨p₂, hp₂, he₂⟩
    refine ⟨p₁ + p₂, (C.repr s R.zone).add_mem hp₁ hp₂, ?_⟩
    have hsum : (X.prod Y).view (p₁ + p₂) (R.hi s ((C.repr s R.zone).add_mem hp₁ hp₂)) =
        (X.prod Y).view p₁ (R.hi s hp₁) + (X.prod Y).view p₂ (R.hi s hp₂) := rfl
    rw [hsum, ← he₁, ← he₂]
    apply prod_ext
    · rw [fst_add, fst_pair, fst_pair, fst_pair]
    · rw [snd_add, snd_pair, snd_pair, snd_pair]
  exact
    { fn := fun {s} =>
        { toFun := f
          map_zero' := huniq (hf_mem 0) hzero_mem
          map_add' := fun x₁ x₂ => huniq (hf_mem (x₁ + x₂)) (hadd_mem (hf_mem x₁) (hf_mem x₂)) }
      graph := R
      mem_graph := fun {s} z => by
        constructor
        · intro hz
          have hz' : R.contains (pairEl (pairFst z) (pairSnd z)) := by rwa [pair_eta]
          exact huniq (hf_mem (pairFst z)) hz'
        · intro heq
          have hz' : R.contains (pairEl (pairFst z) (pairSnd z)) := by
            change f (pairFst z) = pairSnd z at heq; rw [← heq]; exact hf_mem (pairFst z)
          rwa [pair_eta] at hz' }

/-- Construct an `Iso X Y` from a subobject `R : (X.prod Y).Sub` that is a bijective graph at `⊤`. -/
def isoOfGraphTop {X Y : C.Obj} (R : (X.prod Y).Sub)
    (hdom : C.repr ⊤ X.num ≤ C.repr ⊤ (C.imageZone R.zone (Knobs.fst X.wire Y.wire)))
    (hfun : C.repr ⊤ (C.imageZone (C.zoneInf R.zone (C.prodZone X.den Y.num)) (Knobs.snd X.wire Y.wire)) ≤ C.repr ⊤ Y.den)
    (hsurj : C.repr ⊤ Y.num ≤ C.repr ⊤ (C.imageZone R.zone (Knobs.snd X.wire Y.wire)))
    (hinj : C.repr ⊤ (C.imageZone (C.zoneInf R.zone (C.prodZone X.num Y.den)) (Knobs.fst X.wire Y.wire)) ≤ C.repr ⊤ X.den) :
    Iso X Y := by
  let g := homOfGraphTop R hdom hfun
  have hsurj_all : Y.num ≤ C.imageZone R.zone (Knobs.snd X.wire Y.wire) := subzone_top hsurj
  have hinj_all : C.imageZone (C.zoneInf R.zone (C.prodZone X.num Y.den)) (Knobs.fst X.wire Y.wire) ≤ X.den :=
    subzone_top hinj
  refine ⟨g, ?_, ?_⟩
  · intro s x₁ x₂ heq
    obtain ⟨p₁, hp₁, rfl⟩ := view_exists x₁
    obtain ⟨p₂, hp₂, rfl⟩ := view_exists x₂
    obtain ⟨q, hq, hqeq⟩ := view_exists (g (X.view p₁ hp₁))
    have hm1 : C.pairPin p₁ q ∈ C.repr s R.zone := (g.graph_iff hp₁ hq).mpr hqeq.symm
    have hm2 : C.pairPin p₂ q ∈ C.repr s R.zone := (g.graph_iff hp₂ hq).mpr (heq.symm.trans hqeq.symm)
    have hdiff : C.pairPin p₁ q - C.pairPin p₂ q ∈ C.repr s (C.zoneInf R.zone (C.prodZone X.num Y.den)) := by
      rw [C.repr_zoneInf, C.repr_prod]
      refine ⟨(C.repr s R.zone).sub_mem hm1 hm2, ?_, ?_⟩
      · rw [C.act_sub, C.fst_pairPin, C.fst_pairPin]; exact (C.repr s X.num).sub_mem hp₁ hp₂
      · rw [C.act_sub, C.snd_pairPin, C.snd_pairPin, sub_self]; exact (C.repr s Y.den).zero_mem
    have hx : p₁ - p₂ ∈ C.repr s X.den := by
      have him := hinj_all s ((C.repr_image _ _ _).mpr ⟨C.pairPin p₁ q - C.pairPin p₂ q, hdiff, rfl⟩)
      rwa [C.act_sub, C.fst_pairPin, C.fst_pairPin] at him
    exact view_eq_iff.mpr hx
  · intro s y
    obtain ⟨q, hq, rfl⟩ := view_exists y
    obtain ⟨z, hz, hzq⟩ := (C.repr_image R.zone (Knobs.snd X.wire Y.wire) q).mp (hsurj_all s hq)
    have hz_num := (C.repr_prod X.num Y.num z).mp (R.hi s hz)
    refine ⟨X.view (C.act (Knobs.fst X.wire Y.wire) z) hz_num.1, ?_⟩
    apply (g.graph_iff hz_num.1 hq).mp
    have hpair : C.pairPin (C.act (Knobs.fst X.wire Y.wire) z) q = z := by
      rw [← hzq, C.pairPin_fst_snd]
    rwa [hpair]

theorem stack_iso {O V W : C.Obj} (v : R12EngineLift.XTR.Stack O V) (e : Iso V W) :
    R12EngineLift.XTR.Stack O W := by
  obtain ⟨I, hI, sm, s, ⟨e₀⟩⟩ := v
  exact ⟨I, hI, sm, s, ⟨iso_trans e₀ e⟩⟩

theorem stack_sector {O V : C.Obj} (v : R12EngineLift.XTR.Stack O V) (t : Sector V) :
    R12EngineLift.XTR.Stack O t.obj := by
  obtain ⟨I, hI, sm, s, ⟨e⟩⟩ := v
  let X := HXSysGlobal.Obj.pi sm (fun _ : I => O)
  let u_lo : s.obj.Sub := e.hom.preimage t.lo
  let u_hi : s.obj.Sub := e.hom.preimage t.hi
  have hu_le : u_lo ≤ u_hi := fun r x hx =>
    (e.hom.mem_preimage t.hi x).mpr (t.le ((e.hom.mem_preimage t.lo x).mp hx))
  let t'_lo : X.Sub := ⟨u_lo.zone, fun r p hp => u_lo.lo r (s.lo.lo r hp), fun r p hp => s.hi.hi r (u_lo.hi r hp)⟩
  let t'_hi : X.Sub := ⟨u_hi.zone, fun r p hp => u_hi.lo r (s.lo.lo r hp), fun r p hp => s.hi.hi r (u_hi.hi r hp)⟩
  have hu_zone : u_lo.zone ≤ u_hi.zone := Sub.cut5_zone_le.mpr hu_le
  have ht'_le : t'_lo ≤ t'_hi := Sub.cut5_zone_le.mp hu_zone
  let t' : Sector X := ⟨t'_lo, t'_hi, ht'_le⟩
  let Rz : C.Zone (t'.obj.prod t.obj).wire :=
    C.zoneSup (C.zoneInf e.hom.graph.zone (C.prodZone u_hi.zone t.hi.zone)) (C.prodZone u_lo.zone t.lo.zone)
  have hR_lo : (t'.obj.prod t.obj).den ≤ Rz := C.le_zoneSup_right _ _
  have hR_hi : Rz ≤ (t'.obj.prod t.obj).num := by
    refine C.zoneSup_le ?_ ?_
    · exact fun r z hz => ((C.repr_zoneInf _ _ r z).mp hz).2
    · intro r z hz
      have h1 := (C.repr_prod u_lo.zone t.lo.zone z).mp hz
      exact (C.repr_prod u_hi.zone t.hi.zone z).mpr
        ⟨(Sub.cut5_zone_le.mpr hu_le) r h1.1, (Sub.cut5_zone_le.mpr t.le) r h1.2⟩
  let R : (t'.obj.prod t.obj).Sub := ⟨Rz, hR_lo, hR_hi⟩
  have hiso : Iso t'.obj t.obj := by
    refine isoOfGraphTop R ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p ∈ C.repr ⊤ s.obj.num := u_hi.hi ⊤ hp
      have hmem : t.hi.contains (e.hom (s.obj.view p hp')) :=
        (e.hom.mem_preimage t.hi _).mp ((Sub.view_mem u_hi hp').mpr hp)
      obtain ⟨q, hq, hqe⟩ := hmem
      let p0 : C.Pin ⊤ s.obj.wire := p
      let q0 : C.Pin ⊤ V.wire := q
      have hgr : C.pairPin p0 q0 ∈ C.repr ⊤ e.hom.graph.zone :=
        (e.hom.graph_iff hp' (t.hi.hi ⊤ hq)).mpr hqe
      refine (C.repr_image Rz _ p).mpr ⟨C.pairPin p0 q0, ?_, C.fst_pairPin p0 q0⟩
      exact C.le_zoneSup_left _ _ ⊤ ((C.repr_zoneInf _ _ ⊤ _).mpr
        ⟨hgr, (C.repr_prod u_hi.zone t.hi.zone (C.pairPin p0 q0)).mpr
          ⟨(C.fst_pairPin p0 q0).symm ▸ hp,
           (C.snd_pairPin p0 q0).symm ▸ hq⟩⟩)
    · intro q hq
      obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ q).mp hq
      obtain ⟨hzR, hzd⟩ := (C.repr_zoneInf _ _ ⊤ z).mp hz
      have hzd' := (C.repr_prod u_lo.zone t.hi.zone z).mp hzd
      obtain ⟨u, hu, v, hv, huv⟩ := (C.repr_zoneSup _ _ ⊤ z).mp hzR
      obtain ⟨hu_gr, hu_hi⟩ := (C.repr_zoneInf _ _ ⊤ u).mp hu
      have hu_hi' := (C.repr_prod u_hi.zone t.hi.zone u).mp hu_hi
      have hv' := (C.repr_prod u_lo.zone t.lo.zone v).mp hv
      have hu1_lo : C.act (Knobs.fst s.obj.wire V.wire) u ∈ C.repr ⊤ u_lo.zone := by
        let u' : C.Pin ⊤ (Knobs.prod s.obj.wire V.wire) := u
        let v' : C.Pin ⊤ (Knobs.prod s.obj.wire V.wire) := v
        have h1 : C.act (Knobs.fst s.obj.wire V.wire) (u' + v') - C.act (Knobs.fst s.obj.wire V.wire) v' ∈ C.repr ⊤ u_lo.zone :=
          (C.repr ⊤ u_lo.zone).sub_mem (show C.act (Knobs.fst s.obj.wire V.wire) (u' + v') ∈ C.repr ⊤ u_lo.zone from huv.symm ▸ hzd'.1) hv'.1
        rw [C.act_add, add_sub_cancel_right] at h1
        exact h1
      have heq : e.hom (s.obj.view (C.act (Knobs.fst s.obj.wire V.wire) u) (u_hi.hi ⊤ hu_hi'.1)) =
          V.view (C.act (Knobs.snd s.obj.wire V.wire) u) (t.hi.hi ⊤ hu_hi'.2) := by
        apply (e.hom.graph_iff (u_hi.hi ⊤ hu_hi'.1) (t.hi.hi ⊤ hu_hi'.2)).mp
        let u' : C.Pin ⊤ (Knobs.prod s.obj.wire V.wire) := u
        exact (C.pairPin_fst_snd u').symm ▸ hu_gr
      have htlo : t.lo.contains (V.view (C.act (Knobs.snd s.obj.wire V.wire) u) (t.hi.hi ⊤ hu_hi'.2)) := by
        rw [← heq]
        exact (e.hom.mem_preimage t.lo _).mp ((Sub.view_mem u_lo (u_hi.hi ⊤ hu_hi'.1)).mpr hu1_lo)
      have hu2_lo : C.act (Knobs.snd s.obj.wire V.wire) u ∈ C.repr ⊤ t.lo.zone :=
        (Sub.view_mem t.lo (t.hi.hi ⊤ hu_hi'.2)).mp htlo
      rw [← huv, C.act_add]
      exact (C.repr ⊤ t.lo.zone).add_mem hu2_lo hv'.2
    · intro q hq
      obtain ⟨x, hx⟩ := e.bijective.2 (V.view q (t.hi.hi ⊤ hq))
      obtain ⟨p, hp', rfl⟩ := view_exists x
      have hp : p ∈ C.repr ⊤ u_hi.zone :=
        (Sub.view_mem u_hi hp').mp ((e.hom.mem_preimage t.hi _).mpr (hx.symm ▸ ⟨q, hq, rfl⟩))
      let p0 : C.Pin ⊤ s.obj.wire := p
      let q0 : C.Pin ⊤ V.wire := q
      have hgr : C.pairPin p0 q0 ∈ C.repr ⊤ e.hom.graph.zone :=
        (e.hom.graph_iff hp' (t.hi.hi ⊤ hq)).mpr hx
      refine (C.repr_image Rz _ q).mpr ⟨C.pairPin p0 q0, ?_, C.snd_pairPin p0 q0⟩
      exact C.le_zoneSup_left _ _ ⊤ ((C.repr_zoneInf _ _ ⊤ _).mpr
        ⟨hgr, (C.repr_prod u_hi.zone t.hi.zone (C.pairPin p0 q0)).mpr
          ⟨(C.fst_pairPin p0 q0).symm ▸ hp,
           (C.snd_pairPin p0 q0).symm ▸ hq⟩⟩)
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ p).mp hp
      obtain ⟨hzR, hzd⟩ := (C.repr_zoneInf _ _ ⊤ z).mp hz
      have hzd' := (C.repr_prod u_hi.zone t.lo.zone z).mp hzd
      obtain ⟨u, hu, v, hv, huv⟩ := (C.repr_zoneSup _ _ ⊤ z).mp hzR
      obtain ⟨hu_gr, hu_hi⟩ := (C.repr_zoneInf _ _ ⊤ u).mp hu
      have hu_hi' := (C.repr_prod u_hi.zone t.hi.zone u).mp hu_hi
      have hv' := (C.repr_prod u_lo.zone t.lo.zone v).mp hv
      have hu2_lo : C.act (Knobs.snd s.obj.wire V.wire) u ∈ C.repr ⊤ t.lo.zone := by
        let u' : C.Pin ⊤ (Knobs.prod s.obj.wire V.wire) := u
        let v' : C.Pin ⊤ (Knobs.prod s.obj.wire V.wire) := v
        have h1 : C.act (Knobs.snd s.obj.wire V.wire) (u' + v') - C.act (Knobs.snd s.obj.wire V.wire) v' ∈ C.repr ⊤ t.lo.zone :=
          (C.repr ⊤ t.lo.zone).sub_mem (show C.act (Knobs.snd s.obj.wire V.wire) (u' + v') ∈ C.repr ⊤ t.lo.zone from huv.symm ▸ hzd'.2) hv'.2
        rw [C.act_add, add_sub_cancel_right] at h1
        exact h1
      have heq : e.hom (s.obj.view (C.act (Knobs.fst s.obj.wire V.wire) u) (u_hi.hi ⊤ hu_hi'.1)) =
          V.view (C.act (Knobs.snd s.obj.wire V.wire) u) (t.hi.hi ⊤ hu_hi'.2) := by
        apply (e.hom.graph_iff (u_hi.hi ⊤ hu_hi'.1) (t.hi.hi ⊤ hu_hi'.2)).mp
        let u' : C.Pin ⊤ (Knobs.prod s.obj.wire V.wire) := u
        exact (C.pairPin_fst_snd u').symm ▸ hu_gr
      have hulo : u_lo.contains (s.obj.view (C.act (Knobs.fst s.obj.wire V.wire) u) (u_hi.hi ⊤ hu_hi'.1)) :=
        (e.hom.mem_preimage t.lo _).mpr (heq.symm ▸ (Sub.view_mem t.lo (t.hi.hi ⊤ hu_hi'.2)).mpr hu2_lo)
      have hu1_lo : C.act (Knobs.fst s.obj.wire V.wire) u ∈ C.repr ⊤ u_lo.zone :=
        (Sub.view_mem u_lo (u_hi.hi ⊤ hu_hi'.1)).mp hulo
      rw [← huv, C.act_add]
      exact (C.repr ⊤ u_lo.zone).add_mem hu1_lo hv'.1
  exact ⟨I, hI, sm, t', ⟨hiso⟩⟩

end GraphLift

private theorem small_prod_scale {D : Scale} {I J : Obj.{0}} (hI : D.Small I) (hJ : D.Small J) :
    D.Small (ProdObj I J) := by
  let _ : HFinite I := ⟨hI.1⟩
  let _ : HFinite J := ⟨hJ.1⟩
  refine ⟨finite_prod.out, ?_⟩
  change D.Mod (hnatToReal (hcard (ProdObj I J)))
  rw [card_prod, real_mul_nat]
  exact mod_mul hI.2 hJ.2

theorem internal_ifst (A B : Obj.{0}) : IsInternal (@ifst A B) := by
  obtain ⟨s, α, β, ha, hb⟩ := obj_pair_tok A B
  have hp := prodTok ha hb
  let l := pack (arrTok hp ha) (fun _ => Prod.fst)
  have hl : payload l = pay s (fun k => @Prod.fst (α k) (β k)) := payPack _ _
  refine ⟨l, funext fun z => ?_⟩
  obtain ⟨u, x, hx⟩ := exists_pay ((tok_payload (ifst z)).trans ha)
  obtain ⟨v, y, hy⟩ := exists_pay ((tok_payload (isnd z)).trans (atStage hb u))
  have hpair : payload z = pay v.stage (fun k => (x (v k), y k)) := by
    rw [← ipair_eta z]
    exact Rep.pair (j := v.stage) (x := ifst z) (y := isnd z)
      (a := fun k => x (v k)) (b := y)
      (payAt (x := ifst z) hx.symm v) hy.symm
  exact payload_inj ((evalPay (atStage (atStage ha u) v) (payAt (payAt hl u) v) hpair).trans
    (payAt (x := ifst z) hx.symm v).symm).symm

theorem internal_isnd (A B : Obj.{0}) : IsInternal (@isnd A B) := by
  obtain ⟨s, α, β, ha, hb⟩ := obj_pair_tok A B
  have hp := prodTok ha hb
  let r := pack (arrTok hp hb) (fun _ => Prod.snd)
  have hr : payload r = pay s (fun k => @Prod.snd (α k) (β k)) := payPack _ _
  refine ⟨r, funext fun z => ?_⟩
  obtain ⟨u, x, hx⟩ := exists_pay ((tok_payload (ifst z)).trans ha)
  obtain ⟨v, y, hy⟩ := exists_pay ((tok_payload (isnd z)).trans (atStage hb u))
  have hpair : payload z = pay v.stage (fun k => (x (v k), y k)) := by
    rw [← ipair_eta z]
    exact Rep.pair (j := v.stage) (x := ifst z) (y := isnd z)
      (a := fun k => x (v k)) (b := y)
      (payAt (x := ifst z) hx.symm v) hy.symm
  exact payload_inj ((evalPay (atStage (atStage hb u) v) (payAt (payAt hr u) v) hpair).trans hy).symm

theorem internal_ipair {P A B : Obj.{0}} {f : P → A} {g : P → B}
    (hf : IsInternal f) (hg : IsInternal g) :
    IsInternal (A := P) (B := ProdObj A B) (fun p => ipair (f p) (g p)) := by
  obtain ⟨fa, rfl⟩ := hf
  obtain ⟨ga, rfl⟩ := hg
  obtain ⟨s, α, β, ha, hb⟩ := obj_pair_tok A B
  have hp := prodTok ha hb
  obtain ⟨t, Z, ht⟩ := obj_single_tok P
  let u := Reidx.grow (Stage.le_joint_left s t)
  let v := Reidx.grow (Stage.le_joint_right s t)
  have hd := atStage ht v
  obtain ⟨q, x, hx⟩ := exists_pay ((tok_payload fa).trans (arrTok hd (atStage ha u)))
  obtain ⟨w, y, hy⟩ := exists_pay ((tok_payload ga).trans (atStage (arrTok hd (atStage hb u)) q))
  have td := atStage (atStage hd q) w
  have tp := atStage (atStage (atStage hp u) q) w
  let z := pack (arrTok td tp) (fun k i => (x (w k) i, y k i))
  have hz : payload z = pay w.stage (fun k i => (x (w k) i, y k i)) := payPack _ _
  refine ⟨z, funext fun a => ?_⟩
  obtain ⟨b, as, ea⟩ := exists_pay ((tok_payload a).trans td)
  have ta := atStage (atStage (atStage (atStage ha u) q) w) b
  have tb := atStage (atStage (atStage (atStage hb u) q) w) b
  have hf_ev := evalPay ta (payAt (payAt (x := fa) hx.symm w) b) ea.symm
  have hg_ev := evalPay tb (payAt (x := ga) hy.symm b) ea.symm
  have hz_ev := evalPay (atStage tp b) (payAt hz b) ea.symm
  have hp_ev : payload (ipair (ieval fa a) (ieval ga a)) =
      pay b.stage (fun k => (x (w (b k)) (as k), y (b k) (as k))) :=
    Rep.pair (j := b.stage) hf_ev hg_ev
  exact payload_inj (hp_ev.trans hz_ev.symm)

section PowerIso
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]

private theorem legalFam_eval_const {G : Scale} {κ : Sig G} [EnginePlot.Coherent κ.toKnobs]
    {I : Obj.{0}} (sm : G.Small I) (A : κ.Wire) :
    LegalFam (fun i : I => Knobs.eval (fun _ : I => A) i) := by
  intro P u
  have hIP : ErXtrClean.XTR.EnginePlot.IndexPlot (P := P) (fun _ => I) := indexPlot_const P I
  have hAr : ∀ _ : P, κ.toKnobs.Ar I := fun _ => κ.arity sm
  have hRow : ErXtrClean.XTR.EnginePlot.Row (P := P) (I := fun _ => I) (fun _ _ => A) :=
    fun Q _ _ _ => κ.allWire.legal_all A Q
  have hBox : ErXtrClean.XTR.EnginePlot.BoxedU (P := P) (I := fun _ => I) (fun p => ieval u p) :=
    boxedU_of_internal ⟨u, rfl⟩
  exact EnginePlot.Coherent.legal_eval hIP hAr hRow hBox

/-- Currying isomorphism `O^(K × I) ≃ₕ (O^I)^K`. -/
def powProd {K I : Obj.{0}} (smK : G.Small K) (smI : G.Small I) (O : C.Obj) :
    Iso (HXSysGlobal.Obj.pi (small_prod_scale smK smI) (fun _ : ProdObj K I => O))
        (HXSysGlobal.Obj.pi smK (fun _ : K => HXSysGlobal.Obj.pi smI (fun _ : I => O))) := by
  letI : EnginePlot.Coherent κ.toKnobs := ‹EngineHxLaws C›.toCoherent
  let smKI := small_prod_scale smK smI
  let _ : κ.toKnobs.Ar K := κ.arity smK
  let _ : κ.toKnobs.Ar I := κ.arity smI
  let _ : κ.toKnobs.Ar (ProdObj K I) := κ.arity smKI
  let X := HXSysGlobal.Obj.pi smKI (fun _ : ProdObj K I => O)
  let Y := HXSysGlobal.Obj.pi smK (fun _ : K => HXSysGlobal.Obj.pi smI (fun _ : I => O))
  let W_KI : ProdObj K I → κ.Wire := fun _ => O.wire
  let W_I : I → κ.Wire := fun _ => O.wire
  let W_K : K → κ.Wire := fun _ => Knobs.pi W_I
  have hW_KI : LegalFam W_KI := fun P _ => κ.allWire.legal_all O.wire P
  have hW_I : LegalFam W_I := fun P _ => κ.allWire.legal_all O.wire P
  have hW_K : LegalFam W_K := fun P _ => κ.allWire.legal_all (Knobs.pi W_I) P
  let inner (k : K) : κ.Arr (Knobs.pi W_KI) (Knobs.pi W_I) :=
    Knobs.tuple (fun i : I => Knobs.eval W_KI (ipair k i))
  have hinner_eval (k : K) : LegalFam (fun i : I => Knobs.eval W_KI (ipair k i)) := by
    intro P u
    have hIP : ErXtrClean.XTR.EnginePlot.IndexPlot (P := P) (fun _ => ProdObj K I) :=
      indexPlot_const P (ProdObj K I)
    have hRow : ErXtrClean.XTR.EnginePlot.Row (P := P) (I := fun _ => ProdObj K I) (fun _ _ => O.wire) :=
      fun Q _ _ _ => κ.allWire.legal_all O.wire Q
    have hzip := internal_ipair (internalConst P.obj k) ⟨u, rfl⟩
    exact EnginePlot.Coherent.legal_eval hIP (fun _ => κ.arity smKI) hRow (boxedU_of_internal hzip)
  have hinner_leg : LegalFam inner := by
    intro P u
    have hB : Plot (I := P) (fun _ => Knobs.pi W_KI) := κ.allWire.legal_all (Knobs.pi W_KI) P
    have hIP : ErXtrClean.XTR.EnginePlot.IndexPlot (P := P) (fun _ => I) := indexPlot_const P I
    have hRowW : ErXtrClean.XTR.EnginePlot.Row (P := P) (I := fun _ => I) (fun _ _ => O.wire) :=
      fun Q _ _ _ => κ.allWire.legal_all O.wire Q
    have hRowF : ErXtrClean.XTR.EnginePlot.Row (P := P) (I := fun _ => I)
        (fun p i => Knobs.eval W_KI (ipair (ieval u p) i)) := by
      intro Q v k hk
      by_cases hne : Nonempty Q
      · obtain ⟨q0⟩ := hne
        obtain ⟨ka, hka⟩ := hk.2 q0 (fun _ => rfl)
        have hku : IsInternal (A := Q.obj) (B := K) (fun q => ieval u (ieval v q)) :=
          internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
        have hki : IsInternal (A := Q.obj) (B := I) k := ⟨ka, funext fun q => payload_inj (hka q)⟩
        have hzip := internal_ipair hku hki
        have hIP' : ErXtrClean.XTR.EnginePlot.IndexPlot (P := Q) (fun _ => ProdObj K I) :=
          indexPlot_const Q (ProdObj K I)
        have hRow' : ErXtrClean.XTR.EnginePlot.Row (P := Q) (I := fun _ => ProdObj K I) (fun _ _ => O.wire) :=
          fun Q' _ _ _ => κ.allWire.legal_all O.wire Q'
        exact EnginePlot.Coherent.legal_eval hIP' (fun _ => κ.arity smKI) hRow' (boxedU_of_internal hzip)
      · exact κ.arrSpace.empty hne _
    exact EnginePlot.Coherent.legal_tuple hB hIP (fun _ => κ.arity smI) hRowW hRowF
  let φ : κ.Arr (Knobs.pi W_KI) (Knobs.pi W_K) := Knobs.tuple inner
  have hφ_act {s : Obs G} (p : C.Pin s (Knobs.pi W_KI)) (k : K) (i : I) :
      C.act (Knobs.eval W_I i) (C.act (Knobs.eval W_K k) (C.act φ p)) =
      C.act (Knobs.eval W_KI (ipair k i)) p := by
    rw [← C.act_comp (Knobs.eval W_K k) φ p, κ.coherent.eval_tuple hW_K hinner_leg,
      ← C.act_comp (Knobs.eval W_I i) (inner k) p, κ.coherent.eval_tuple hW_I (hinner_eval k)]
  have hL_I_num : LegalFam (fun _ : I => O.num) := fun P _ => (C.zoneAll _).legal_all O.num P
  have hL_KI_num : LegalFam (fun _ : ProdObj K I => O.num) := fun P _ => (C.zoneAll _).legal_all O.num P
  have hL_K_num : LegalFam (fun _ : K => (HXSysGlobal.Obj.pi smI (fun _ : I => O)).num) :=
    fun P _ => (C.zoneAll _).legal_all _ P
  have hL_I_den : LegalFam (fun _ : I => O.den) := fun P _ => (C.zoneAll _).legal_all O.den P
  have hL_KI_den : LegalFam (fun _ : ProdObj K I => O.den) := fun P _ => (C.zoneAll _).legal_all O.den P
  have hL_K_den : LegalFam (fun _ : K => (HXSysGlobal.Obj.pi smI (fun _ : I => O)).den) :=
    fun P _ => (C.zoneAll _).legal_all _ P
  have hX_num (p : C.Pin ⊤ (Knobs.pi W_KI)) :
      p ∈ C.repr ⊤ X.num ↔ ∀ q : ProdObj K I, C.act (Knobs.eval W_KI q) p ∈ C.repr ⊤ O.num := by
    change p ∈ C.repr ⊤ (HXSysGlobal.Obj.piNum smKI (fun _ : ProdObj K I => O)) ↔ _
    rw [HXSysGlobal.Obj.piNum_eq smKI _ (HXSysGlobal.Obj.legal_const _),
      C.repr_pi (s := ⊤) smKI smKI hW_KI hL_KI_num]
  have hY_num (y : C.Pin ⊤ (Knobs.pi W_K)) :
      y ∈ C.repr ⊤ Y.num ↔ ∀ k : K, C.act (Knobs.eval W_K k) y ∈ C.repr ⊤ (HXSysGlobal.Obj.pi smI (fun _ : I => O)).num := by
    change y ∈ C.repr ⊤ (HXSysGlobal.Obj.piNum smK (fun _ : K => HXSysGlobal.Obj.pi smI (fun _ : I => O))) ↔ _
    rw [HXSysGlobal.Obj.piNum_eq smK _ (HXSysGlobal.Obj.legal_const _)]
    exact C.repr_pi (s := ⊤) smK smK (A := fun _ : K => (HXSysGlobal.Obj.pi smI (fun _ : I => O)).wire)
      hW_K hL_K_num y
  have hI_num (z : C.Pin ⊤ (Knobs.pi W_I)) :
      z ∈ C.repr ⊤ (HXSysGlobal.Obj.pi smI (fun _ : I => O)).num ↔ ∀ i : I, C.act (Knobs.eval W_I i) z ∈ C.repr ⊤ O.num := by
    change z ∈ C.repr ⊤ (HXSysGlobal.Obj.piNum smI (fun _ : I => O)) ↔ _
    rw [HXSysGlobal.Obj.piNum_eq smI _ (HXSysGlobal.Obj.legal_const _),
      C.repr_pi (s := ⊤) smI smI hW_I hL_I_num]
  have hX_den (p : C.Pin ⊤ (Knobs.pi W_KI)) :
      p ∈ C.repr ⊤ X.den ↔ ∀ q : ProdObj K I, C.act (Knobs.eval W_KI q) p ∈ C.repr ⊤ O.den := by
    change p ∈ C.repr ⊤ (HXSysGlobal.Obj.piDen smKI (fun _ : ProdObj K I => O)) ↔ _
    rw [HXSysGlobal.Obj.piDen_eq smKI _ (HXSysGlobal.Obj.legal_const _),
      C.repr_pi (s := ⊤) smKI smKI hW_KI hL_KI_den]
  have hY_den (y : C.Pin ⊤ (Knobs.pi W_K)) :
      y ∈ C.repr ⊤ Y.den ↔ ∀ k : K, C.act (Knobs.eval W_K k) y ∈ C.repr ⊤ (HXSysGlobal.Obj.pi smI (fun _ : I => O)).den := by
    change y ∈ C.repr ⊤ (HXSysGlobal.Obj.piDen smK (fun _ : K => HXSysGlobal.Obj.pi smI (fun _ : I => O))) ↔ _
    rw [HXSysGlobal.Obj.piDen_eq smK _ (HXSysGlobal.Obj.legal_const _)]
    exact C.repr_pi (s := ⊤) smK smK (A := fun _ : K => (HXSysGlobal.Obj.pi smI (fun _ : I => O)).wire)
      hW_K hL_K_den y
  have hI_den (z : C.Pin ⊤ (Knobs.pi W_I)) :
      z ∈ C.repr ⊤ (HXSysGlobal.Obj.pi smI (fun _ : I => O)).den ↔ ∀ i : I, C.act (Knobs.eval W_I i) z ∈ C.repr ⊤ O.den := by
    change z ∈ C.repr ⊤ (HXSysGlobal.Obj.piDen smI (fun _ : I => O)) ↔ _
    rw [HXSysGlobal.Obj.piDen_eq smI _ (HXSysGlobal.Obj.legal_const _),
      C.repr_pi (s := ⊤) smI smI hW_I hL_I_den]
  have hnum_top : C.repr ⊤ (C.imageZone X.num φ) ≤ C.repr ⊤ Y.num := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ y).mp hy
    let p' : C.Pin ⊤ (Knobs.pi W_KI) := p
    refine (hY_num (C.act φ p')).mpr fun k => (hI_num _).mpr fun i => ?_
    rw [hφ_act p' k i]
    exact (hX_num p').mp hp (ipair k i)
  have hden_top : C.repr ⊤ (C.imageZone X.den φ) ≤ C.repr ⊤ Y.den := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ y).mp hy
    let p' : C.Pin ⊤ (Knobs.pi W_KI) := p
    refine (hY_den (C.act φ p')).mpr fun k => (hI_den _).mpr fun i => ?_
    rw [hφ_act p' k i]
    exact (hX_den p').mp hp (ipair k i)
  have hdesc : Descends X Y φ :=
    ⟨fun {s} p hp => (subzone_top hnum_top) s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩),
     fun {s} p hp => (subzone_top hden_top) s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)⟩
  let f := hdesc.hom
  refine isoOfGraphTop f.graph ?_ ?_ ?_ ?_
  · intro p hp
    refine (C.repr_image _ _ p).mpr ⟨C.pairPin p (C.act φ p), ?_, C.fst_pairPin _ _⟩
    exact (f.graph_iff hp (hdesc.num p hp)).mpr rfl
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ q).mp hq
    obtain ⟨hgr, hzd⟩ := (C.repr_zoneInf _ _ ⊤ z).mp hz
    have hzd' := (C.repr_prod X.den Y.num z).mp hzd
    have heq : f (X.view (C.act (Knobs.fst _ _) z) (X.le ⊤ hzd'.1)) =
        Y.view (C.act (Knobs.snd _ _) z) hzd'.2 := by
      apply (f.graph_iff (X.le ⊤ hzd'.1) hzd'.2).mp; rwa [C.pairPin_fst_snd]
    rw [view_eq_zero_iff.mpr hzd'.1, f.apply_zero, eq_comm, view_eq_zero_iff] at heq
    exact heq
  · intro y hy
    let a : ProdObj K I → C.Pin ⊤ O.wire := fun q =>
      C.act (Knobs.eval W_I (isnd q)) (C.act (Knobs.eval W_K (ifst q)) y)
    have ha_leg : LegalFam a := by
      intro P u
      have h1 := C.legal_act ⊤ (fun _ => Y.wire) (fun _ => Knobs.pi W_I)
        (fun p => Knobs.eval W_K (ifst (ieval u p))) (fun _ => y)
        (κ.allWire.legal_all Y.wire P) (κ.allWire.legal_all (Knobs.pi W_I) P)
        (EnginePlot.Coherent.legal_eval (indexPlot_const P K) (fun _ => κ.arity smK)
          (fun Q _ _ _ => κ.allWire.legal_all (Knobs.pi W_I) Q)
          (boxedU_of_internal (internalComp (internal_ifst K I) ⟨u, rfl⟩)))
        ((C.pinAll ⊤ Y.wire).legal_all y P)
      exact C.legal_act ⊤ (fun _ => Knobs.pi W_I) (fun _ => O.wire)
        (fun p => Knobs.eval W_I (isnd (ieval u p))) _
        (κ.allWire.legal_all (Knobs.pi W_I) P) (κ.allWire.legal_all O.wire P)
        (EnginePlot.Coherent.legal_eval (indexPlot_const P I) (fun _ => κ.arity smI)
          (fun Q _ _ _ => κ.allWire.legal_all O.wire Q)
          (boxedU_of_internal (internalComp (internal_isnd K I) ⟨u, rfl⟩)))
        h1
    let p : C.Pin ⊤ (Knobs.pi W_KI) := C.tuple (s := ⊤) smKI a
    have hp_eval (q : ProdObj K I) : C.act (Knobs.eval W_KI q) p = a q :=
      C.tuple_eval (s := ⊤) smKI hW_KI ha_leg q
    have hp_num : p ∈ C.repr ⊤ X.num := by
      refine (hX_num p).mpr fun q => ?_
      rw [hp_eval q]
      exact (hI_num _).mp ((hY_num y).mp hy (ifst q)) (isnd q)
    have hφp : C.act φ p = y := by
      refine C.tuple_ext (s := ⊤) smK hW_K _ _ fun k => ?_
      refine C.tuple_ext (s := ⊤) smI hW_I _ _ fun i => ?_
      rw [hφ_act p k i, hp_eval (ipair k i)]
      dsimp only [a]; rw [ifst_ipair, isnd_ipair]
    refine (C.repr_image _ _ y).mpr ⟨C.pairPin p y, ?_, C.snd_pairPin _ _⟩
    refine (f.graph_iff hp_num hy).mpr ?_
    change Y.view (C.act φ p) (hdesc.num p hp_num) = Y.view y hy
    exact view_eq_iff.mpr (by rw [show (C.act φ p : C.Pin ⊤ Y.wire) = y from hφp, sub_self]; exact (C.repr ⊤ Y.den).zero_mem)
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ p).mp hp
    obtain ⟨hgr, hzd⟩ := (C.repr_zoneInf _ _ ⊤ z).mp hz
    have hzd' := (C.repr_prod X.num Y.den z).mp hzd
    have heq : f (X.view (C.act (Knobs.fst _ _) z) hzd'.1) =
        Y.view (C.act (Knobs.snd _ _) z) (Y.le ⊤ hzd'.2) := by
      apply (f.graph_iff hzd'.1 (Y.le ⊤ hzd'.2)).mp; rwa [C.pairPin_fst_snd]
    rw [view_eq_zero_iff.mpr hzd'.2] at heq
    let z1 : C.Pin ⊤ (Knobs.pi W_KI) := C.act (Knobs.fst _ _) z
    have hφz : C.act φ z1 ∈ C.repr ⊤ Y.den := view_eq_zero_iff.mp heq
    refine (hX_den z1).mpr fun q => ?_
    rw [← ipair_eta q, ← hφ_act z1 (ifst q) (isnd q)]
    exact (hI_den _).mp ((hY_den _).mp hφz (ifst q)) (isnd q)

/-- Coordinatewise isomorphism `A^K ≃ₕ B^K` from `e : Iso A B`. -/
def isoPiConst {K : Obj.{0}} (smK : G.Small K) {A B : C.Obj} (e : Iso A B) :
    Iso (HXSysGlobal.Obj.pi smK (fun _ : K => A)) (HXSysGlobal.Obj.pi smK (fun _ : K => B)) := by
  letI : EnginePlot.Coherent κ.toKnobs := ‹EngineHxLaws C›.toCoherent
  let _ : κ.toKnobs.Ar K := κ.arity smK
  let AK := HXSysGlobal.Obj.pi smK (fun _ : K => A)
  let BK := HXSysGlobal.Obj.pi smK (fun _ : K => B)
  let WA : K → κ.Wire := fun _ => A.wire
  let WB : K → κ.Wire := fun _ => B.wire
  let WAB : K → κ.Wire := fun _ => Knobs.prod A.wire B.wire
  have hWA : LegalFam WA := fun P _ => κ.allWire.legal_all A.wire P
  have hWB : LegalFam WB := fun P _ => κ.allWire.legal_all B.wire P
  have hWAB : LegalFam WAB := fun P _ => κ.allWire.legal_all (Knobs.prod A.wire B.wire) P
  have hfst_leg : LegalFam (fun k : K => Knobs.Arr.comp (Knobs.fst A.wire B.wire) (Knobs.eval WAB k)) := by
    intro P u
    exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all (Knobs.pi WAB) P)
      (κ.allWire.legal_all (Knobs.prod A.wire B.wire) P) (κ.allWire.legal_all A.wire P)
      ((κ.allArr _ _).legal_all (Knobs.fst A.wire B.wire) P)
      (legalFam_eval_const smK (Knobs.prod A.wire B.wire) P u)
  have hsnd_leg : LegalFam (fun k : K => Knobs.Arr.comp (Knobs.snd A.wire B.wire) (Knobs.eval WAB k)) := by
    intro P u
    exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all (Knobs.pi WAB) P)
      (κ.allWire.legal_all (Knobs.prod A.wire B.wire) P) (κ.allWire.legal_all B.wire P)
      ((κ.allArr _ _).legal_all (Knobs.snd A.wire B.wire) P)
      (legalFam_eval_const smK (Knobs.prod A.wire B.wire) P u)
  let unswapFst : κ.Arr (Knobs.pi WAB) (Knobs.pi WA) :=
    Knobs.tuple (fun k : K => Knobs.Arr.comp (Knobs.fst A.wire B.wire) (Knobs.eval WAB k))
  let unswapSnd : κ.Arr (Knobs.pi WAB) (Knobs.pi WB) :=
    Knobs.tuple (fun k : K => Knobs.Arr.comp (Knobs.snd A.wire B.wire) (Knobs.eval WAB k))
  let unswap : κ.Arr (Knobs.pi WAB) (Knobs.prod (Knobs.pi WA) (Knobs.pi WB)) :=
    Knobs.Arr.pair unswapFst unswapSnd
  have hunswap_fst {s : Obs G} (z : C.Pin s (Knobs.pi WAB)) (k : K) :
      C.act (Knobs.eval WA k) (C.act (Knobs.fst (Knobs.pi WA) (Knobs.pi WB)) (C.act unswap z)) =
      C.act (Knobs.fst A.wire B.wire) (C.act (Knobs.eval WAB k) z) := by
    rw [← C.act_comp (Knobs.fst (Knobs.pi WA) (Knobs.pi WB)) unswap z, κ.coherent.fst_pair,
      ← C.act_comp (Knobs.eval WA k) unswapFst z, κ.coherent.eval_tuple hWA hfst_leg, C.act_comp]
  have hunswap_snd {s : Obs G} (z : C.Pin s (Knobs.pi WAB)) (k : K) :
      C.act (Knobs.eval WB k) (C.act (Knobs.snd (Knobs.pi WA) (Knobs.pi WB)) (C.act unswap z)) =
      C.act (Knobs.snd A.wire B.wire) (C.act (Knobs.eval WAB k) z) := by
    rw [← C.act_comp (Knobs.snd (Knobs.pi WA) (Knobs.pi WB)) unswap z, κ.coherent.snd_pair,
      ← C.act_comp (Knobs.eval WB k) unswapSnd z, κ.coherent.eval_tuple hWB hsnd_leg, C.act_comp]
  let Gpi : C.Zone (Knobs.pi WAB) := C.piZone smK (fun _ : K => e.hom.graph.zone)
  let Rz : C.Zone (AK.prod BK).wire := C.imageZone Gpi unswap
  have hGleg : LegalFam (fun _ : K => e.hom.graph.zone) := fun P _ => (C.zoneAll _).legal_all e.hom.graph.zone P
  have hRz_iff (p : C.Pin ⊤ (Knobs.pi WA)) (q : C.Pin ⊤ (Knobs.pi WB)) :
      C.pairPin p q ∈ C.repr ⊤ Rz ↔
        ∀ k : K, C.pairPin (C.act (Knobs.eval WA k) p) (C.act (Knobs.eval WB k) q) ∈ C.repr ⊤ e.hom.graph.zone := by
    constructor
    · intro h k
      obtain ⟨z, hz, hzeq⟩ := (C.repr_image Gpi unswap _).mp h
      have hzk := (C.repr_pi (s := ⊤) smK smK hWAB hGleg z).mp hz k
      have h1 : C.act (Knobs.eval WA k) p = C.act (Knobs.fst A.wire B.wire) (C.act (Knobs.eval WAB k) z) := by
        rw [← C.fst_pairPin p q, ← hzeq, hunswap_fst]
      have h2 : C.act (Knobs.eval WB k) q = C.act (Knobs.snd A.wire B.wire) (C.act (Knobs.eval WAB k) z) := by
        rw [← C.snd_pairPin p q, ← hzeq, hunswap_snd]
      rw [h1, h2, C.pairPin_fst_snd]; exact hzk
    · intro hk
      let fz : K → C.Pin ⊤ (Knobs.prod A.wire B.wire) := fun k =>
        C.pairPin (C.act (Knobs.eval WA k) p) (C.act (Knobs.eval WB k) q)
      have hfz_leg : LegalFam fz := by
        intro P u
        have hp_ev := C.legal_act ⊤ (fun _ => AK.wire) (fun _ => A.wire)
          (fun i => Knobs.eval WA (ieval u i)) (fun _ => p)
          (κ.allWire.legal_all AK.wire P) (κ.allWire.legal_all A.wire P)
          (legalFam_eval_const smK A.wire P u) ((C.pinAll ⊤ AK.wire).legal_all p P)
        have hq_ev := C.legal_act ⊤ (fun _ => BK.wire) (fun _ => B.wire)
          (fun i => Knobs.eval WB (ieval u i)) (fun _ => q)
          (κ.allWire.legal_all BK.wire P) (κ.allWire.legal_all B.wire P)
          (legalFam_eval_const smK B.wire P u) ((C.pinAll ⊤ BK.wire).legal_all q P)
        have h1 := C.legal_act ⊤ (fun _ => A.wire) (fun _ => Knobs.prod A.wire B.wire)
          (fun _ => Knobs.inl A.wire B.wire) _
          (κ.allWire.legal_all A.wire P) (κ.allWire.legal_all (Knobs.prod A.wire B.wire) P)
          ((κ.allArr _ _).legal_all (Knobs.inl A.wire B.wire) P) hp_ev
        have h2 := C.legal_act ⊤ (fun _ => B.wire) (fun _ => Knobs.prod A.wire B.wire)
          (fun _ => Knobs.inr A.wire B.wire) _
          (κ.allWire.legal_all B.wire P) (κ.allWire.legal_all (Knobs.prod A.wire B.wire) P)
          ((κ.allArr _ _).legal_all (Knobs.inr A.wire B.wire) P) hq_ev
        exact C.legal_add ⊤ (fun _ => Knobs.prod A.wire B.wire) _ _
          (κ.allWire.legal_all (Knobs.prod A.wire B.wire) P) h1 h2
      let z := C.tuple (s := ⊤) smK fz
      have hz_ev (k : K) : C.act (Knobs.eval WAB k) z = fz k :=
        C.tuple_eval (s := ⊤) smK hWAB hfz_leg k
      have hz_mem : z ∈ C.repr ⊤ Gpi :=
        (C.repr_pi (s := ⊤) smK smK hWAB hGleg z).mpr fun k => by rw [hz_ev k]; exact hk k
      refine (C.repr_image Gpi unswap _).mpr ⟨z, hz_mem, ?_⟩
      have hfst_eq : C.act (Knobs.fst (Knobs.pi WA) (Knobs.pi WB)) (C.act unswap z) = p :=
        C.tuple_ext (s := ⊤) smK hWA _ _ fun k => by rw [hunswap_fst, hz_ev k, C.fst_pairPin]
      have hsnd_eq : C.act (Knobs.snd (Knobs.pi WA) (Knobs.pi WB)) (C.act unswap z) = q :=
        C.tuple_ext (s := ⊤) smK hWB _ _ fun k => by rw [hunswap_snd, hz_ev k, C.snd_pairPin]
      rw [← hfst_eq, ← hsnd_eq, C.pairPin_fst_snd]
  have hLA_num : LegalFam (fun _ : K => A.num) := fun P _ => (C.zoneAll _).legal_all A.num P
  have hLB_num : LegalFam (fun _ : K => B.num) := fun P _ => (C.zoneAll _).legal_all B.num P
  have hLA_den : LegalFam (fun _ : K => A.den) := fun P _ => (C.zoneAll _).legal_all A.den P
  have hLB_den : LegalFam (fun _ : K => B.den) := fun P _ => (C.zoneAll _).legal_all B.den P
  have hAK_num (p : C.Pin ⊤ (Knobs.pi WA)) :
      p ∈ C.repr ⊤ AK.num ↔ ∀ k : K, C.act (Knobs.eval WA k) p ∈ C.repr ⊤ A.num := by
    change p ∈ C.repr ⊤ (HXSysGlobal.Obj.piNum smK (fun _ : K => A)) ↔ _
    rw [HXSysGlobal.Obj.piNum_eq smK _ (HXSysGlobal.Obj.legal_const A)]
    exact C.repr_pi (s := ⊤) smK smK hWA hLA_num p
  have hBK_num (q : C.Pin ⊤ (Knobs.pi WB)) :
      q ∈ C.repr ⊤ BK.num ↔ ∀ k : K, C.act (Knobs.eval WB k) q ∈ C.repr ⊤ B.num := by
    change q ∈ C.repr ⊤ (HXSysGlobal.Obj.piNum smK (fun _ : K => B)) ↔ _
    rw [HXSysGlobal.Obj.piNum_eq smK _ (HXSysGlobal.Obj.legal_const B)]
    exact C.repr_pi (s := ⊤) smK smK hWB hLB_num q
  have hAK_den (p : C.Pin ⊤ (Knobs.pi WA)) :
      p ∈ C.repr ⊤ AK.den ↔ ∀ k : K, C.act (Knobs.eval WA k) p ∈ C.repr ⊤ A.den := by
    change p ∈ C.repr ⊤ (HXSysGlobal.Obj.piDen smK (fun _ : K => A)) ↔ _
    rw [HXSysGlobal.Obj.piDen_eq smK _ (HXSysGlobal.Obj.legal_const A)]
    exact C.repr_pi (s := ⊤) smK smK hWA hLA_den p
  have hBK_den (q : C.Pin ⊤ (Knobs.pi WB)) :
      q ∈ C.repr ⊤ BK.den ↔ ∀ k : K, C.act (Knobs.eval WB k) q ∈ C.repr ⊤ B.den := by
    change q ∈ C.repr ⊤ (HXSysGlobal.Obj.piDen smK (fun _ : K => B)) ↔ _
    rw [HXSysGlobal.Obj.piDen_eq smK _ (HXSysGlobal.Obj.legal_const B)]
    exact C.repr_pi (s := ⊤) smK smK hWB hLB_den q
  have hR_lo : (AK.prod BK).den ≤ Rz := by
    apply subzone_top
    intro w hw
    have hw' := (C.repr_prod AK.den BK.den w).mp hw
    rw [← C.pairPin_fst_snd w]
    refine (hRz_iff _ _).mpr fun k => ?_
    have h1 := (hAK_den _).mp hw'.1 k
    have h2 := (hBK_den _).mp hw'.2 k
    exact e.hom.graph.lo ⊤ ((C.repr_prod A.den B.den _).mpr
      ⟨by simpa only [C.fst_pairPin] using h1, by simpa only [C.snd_pairPin] using h2⟩)
  have hR_hi : Rz ≤ (AK.prod BK).num := by
    apply subzone_top
    intro w hw
    rw [← C.pairPin_fst_snd w] at hw
    have hk := (hRz_iff _ _).mp hw
    refine (C.repr_prod AK.num BK.num w).mpr ⟨?_, ?_⟩
    · refine (hAK_num _).mpr fun k => ?_
      have h1 := (C.repr_prod A.num B.num _).mp (e.hom.graph.hi ⊤ (hk k))
      simpa only [C.fst_pairPin] using h1.1
    · refine (hBK_num _).mpr fun k => ?_
      have h1 := (C.repr_prod A.num B.num _).mp (e.hom.graph.hi ⊤ (hk k))
      simpa only [C.snd_pairPin] using h1.2
  let R : (AK.prod BK).Sub := ⟨Rz, hR_lo, hR_hi⟩
  refine isoOfGraphTop R ?_ ?_ ?_ ?_
  · intro p hp
    let PK : Probe := ⟨K, small_testable smK⟩
    let pk : PK → C.Pin ⊤ A.wire := fun k => C.act (Knobs.eval WA k) p
    have hpk_leg : LegalFam pk := fun P u =>
      C.legal_act ⊤ (fun _ => AK.wire) (fun _ => A.wire) (fun i => Knobs.eval WA (ieval u i)) (fun _ => p)
        (κ.allWire.legal_all AK.wire P) (κ.allWire.legal_all A.wire P)
        (legalFam_eval_const smK A.wire P u) ((C.pinAll ⊤ AK.wire).legal_all p P)
    have hpk_im : ∀ k : PK, pk k ∈ C.repr ⊤ (C.imageZone e.hom.graph.zone (Knobs.fst A.wire B.wire)) := fun k => by
      have hk_num : pk k ∈ C.repr ⊤ A.num := (hAK_num p).mp hp k
      obtain ⟨bk, hbk, hbeq⟩ := view_exists (e.hom (A.view (pk k) hk_num))
      exact (C.repr_image _ _ _).mpr ⟨C.pairPin (pk k) bk, (e.hom.graph_iff hk_num hbk).mpr hbeq.symm, C.fst_pairPin _ _⟩
    obtain ⟨zk, hzk_leg, hzk_spec⟩ := C.lift_image (s := ⊤) (I := PK)
      (A := fun _ => Knobs.prod A.wire B.wire) (B := fun _ => A.wire)
      (U := fun _ => e.hom.graph.zone) (f := fun _ => Knobs.fst A.wire B.wire) (y := pk)
      (fun P _ => κ.allWire.legal_all _ P) (fun P _ => κ.allWire.legal_all _ P)
      (fun P _ => (C.zoneAll _).legal_all _ P) (fun P _ => (κ.allArr _ _).legal_all _ P) hpk_leg hpk_im
    have hqk_leg : LegalFam (fun k : K => C.act (Knobs.snd A.wire B.wire) (zk k)) := fun P u =>
      C.legal_act ⊤ (fun _ => Knobs.prod A.wire B.wire) (fun _ => B.wire)
        (fun _ => Knobs.snd A.wire B.wire) (fun i => zk (ieval u i))
        (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
        ((κ.allArr _ _).legal_all _ P) (hzk_leg P u)
    let q : C.Pin ⊤ BK.wire := C.tuple (s := ⊤) smK (fun k => C.act (Knobs.snd A.wire B.wire) (zk k))
    refine (C.repr_image Rz _ p).mpr ⟨C.pairPin p q, ?_, C.fst_pairPin _ _⟩
    refine (hRz_iff p q).mpr fun k => ?_
    rw [C.tuple_eval (s := ⊤) smK hWB hqk_leg k]
    change C.pairPin (pk k) (C.act (Knobs.snd A.wire B.wire) (zk k)) ∈ C.repr ⊤ e.hom.graph.zone
    rw [← (hzk_spec k).2, C.pairPin_fst_snd]
    exact (hzk_spec k).1
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := (C.repr_image _ _ q).mp hq
    obtain ⟨hwR, hwd⟩ := (C.repr_zoneInf _ _ ⊤ w).mp hw
    have hwd' := (C.repr_prod AK.den BK.num w).mp hwd
    rw [← C.pairPin_fst_snd w] at hwR
    have hk := (hRz_iff _ _).mp hwR
    refine (hBK_den _).mpr fun k => ?_
    have h1 := (hAK_den _).mp hwd'.1 k
    have h2 := (hBK_num _).mp hwd'.2 k
    have heq := (e.hom.graph_iff (A.le ⊤ h1) h2).mp (hk k)
    rw [view_eq_zero_iff.mpr h1, e.hom.apply_zero, eq_comm, view_eq_zero_iff] at heq
    exact heq
  · intro q hq
    let PK : Probe := ⟨K, small_testable smK⟩
    let qk : PK → C.Pin ⊤ B.wire := fun k => C.act (Knobs.eval WB k) q
    have hqk_leg : LegalFam qk := fun P u =>
      C.legal_act ⊤ (fun _ => BK.wire) (fun _ => B.wire) (fun i => Knobs.eval WB (ieval u i)) (fun _ => q)
        (κ.allWire.legal_all BK.wire P) (κ.allWire.legal_all B.wire P)
        (legalFam_eval_const smK B.wire P u) ((C.pinAll ⊤ BK.wire).legal_all q P)
    have hqk_im : ∀ k : PK, qk k ∈ C.repr ⊤ (C.imageZone e.hom.graph.zone (Knobs.snd A.wire B.wire)) := fun k => by
      have hk_num : qk k ∈ C.repr ⊤ B.num := (hBK_num q).mp hq k
      obtain ⟨x, hx⟩ := e.bijective.2 (B.view (qk k) hk_num)
      obtain ⟨ak, hak, rfl⟩ := view_exists x
      exact (C.repr_image _ _ _).mpr ⟨C.pairPin ak (qk k), (e.hom.graph_iff hak hk_num).mpr hx, C.snd_pairPin _ _⟩
    obtain ⟨zk, hzk_leg, hzk_spec⟩ := C.lift_image (s := ⊤) (I := PK)
      (A := fun _ => Knobs.prod A.wire B.wire) (B := fun _ => B.wire)
      (U := fun _ => e.hom.graph.zone) (f := fun _ => Knobs.snd A.wire B.wire) (y := qk)
      (fun P _ => κ.allWire.legal_all _ P) (fun P _ => κ.allWire.legal_all _ P)
      (fun P _ => (C.zoneAll _).legal_all _ P) (fun P _ => (κ.allArr _ _).legal_all _ P) hqk_leg hqk_im
    have hpk_leg : LegalFam (fun k : K => C.act (Knobs.fst A.wire B.wire) (zk k)) := fun P u =>
      C.legal_act ⊤ (fun _ => Knobs.prod A.wire B.wire) (fun _ => A.wire)
        (fun _ => Knobs.fst A.wire B.wire) (fun i => zk (ieval u i))
        (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
        ((κ.allArr _ _).legal_all _ P) (hzk_leg P u)
    let p : C.Pin ⊤ AK.wire := C.tuple (s := ⊤) smK (fun k => C.act (Knobs.fst A.wire B.wire) (zk k))
    refine (C.repr_image Rz _ q).mpr ⟨C.pairPin p q, ?_, C.snd_pairPin _ _⟩
    refine (hRz_iff p q).mpr fun k => ?_
    rw [C.tuple_eval (s := ⊤) smK hWA hpk_leg k]
    change C.pairPin (C.act (Knobs.fst A.wire B.wire) (zk k)) (qk k) ∈ C.repr ⊤ e.hom.graph.zone
    rw [← (hzk_spec k).2, C.pairPin_fst_snd]
    exact (hzk_spec k).1
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := (C.repr_image _ _ p).mp hp
    obtain ⟨hwR, hwd⟩ := (C.repr_zoneInf _ _ ⊤ w).mp hw
    have hwd' := (C.repr_prod AK.num BK.den w).mp hwd
    rw [← C.pairPin_fst_snd w] at hwR
    have hk := (hRz_iff _ _).mp hwR
    refine (hAK_den _).mpr fun k => ?_
    have h1 := (hAK_num _).mp hwd'.1 k
    have h2 := (hBK_den _).mp hwd'.2 k
    have heq := (e.hom.graph_iff h1 (B.le ⊤ h2)).mp (hk k)
    rw [view_eq_zero_iff.mpr h2, ← e.hom.apply_zero] at heq
    exact view_eq_zero_iff.mp (e.bijective.1 heq)

omit [EngineHxLaws C] in
private theorem obj_ext {A B : C.Obj} (hw : A.wire = B.wire)
    (hn : hw ▸ A.num = B.num) (hd : hw ▸ A.den = B.den) : A = B := by
  cases A; cases B; dsimp only at hw hn hd; subst hw; subst hn; subst hd; rfl

theorem stack_power {O V : C.Obj} (v : R12EngineLift.XTR.Stack O V)
    (K : Obj.{0}) (hK : ledgerD.Small K) (smK : G.Small K) :
    R12EngineLift.XTR.Stack O (HXSysGlobal.Obj.pi smK (fun _ : K => V)) := by
  obtain ⟨I, hI, smI, s, ⟨e⟩⟩ := v
  let X := HXSysGlobal.Obj.pi smI (fun _ : I => O)
  have h1 : R12EngineLift.XTR.Stack O (HXSysGlobal.Obj.pi smK (fun _ : K => X)) :=
    ⟨ProdObj K I, small_prod_scale hK hI, small_prod_scale smK smI, Sector.full _, ⟨powProd smK smI O⟩⟩
  let sK : Sector (HXSysGlobal.Obj.pi smK (fun _ : K => X)) :=
    ⟨subPi smK (HXSysGlobal.Obj.legal_const X) (fun _ => s.lo) (fun P _ => (C.zoneAll _).legal_all s.lo.zone P),
     subPi smK (HXSysGlobal.Obj.legal_const X) (fun _ => s.hi) (fun P _ => (C.zoneAll _).legal_all s.hi.zone P),
     Sub.cut5_zone_le.mp (subzone_top (by
       intro x hx
       have hW : LegalFam (fun _ : K => X.wire) := fun P _ => κ.allWire.legal_all X.wire P
       have hlo_l : LegalFam (fun _ : K => s.lo.zone) := fun P _ => (C.zoneAll _).legal_all s.lo.zone P
       have hhi_l : LegalFam (fun _ : K => s.hi.zone) := fun P _ => (C.zoneAll _).legal_all s.hi.zone P
       exact (C.repr_pi (s := ⊤) smK smK hW hhi_l x).mpr fun k =>
         (Sub.cut5_zone_le.mpr s.le) ⊤ ((C.repr_pi (s := ⊤) smK smK hW hlo_l x).mp hx k)))⟩
  have hobj : sK.obj = HXSysGlobal.Obj.pi smK (fun _ : K => s.obj) := by
    refine obj_ext rfl ?_ ?_
    · change C.piZone smK (fun _ : K => s.hi.zone) = _
      exact (HXSysGlobal.Obj.piNum_eq smK (fun _ : K => s.obj) (HXSysGlobal.Obj.legal_const s.obj)).symm
    · change C.piZone smK (fun _ : K => s.lo.zone) = _
      exact (HXSysGlobal.Obj.piDen_eq smK (fun _ : K => s.obj) (HXSysGlobal.Obj.legal_const s.obj)).symm
  have h2 : R12EngineLift.XTR.Stack O (HXSysGlobal.Obj.pi smK (fun _ : K => s.obj)) :=
    hobj ▸ stack_sector h1 sK
  exact stack_iso h2 (isoPiConst smK e)

end PowerIso

end StackOps

/-! ## 2. Player Dials, Scale Comparisons, and `Play/Screen` -/

namespace PlayerDials

class Deep (G : Scale) : Prop where
  high : ledgerD ≤ G

theorem grow_changeBase {x y z : Hy ℝ} (h : W1.Grow y x 1) (k : W1.Grow x z 1) : W1.Grow y z 1 := by
  obtain ⟨m, hm⟩ := k
  obtain ⟨n, hn⟩ := h
  rw [abs_one, mul_one] at hn hm
  have h1 : (1 : Hy ℝ) ≤ max 2 |y| := le_trans (by norm_num) (le_max_left _ _)
  have h2 : max 2 |x| ≤ max 2 |y| ^ max 1 n := by
    apply max_le
    · exact (le_max_left (2 : Hy ℝ) |y|).trans
        ((pow_one _).symm.le.trans (pow_le_pow_right₀ h1 (le_max_left _ _)))
    · exact hn.trans (pow_le_pow_right₀ h1 (le_max_right _ _))
  refine ⟨max 1 n * m, ?_⟩
  rw [abs_one, mul_one, pow_mul]
  exact hm.trans (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) h2 m)

theorem mod_of_scale_le {A B : Scale} (h : A ≤ B) {x : Hy ℝ} (hx : A.Mod x) : B.Mod x :=
  grow_changeBase h hx

theorem tiny_of_scale_le {A B : Scale} (h : A ≤ B) {x : Hy ℝ} (hx : B.Tiny x) : A.Tiny x :=
  much_change h hx

theorem small_of_scale_le {A B : Scale} (h : A ≤ B) {I : Obj.{0}} (hx : A.Small I) : B.Small I :=
  ⟨hx.1, mod_of_scale_le h hx.2⟩

theorem small_hFin {G : Scale} {n : Hy ℕ} (h : G.Mod (hnatToReal n)) : G.Small (HFin n) := by
  refine ⟨(finite_fin n).out, ?_⟩
  change G.Mod (hnatToReal (hcard (HFin n)))
  rwa [card_fin]

theorem q_mod_of_le {i j : ℕ} {hj : j ≤ 510000000} (h : i ≤ j) :
    (W3.XTR.qScale j hj).Mod (Q i) := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [W3.XTR.qScale, scaleOf_mod (W3.XTR.qBelow i hj)]
    refine ⟨1, ?_⟩; rw [abs_one, mul_one, pow_one]; exact le_max_right _ _
  · rw [W3.XTR.qScale, scaleOf_mod (W3.XTR.qBelow j hj)]
    have h1 := q_separate hlt 1; rw [pow_one] at h1
    refine ⟨1, ?_⟩
    rw [abs_one, mul_one, pow_one, abs_of_nonneg (le_trans (by norm_num) (q_ge_two i))]
    exact h1.trans ((le_abs_self _).trans (le_max_right _ _))

theorem q_much_of_lt {i j : ℕ} (h : i < j) : W1.Much (Q i) 1 (Q j) := by
  intro ⟨n, hn⟩
  rw [abs_of_nonneg (le_trans (by norm_num) (q_ge_two j)),
    abs_of_nonneg (le_trans (by norm_num) (q_ge_two i)), max_eq_right (q_ge_two i),
    abs_one, mul_one] at hn
  have h1 := q_separate h (n + 1)
  have h2 : Q i ^ n < Q i ^ (n + 1) := by
    rw [pow_succ]
    have hpos : (0 : Hy ℝ) < Q i ^ n := pow_pos (lt_of_lt_of_le (by norm_num) (q_ge_two i)) n
    have hlt2 : (1 : Hy ℝ) < Q i := lt_of_lt_of_le (by norm_num) (q_ge_two i)
    nlinarith
  exact not_le_of_gt (hn.trans_lt h2) h1

theorem q_inv_much_of_lt {i j : ℕ} (h : i < j) : W1.Much (Q i) (Q j)⁻¹ 1 := by
  intro ⟨n, hn⟩
  have hpos : (0 : Hy ℝ) < Q j := lt_of_lt_of_le (by norm_num) (q_ge_two j)
  rw [abs_one] at hn
  apply q_much_of_lt h
  refine ⟨n, ?_⟩
  rw [abs_of_pos hpos, abs_one, mul_one]
  have hmul := mul_le_mul_of_nonneg_right hn hpos.le
  rw [abs_inv, abs_of_pos hpos] at hmul
  rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hmul

theorem ledgerD_eq_qScale : ledgerD = W3.XTR.qScale 510000000 le_rfl := rfl

theorem q_mod_ledgerD {i : ℕ} (h : i ≤ 510000000) : ledgerD.Mod (Q i) :=
  q_mod_of_le (hj := le_rfl) h

theorem q_mod_deep {G : Scale} [Deep G] {i : ℕ} (h : i ≤ 510000000) : G.Mod (Q i) :=
  mod_of_scale_le Deep.high (q_mod_ledgerD h)

theorem qn_mod_deep {G : Scale} [Deep G] {i : ℕ} (h : i ≤ 510000000) : G.Mod (hnatToReal (QN i)) :=
  q_mod_deep h

theorem polish_mod_deep (G : Scale) [Deep G] : G.Mod polish.v :=
  mod_of_scale_le Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 509000000) (j := 510000000) (by decide))
    (ErXtrClean.XTR.Lab.scale_moderate _))

theorem q_grow_peak {G : Scale} [Deep G] {i : ℕ} (h : i ≤ 509000000) :
    W1.Grow (peak G).val (Q i) 1 := by
  have hp_mod : G.Mod polish.v := polish_mod_deep G
  have h1 : W1.Grow polish.v (Q i) 1 := q_mod_of_le (hj := by decide) h
  have h2 : W1.Grow (peak G).val polish.v 1 := by
    have ha : G.Tiny (polish.v - (peak G).val) := res_approx hp_mod
    have hlt : |polish.v - (peak G).val| < 1 := by
      have h0 := ScaleExt.tiny_iff.mp ha 0; simpa only [pow_zero, inv_one] using h0
    have hle : |polish.v| ≤ |(peak G).val| + 1 := by
      have h := abs_sub_abs_le_abs_sub polish.v (peak G).val; linarith
    refine ⟨2, ?_⟩
    rw [abs_one, mul_one]
    have hm2 : (2 : Hy ℝ) ≤ max 2 |(peak G).val| := le_max_left _ _
    have hma : |(peak G).val| ≤ max 2 |(peak G).val| := le_max_right _ _
    nlinarith
  exact grow_changeBase h2 h1

theorem much_peak_of_lt {G : Scale} [Deep G] {j : ℕ} (h : 509000000 < j) :
    W1.Much (peak G).val (Q j)⁻¹ 1 := by
  have hp_mod : G.Mod polish.v := polish_mod_deep G
  have h1 : W1.Grow (Q 509000000) polish.v 1 :=
    (scaleOf_mod (W3.XTR.qBelow 509000000 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate _)
  have h2 : W1.Grow polish.v (peak G).val 1 := by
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
  exact much_change (grow_changeBase h1 h2) (q_inv_much_of_lt h)

/-! ### Dials Constants -/

abbrev aim (G : Scale) := res G W3.XTR.accuracy.v
abbrev price (G : Scale) := res G locPrice.v

abbrev catchMax : Hy ℝ := Q 502000000
abbrev δ : Hy ℝ := Q 503500000
abbrev δz : Hy ℤ := hnatToInt (QN 503500000)
abbrev clip : Hy ℝ := Q 504000000
abbrev clipZ : Hy ℤ := hnatToInt (QN 504000000)
abbrev J : Hy ℕ := QN 505000000
abbrev N : Hy ℕ := QN 506000000
abbrev K : Hy ℝ := Q 507000000
abbrev Kz : Hy ℤ := hnatToInt (QN 507000000)

abbrev jGoal (G : Scale) : G.R := res G (Q 505000000)
abbrev nGoal (G : Scale) : G.R := res G (Q 506000000)
abbrev dGoal (G : Scale) : G.R := res G δ

abbrev rawRad : Hy ℤ := hnatToInt (QN 507100000)
abbrev atomRad : Hy ℤ := hnatToInt (QN 507200000)

theorem small_bank (G : Scale) [Deep G] : G.Small Bank :=
  small_hFin (q_mod_deep (by decide))

theorem nonempty_bank : Nonempty Bank := by
  have h : (0 : Hy ℕ) < N := qn_pos 506000000
  obtain ⟨i, _⟩ := hFin_of_lt h
  exact ⟨i⟩

def live : Bit := std false
def spare : Bit := std true
def rev (s : Bit) : Bit := hyMap Bool.not s

@[simp] theorem rev_rev (s : Bit) : rev (rev s) = s := by
  obtain ⟨j, f, rfl⟩ := hy_single_germ s
  unfold rev; rw [hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => Bool.not_not (f k))

@[simp] theorem rev_plus : rev plus = minus := by
  unfold rev plus minus; rw [hyMap_std]; rfl

@[simp] theorem rev_minus : rev minus = plus := by
  unfold rev plus minus; rw [hyMap_std]; rfl

@[simp] theorem minus_ne : minus ≠ plus := signs_ne

theorem signs (s : Bit) : s = plus ∨ s = minus := by
  obtain ⟨j, f, rfl⟩ := hy_single_germ s
  rcases (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun k => (by cases f k <;> simp : f k = false ∨ f k = true)) with h | h
  · left; change germ j f = std false; rw [← germ_const j false]; exact germ_eq.mpr h
  · right; change germ j f = std true; rw [← germ_const j true]; exact germ_eq.mpr h

@[simp] theorem sides_ne : live ≠ spare := signs_ne.symm
@[simp] theorem spare_ne : spare ≠ live := signs_ne
theorem sides (s : Bit) : s = live ∨ s = spare := signs s

/-! ### `Play/Screen`: `tilt`, `Cloudy`, `screen`, `Solid` -/

def tilt (G : Scale) [Deep G] : Tilt G :=
  ⟨QN 509800000, qn_mod_deep (by decide), by
    have h := qn_pos 509800000
    obtain ⟨j, f, hf⟩ := hy_single_germ (QN 509800000)
    rw [← hf, show (0 : Hy ℕ) = germ j (fun _ => (0 : ℕ)) from (germ_const _ _).symm] at h
    rw [← hf, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [(hyPred₂_iff (· < ·)).mp h] with k hk; omega⟩

theorem tilt_B (G : Scale) [Deep G] : (tilt G).B = res G (Q 509800000) := rfl

private theorem two_eq_one_add_one_nat : (2 : Hy ℕ) = 1 + 1 := by
  change std (2 : ℕ) = hyMap₂ (· + ·) (std 1) (std 1)
  rw [hyMap₂_std]; rfl

theorem tilt_col_eq (G : Scale) [Deep G] : (tilt G).Col = TiltCol := by
  unfold Tilt.Col Tilt.m tilt TiltCol tiltCols
  dsimp only
  rw [two_eq_one_add_one_nat]

theorem tilt_col_mod (G : Scale) [Deep G] : locTier.Mod (hnatToReal (hcard (tilt G).Col)) := by
  rw [tilt_col_eq G, TiltCol, card_fin]; exact tilt_mod

theorem tilt_row_mod (G : Scale) [Deep G] : locTier.Mod (hnatToReal (hcard (tilt G).Row)) := by
  rw [Tilt.Row, card_fin]; unfold Tilt.m tilt; dsimp only
  rw [real_add_nat, real_mul_nat]
  have hm : locTier.Mod (Q 509800000) := q_mod (by decide)
  exact mod_add hm (mod_mul hm hm)

theorem tilt_col_small (G : Scale) [Deep G] : ledgerD.Small (tilt G).Col := by
  rw [tilt_col_eq G, TiltCol]
  refine small_hFin ?_
  have hm : ledgerD.Mod (Q 509800000) := q_mod_ledgerD (by decide)
  simp only [tiltCols, real_mul_nat, real_add_nat, real_one_nat]
  exact mod_mul (mod_add (mod_one _) (mod_one _)) (mod_add hm (mod_mul hm hm))

theorem tilt_col_small_G (G : Scale) [Deep G] : G.Small (tilt G).Col :=
  small_of_scale_le Deep.high (tilt_col_small G)

/-- Cloudiness (`HasCode` wrapper) giving `Testable` for all Hand/Key/Mat/Draw spaces. -/
class Cloudy (I : Obj.{0}) : Prop where
  code : HasCode I

theorem cloudy_bit : Cloudy Bit := ⟨code_bit⟩
theorem cloudy_prod {I J : Obj.{0}} [Cloudy I] [Cloudy J] : Cloudy (ProdObj I J) :=
  ⟨Cloudy.code.prod Cloudy.code⟩
theorem cloudy_arr {I J : Obj.{0}} [HFinite I] (m : locTier.Mod (hnatToReal (hcard I))) [Cloudy J] :
    Cloudy (Arr I J) := ⟨HasCode.arr m Cloudy.code⟩
theorem cloudy_hand (G : Scale) [Deep G] {I : Obj.{0}} [Cloudy I] : Cloudy ((tilt G).Hand I) := by
  let _ : HFinite (tilt G).Col := finite_fin _
  exact ⟨HasCode.arr (tilt_col_mod G) Cloudy.code⟩
theorem cloudy_test {I : Obj.{0}} [Cloudy I] : Testable I := Cloudy.code.test
theorem cloudy_rain : Cloudy Rain := by
  let _ : HFinite Throw := finite_fin _
  let _ : HFinite Level := finite_fin _
  let _ : HFinite Jog := finite_fin _
  exact ⟨⟨finite_prod, rainBits, rain_mod, rain_card.le⟩⟩

section Screen
variable {G : Scale} [Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {s : Tray (room Ω pos)}

theorem screen [Cloudy Ω]
    (pack : s.Packed (peak G)) (big : W1.Much (peak G).val (tilt G).B⁻¹.val s.share.val) :
    Nonempty (Projector (peak G) s (tilt G)) := by
  let _ : HFinite (tilt G).Col := finite_fin _
  let _ : HFinite (tilt G).Row := finite_fin _
  have cCoinΩ : Cloudy (ProdObj Coin Ω) := @cloudy_prod _ _ cloudy_bit inferInstance
  have cDraw : Cloudy (DitherCodec.Draw Ω) := @cloudy_prod _ _ cCoinΩ inferInstance
  have cMat : Cloudy (tilt G).Mat :=
    @cloudy_arr _ _ _ (tilt_col_mod G) (@cloudy_arr _ _ _ (tilt_row_mod G) cloudy_bit)
  let _ : Testable ((tilt G).Hand Ω) := (@cloudy_hand G _ Ω inferInstance).code.test
  let _ : Testable ((tilt G).Key Ω) := (@cloudy_hand G _ (ProdObj Coin Ω) cCoinΩ).code.test
  let _ : Testable ((tilt G).Hand (DitherCodec.Draw Ω)) := (@cloudy_hand G _ (DitherCodec.Draw Ω) cDraw).code.test
  let _ : Testable (tilt G).Mat := cMat.code.test
  exact pack.project (tilt G) big

/-- Requirement on the fixed space (for vertical transport). -/
structure Solid (O V : C.Obj) : Prop where
  stack : R12EngineLift.XTR.Stack O V
  mass : ¬ ledgerD.Tiny V.dim.val

theorem Solid.project {O : C.Obj} (h : Solid O V) (P : Projector (peak G) s (tilt G))
    (big : W1.Much (peak G).val (tilt G).B⁻¹.val s.share.val) :
    Solid O P.screen.obj := by
  refine ⟨StackOps.stack_sector (StackOps.stack_power h.stack (tilt G).Col (tilt_col_small G) (tilt_col_small_G G)) P.screen, ?_⟩
  have hsh : s.lab.mass = s.share * V.dim := by
    unfold Tray.share; rw [room_mass pos, div_mul_cancel₀ _ pos.ne']
  have hBpos : (0 : Hy ℝ) < (tilt G).B.val := (tilt G).B_pos
  have hSpos : (0 : Hy ℝ) < s.share.val := s.share_pos
  have hVpos : (0 : Hy ℝ) < V.dim.val := pos
  have hMge : (tilt G).B.val * (tilt G).B.val ≤ (tilt G).M.val := by
    have hMB : (tilt G).M.val = (tilt G).B.val + (tilt G).B.val * (tilt G).B.val :=
      congrArg Subtype.val (tilt G).MB
    linarith only [hMB, hBpos]
  have hδ_half : P.δ.val ≤ ((tilt G).M * s.lab.mass).val / 2 := by
    by_contra hlt; push Not at hlt
    apply P.tiny
    refine ⟨1, ?_⟩
    have hm_pos : (0 : Hy ℝ) < ((tilt G).M * s.lab.mass).val := mul_pos (tilt G).M_pos s.lab.mass_pos
    have hge2 : (2 : Hy ℝ) ≤ max 2 |(peak G).val| := le_max_left _ _
    rw [pow_one, abs_of_pos hm_pos, abs_of_nonneg (le_trans (div_nonneg hm_pos.le (by norm_num)) hlt.le)]
    calc ((tilt G).M * s.lab.mass).val = 2 * (((tilt G).M * s.lab.mass).val / 2) := by ring
      _ ≤ max 2 |(peak G).val| * P.δ.val := mul_le_mul hge2 hlt.le (div_nonneg hm_pos.le (by norm_num)) (by positivity)
  have hBsh : (1 : Hy ℝ) ≤ (tilt G).B.val * s.share.val := by
    by_contra hlt; push Not at hlt
    apply big
    refine ⟨1, ?_⟩
    have hge2 : (2 : Hy ℝ) ≤ max 2 |(peak G).val| := le_max_left _ _
    rw [pow_one, abs_of_pos hSpos, show |(tilt G).B⁻¹.val| = (tilt G).B.val⁻¹ from abs_of_pos (inv_pos.mpr hBpos)]
    have h1 : s.share.val < (tilt G).B.val⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hBpos]; rwa [mul_comm]
    calc s.share.val ≤ 2 * (tilt G).B.val⁻¹ := by linarith [inv_pos.mpr hBpos]
      _ ≤ max 2 |(peak G).val| * (tilt G).B.val⁻¹ := mul_le_mul_of_nonneg_right hge2 (inv_pos.mpr hBpos).le
  have hBge : (1 : Hy ℝ) ≤ (tilt G).B.val := by
    have h1 : (1 : Hy ℝ) ≤ hnatToReal (tilt G).b := by
      have h0 := (tilt G).one
      obtain ⟨j, f, hf⟩ := hy_single_germ (tilt G).b
      rw [← hf, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm] at h0
      rw [← hf, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
      unfold hnatToReal; rw [hyMap_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [(hyPred₂_iff (· ≤ ·)).mp h0] with k hk; exact_mod_cast hk
    have hr := res_mono (mod_one G) (tilt G).mod h1
    rwa [res_one] at hr
  have hdim_ge : V.dim.val / 2 ≤ P.screen.obj.dim.val := by
    have hsize : (P.codec.n * s.lab.mass).val - P.δ.val ≤ P.screen.obj.dim.val := by
      have h1 : -(P.δ.val) ≤ P.screen.obj.dim.val - (P.codec.n * s.lab.mass).val := (abs_le.mp P.codec.size).1
      linarith only [h1]
    have hmn : ((tilt G).M * s.lab.mass).val ≤ (P.codec.n * s.lab.mass).val :=
      mul_le_mul_of_nonneg_right P.codec.many s.lab.mass_pos.le
    have hmany : ((tilt G).M * s.lab.mass).val - P.δ.val ≤ P.screen.obj.dim.val := by linarith only [hsize, hmn]
    have hprod : V.dim.val ≤ ((tilt G).M * s.lab.mass).val := by
      have hsh' : s.lab.mass.val = s.share.val * V.dim.val := congrArg Subtype.val hsh
      change V.dim.val ≤ (tilt G).M.val * s.lab.mass.val
      rw [hsh']
      have h1 : (1 : Hy ℝ) ≤ (tilt G).B.val * ((tilt G).B.val * s.share.val) := by
        calc (1 : Hy ℝ) = 1 * 1 := by ring
          _ ≤ (tilt G).B.val * ((tilt G).B.val * s.share.val) := mul_le_mul hBge hBsh (by norm_num) hBpos.le
      have h2 : (1 : Hy ℝ) ≤ (tilt G).M.val * s.share.val := by
        calc (1 : Hy ℝ) ≤ (tilt G).B.val * (tilt G).B.val * s.share.val := by linarith only [h1]
          _ ≤ (tilt G).M.val * s.share.val := mul_le_mul_of_nonneg_right hMge hSpos.le
      have h3 := mul_le_mul_of_nonneg_right h2 hVpos.le
      linarith only [h3]
    have hhalf : ((tilt G).M * s.lab.mass).val / 2 ≤ P.screen.obj.dim.val := by linarith only [hmany, hδ_half]
    linarith only [hhalf, hprod]
  intro htiny
  apply h.mass
  have h2 := tiny_mul_mod htiny (mod_two ledgerD)
  have habs : |V.dim.val| ≤ |P.screen.obj.dim.val * 2| := by
    rw [abs_of_pos hVpos, abs_mul, abs_of_pos (by norm_num : (0 : Hy ℝ) < 2),
      abs_of_nonneg (le_trans (div_nonneg hVpos.le (by norm_num)) hdim_ge)]
    linarith only [hdim_ge]
  exact tiny_of_abs_le h2 habs

end Screen

end PlayerDials

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

import Conjectures.Bsd.S1P751XtrLiveScores.M01ScaleTools

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   HXSysGlobal subspace, morphism, hyperproduct, join, sector, and stack
   operations adapted for S1P751XtrLiveScores without Writes O or IDC. -/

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
open scoped Classical

/-! ## 1. Plot and EnginePlot legality combinators -/

section PlotHelpers
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ}

theorem indexPlot_const (P : Probe) (I : Obj.{0}) :
    EnginePlot.IndexPlot (P := P) (fun _ => I) := by
  obtain ⟨j1, α, hP⟩ := obj_single_tok P.obj
  obtain ⟨j2, β, hI⟩ := obj_single_tok I
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  refine ⟨j, fun k => α (r1 k), fun k _ => β (r2 k), atStage hP r1, fun p => ?_⟩
  obtain ⟨r, a, ha⟩ := exists_pay ((tok_payload p).trans (atStage hP r1))
  exact ⟨r, a, ha.symm, atStage (atStage hI r2) r⟩

theorem indexPlot_const_rc (P : Probe) (I : Obj.{0}) :
    RcPortalVerbatim.HXGlobal.IndexPlot (P := P) (fun _ => I) :=
  indexPlot_const P I

theorem boxedU_of_internal {P : Probe} {I : Obj.{0}} {f : P → I}
    (hf : IsInternal (A := P.obj) f) :
    EnginePlot.BoxedU (P := P) (I := fun _ => I) f := by
  obtain ⟨u, rfl⟩ := hf
  constructor
  · obtain ⟨j, α, β, hP, hI⟩ := obj_pair_tok P.obj I
    obtain ⟨rf, fv, ef⟩ := exists_pay ((tok_payload u).trans (arrTok hP hI))
    have hP' := atStage hP rf
    have hI' := atStage hI rf
    refine ⟨rf.stage, fun k => α (rf k), fun k a => D.mk (β (rf k)) (fv k a), hP', fun p => ?_⟩
    obtain ⟨r, a, ha⟩ := exists_pay ((tok_payload p).trans hP')
    refine ⟨r, a, ha.symm, ?_⟩
    exact evalPay (atStage hI' r) (payAt ef.symm r) ha.symm
  · intro _ _
    exact ⟨u, fun _ => rfl⟩

theorem row_of_legalFam {P : Probe} {I : Obj.{0}} {α : I → Type*} {S : Space}
    [∀ i, Law (α i) S] {x : ∀ i, α i} (hx : LegalFam x) :
    EnginePlot.Row (P := P) (I := fun _ => I) (fun _ i => x i) := by
  intro Q u k hk
  by_cases hne : Nonempty Q
  · obtain ⟨q0⟩ := hne
    obtain ⟨a, ha⟩ := hk.2 q0 (fun _ => rfl)
    have heq : ∀ q : Q, k q = ieval a q := fun q => payload_inj (ha q)
    have hplot := hx Q a
    convert hplot using 1
    funext q
    rw [heq q]
  · exact S.empty hne _

theorem row_const {P : Probe} {I : Obj.{0}} {α : Type*} {S : Space}
    [Law α S] [AllLegal α] (x : α) :
    EnginePlot.Row (P := P) (I := fun _ => I) (fun _ _ => x) :=
  row_of_legalFam (fun Q _ => AllLegal.legal_all x Q)

theorem small_testable {G : Scale} {I : Obj.{0}} (sm : G.Small I) : Testable I := by
  refine ⟨sm.1, 1, ?_⟩
  rw [underN, pow_one]
  exact real_le_iff.mp ((le_abs_self _).trans (le_of_lt (ErXtrClean.XTR.Lab.mod_horizon sm.2)))

end PlotHelpers

/-! ## 2. Zone dimension and leak calculus -/

section ZoneOps
variable {G : Scale} {κ : Sig G} (C : HXSysGlobal G κ)

theorem zone_length_bot (A : κ.Wire) : C.length (C.botZone A) = 0 := by
  have hcut : C.cutZone (C.botZone A) (Knobs.id A) = C.botZone A := by
    apply C.ext; ext x
    rw [C.repr_cut, C.repr_bot, C.act_id]
    simp
  have him : C.imageZone (C.botZone A) (Knobs.id A) = C.botZone A := by
    apply C.ext; ext y
    rw [C.repr_image, C.repr_bot]
    simp [C.act_id, eq_comm]
  have hr := C.rank_length (C.botZone A) (Knobs.id A)
  rw [hcut, him] at hr
  linarith

theorem zone_length_nonneg {A : κ.Wire} (U : C.Zone A) : 0 ≤ C.length U := by
  rw [← zone_length_bot C A]
  exact C.length_mono (C.botZone A) U (by rw [C.repr_bot]; exact bot_le)

theorem zone_eq_of_le_of_length_ge {A : κ.Wire} {U V : C.Zone A}
    (hle : U ≤ V) (hdim : C.length V ≤ C.length U) : U = V := by
  have heq : C.length V - C.length U = 0 :=
    le_antisymm (sub_nonpos.mpr hdim) (sub_nonneg.mpr (C.length_mono U V (hle ⊤)))
  have hrev : C.repr ⊤ V ≤ C.repr ⊤ U :=
    (C.detect ⊤ U V (hle ⊤)).mpr (by rw [heq]; exact much_zero G.v)
  exact C.ext U V (le_antisymm (hle ⊤) hrev)

theorem zone_length_image_of_inj {A B : κ.Wire} (U : C.Zone A) (f : κ.Arr A B)
    (hinj : ∀ x : C.Pin ⊤ A, x ∈ C.repr ⊤ U → C.act f x = 0 → x = 0) :
    C.length (C.imageZone U f) = C.length U := by
  have hcut : C.cutZone U f = C.botZone A := by
    apply C.ext; ext x
    rw [C.repr_cut, C.repr_bot, AddSubgroup.mem_bot]
    exact ⟨fun ⟨hx, hf⟩ => hinj x hx hf, fun hx => by rw [hx]; exact ⟨(C.repr ⊤ U).zero_mem, C.act_zero f⟩⟩
  have hr := C.rank_length U f
  rw [hcut, zone_length_bot C A, zero_add] at hr
  exact hr

theorem zone_length_prod {A B : κ.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.length (C.prodZone U V) = C.length U + C.length V := by
  have him : C.imageZone (C.prodZone U V) (Knobs.snd A B) = V := by
    apply C.ext; ext y
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ((C.repr_prod U V z).mp hz).2
    · intro hy
      refine ⟨C.pairPin 0 y, (C.repr_prod U V _).mpr ?_, C.snd_pairPin 0 y⟩
      rw [C.fst_pairPin, C.snd_pairPin]
      exact ⟨(C.repr ⊤ U).zero_mem, hy⟩
  have hcut : C.cutZone (C.prodZone U V) (Knobs.snd A B) = C.imageZone U (Knobs.inl A B) := by
    apply C.ext; ext z
    rw [C.repr_cut, C.repr_prod, C.repr_image]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      refine ⟨C.act (Knobs.fst A B) z, h1, ?_⟩
      have hp := C.pairPin_fst_snd z
      rw [h2] at hp
      unfold HXSysGlobal.pairPin at hp
      rw [C.act_zero, add_zero] at hp
      exact hp
    · rintro ⟨x, hx, rfl⟩
      rw [← C.act_comp, ← C.act_comp, κ.coherent.fst_inl, κ.coherent.snd_inl,
        C.act_id, C.act_zero_map]
      exact ⟨⟨hx, (C.repr ⊤ V).zero_mem⟩, rfl⟩
  have hinj : C.length (C.imageZone U (Knobs.inl A B)) = C.length U := by
    apply zone_length_image_of_inj
    intro x _ h0
    have := congrArg (C.act (Knobs.fst A B)) h0
    rw [← C.act_comp, κ.coherent.fst_inl, C.act_id, C.act_zero] at this
    exact this
  have hr := C.rank_length (C.prodZone U V) (Knobs.snd A B)
  rw [hcut, him, hinj] at hr
  exact hr.symm

theorem zone_length_inf_add_sup {A : κ.Wire} (U V : C.Zone A) :
    C.length (C.zoneInf U V) + C.length (C.zoneSup U V) = C.length U + C.length V := by
  have hcut : C.imageZone (C.cutZone (C.prodZone U V) (Knobs.add A)) (Knobs.fst A A) =
      C.zoneInf U V := by
    apply C.ext; ext x
    rw [C.repr_image, C.repr_zoneInf]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [C.repr_cut, C.repr_prod, Knobs.add, C.act_add_map] at hz
      have hneg : C.act (Knobs.snd A A) z = -C.act (Knobs.fst A A) z :=
        eq_neg_of_add_eq_zero_right hz.2
      exact ⟨hz.1.1, by simpa [hneg] using (C.repr ⊤ V).neg_mem hz.1.2⟩
    · rintro ⟨hu, hv⟩
      refine ⟨C.pairPin x (-x), ?_, C.fst_pairPin x (-x)⟩
      rw [C.repr_cut, C.repr_prod, Knobs.add, C.act_add_map, C.fst_pairPin, C.snd_pairPin, add_neg_cancel]
      exact ⟨⟨hu, (C.repr ⊤ V).neg_mem hv⟩, rfl⟩
  have hlen : C.length (C.cutZone (C.prodZone U V) (Knobs.add A)) = C.length (C.zoneInf U V) := by
    rw [← hcut]
    symm
    apply zone_length_image_of_inj
    intro z hz hfst
    rw [C.repr_cut, Knobs.add, C.act_add_map, hfst, zero_add] at hz
    have hp := C.pairPin_fst_snd z
    rw [hfst, hz.2] at hp
    unfold HXSysGlobal.pairPin at hp
    rw [C.act_zero, C.act_zero, add_zero] at hp
    exact hp.symm
  have hr := C.rank_length (C.prodZone U V) (Knobs.add A)
  rw [hlen, zone_length_prod] at hr
  exact hr

/-- Split exact sequence length formula for zones. -/
theorem zone_length_split {A B : κ.Wire} (U : C.Zone A) (V : C.Zone B)
    (f : κ.Arr A B) (g : κ.Arr B A)
    (hf : C.imageZone U f ≤ V)
    (hg : ∀ y : C.Pin ⊤ B, y ∈ C.repr ⊤ V → C.act g y ∈ C.repr ⊤ U ∧ C.act f (C.act g y) = y) :
    C.length U = C.length (C.cutZone U f) + C.length V := by
  have him : C.imageZone U f = V := by
    apply C.ext; ext y
    constructor
    · exact fun hy => hf ⊤ hy
    · intro hy
      rw [C.repr_image]
      exact ⟨C.act g y, (hg y hy).1, (hg y hy).2⟩
  rw [← him]
  exact (C.rank_length U f).symm

end ZoneOps

/-! ## 3. Subspace dimension, modularity, and leak calculus -/

namespace SubOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {X Y Z : C.Obj}

theorem sub_bot_dim (X : C.Obj) : (⊥ : X.Sub).dim = 0 :=
  sub_self (C.length X.den)

theorem sub_top_dim (X : C.Obj) : (⊤ : X.Sub).dim = X.dim := rfl

theorem sub_dim_mono {U V : X.Sub} (h : U ≤ V) : U.dim ≤ V.dim :=
  Sub.cut5_dim_mono h

theorem sub_dim_nonneg (U : X.Sub) : 0 ≤ U.dim := by
  rw [← sub_bot_dim X]
  exact sub_dim_mono bot_le

theorem sub_dim_le (U : X.Sub) : U.dim ≤ X.dim :=
  sub_dim_mono le_top

theorem sub_eq_of_le_of_dim_ge {U V : X.Sub} (h : U ≤ V) (hd : V.dim ≤ U.dim) : U = V := by
  have hle : U.zone ≤ V.zone := Sub.cut5_zone_le.mpr h
  have hlen : C.length V.zone ≤ C.length U.zone := by
    unfold Sub.dim at hd; linarith
  have hz := zone_eq_of_le_of_length_ge C hle hlen
  cases U; cases V; cases hz; rfl

theorem sub_dim_inf_add_sup (U V : X.Sub) : (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  change (C.length (C.zoneInf U.zone V.zone) - C.length X.den) +
    (C.length (C.zoneSup U.zone V.zone) - C.length X.den) =
    (C.length U.zone - C.length X.den) + (C.length V.zone - C.length X.den)
  linarith [zone_length_inf_add_sup C U.zone V.zone]

def subLeak (U V : X.Sub) : G.R := U.dim - (U ⊓ V).dim

theorem subLeak_eq (U V : X.Sub) : subLeak U V = (U ⊔ V).dim - V.dim := by
  unfold subLeak
  linarith [sub_dim_inf_add_sup U V]

theorem subLeak_nonneg (U V : X.Sub) : 0 ≤ subLeak U V :=
  sub_nonneg.mpr (sub_dim_mono inf_le_left)

theorem subLeak_eq_zero {U V : X.Sub} : subLeak U V = 0 ↔ U ≤ V := by
  constructor
  · intro h
    have hd : U.dim ≤ (U ⊓ V).dim := by unfold subLeak at h; linarith
    have heq : U ⊓ V = U := sub_eq_of_le_of_dim_ge inf_le_left hd
    rw [← heq]
    exact inf_le_right
  · intro h
    unfold subLeak
    rw [inf_eq_left.mpr h, sub_self]

theorem subLeak_top (U : X.Sub) : subLeak U ⊤ = 0 := subLeak_eq_zero.mpr le_top
theorem subLeak_bot (U : X.Sub) : subLeak U ⊥ = U.dim := by
  unfold subLeak; rw [inf_bot_eq, sub_bot_dim, sub_zero]
theorem bot_subLeak (U : X.Sub) : subLeak ⊥ U = 0 := subLeak_eq_zero.mpr bot_le
theorem subLeak_bot_left (U : X.Sub) : subLeak ⊥ U = 0 := bot_subLeak U
theorem subLeak_self (U : X.Sub) : subLeak U U = 0 := subLeak_eq_zero.mpr le_rfl
theorem top_subLeak (U : X.Sub) : subLeak ⊤ U = X.dim - U.dim := by
  unfold subLeak; rw [top_inf_eq]; rfl

theorem subLeak_mono_left {U V : X.Sub} (h : U ≤ V) (W : X.Sub) : subLeak U W ≤ subLeak V W := by
  rw [subLeak_eq, subLeak_eq]
  exact sub_le_sub (sub_dim_mono (sup_le_sup h le_rfl)) le_rfl

theorem subLeak_anti_right (U : X.Sub) {V W : X.Sub} (h : V ≤ W) : subLeak U W ≤ subLeak U V :=
  sub_le_sub le_rfl (sub_dim_mono (inf_le_inf le_rfl h))

theorem subLeak_mono_right (U : X.Sub) {V W : X.Sub} (h : V ≤ W) : subLeak U W ≤ subLeak U V :=
  subLeak_anti_right U h

theorem subLeak_le_dim (U V : X.Sub) : subLeak U V ≤ U.dim := by
  simpa only [subLeak_bot] using subLeak_anti_right U (bot_le : ⊥ ≤ V)

theorem subLeak_inf (U V W : X.Sub) : subLeak U (V ⊓ W) = subLeak U V + subLeak (U ⊓ V) W := by
  unfold subLeak; rw [← inf_assoc]; ring

theorem sup_subLeak (U V W : X.Sub) : subLeak (U ⊔ V) W = subLeak U (V ⊔ W) + subLeak V W := by
  rw [subLeak_eq, subLeak_eq, subLeak_eq, sup_assoc]; ring

theorem subLeak_triangle (U V W : X.Sub) : subLeak U W ≤ subLeak U V + subLeak V W := by
  calc
    subLeak U W ≤ subLeak U (V ⊓ W) := subLeak_anti_right U inf_le_right
    _ = subLeak U V + subLeak (U ⊓ V) W := subLeak_inf U V W
    _ ≤ subLeak U V + subLeak V W := add_le_add le_rfl (subLeak_mono_left inf_le_right W)

theorem subLeak_inf_le (U V W Z : X.Sub) : subLeak (U ⊓ V) (W ⊓ Z) ≤ subLeak U W + subLeak V Z := by
  rw [subLeak_inf]
  exact add_le_add (subLeak_mono_left inf_le_left W)
    (subLeak_mono_left (inf_le_left.trans inf_le_right) Z)

theorem subLeak_sup_le (U V W Z : X.Sub) : subLeak (U ⊔ V) (W ⊔ Z) ≤ subLeak U W + subLeak V Z := by
  rw [sup_subLeak]
  exact add_le_add (subLeak_anti_right U (le_sup_left.trans le_sup_right))
    (subLeak_anti_right V le_sup_right)

theorem sub_mem_sup {U V : X.Sub} {s : Obs G} {x : X.El s} :
    (U ⊔ V).contains x ↔ ∃ u, U.contains u ∧ ∃ v, V.contains v ∧ u + v = x := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  rw [Sub.view_mem]
  change p ∈ C.repr s (C.zoneSup U.zone V.zone) ↔ _
  rw [C.repr_zoneSup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨X.view a (U.hi s ha), ⟨a, ha, rfl⟩, X.view b (V.hi s hb), ⟨b, hb, rfl⟩, ?_⟩
    change X.view (a + b) _ = X.view (a + b) _
    rfl
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, he⟩
    have hdiff : a + b - p ∈ C.repr s X.den := view_eq_iff.mp he
    have hp' : p = a + (b - (a + b - p)) := by abel
    refine ⟨a, ha, b - (a + b - p), (C.repr s V.zone).sub_mem hb (V.lo s hdiff), hp'.symm⟩

theorem sub_mem_zero {s : Obs G} (U : X.Sub) : U.contains (0 : X.El s) :=
  ⟨0, (C.repr s U.zone).zero_mem, rfl⟩

theorem sub_mem_top {s : Obs G} (x : X.El s) : (⊤ : X.Sub).contains x := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  exact ⟨p, hp, rfl⟩

theorem sub_mem_bot {s : Obs G} {x : X.El s} : (⊥ : X.Sub).contains x ↔ x = 0 := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  rw [Sub.view_mem, view_eq_zero_iff]
  rfl

theorem sub_le_iff_top {U V : X.Sub} : U ≤ V ↔ ∀ x : X.El ⊤, U.contains x → V.contains x := by
  constructor
  · intro h x hx; exact h hx
  · intro h
    apply Sub.cut5_zone_le.mp
    apply subzone_top
    intro p hp
    have hu : U.contains (X.view p (U.hi ⊤ hp)) := ⟨p, hp, rfl⟩
    exact (Sub.view_mem V (U.hi ⊤ hp)).mp (h _ hu)

end SubOps

/-! ## 4. Morphism rank-nullity, leak contraction, and hyperproduct operations -/

namespace HomOps
open SubOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {X Y Z : C.Obj}

def idHom (X : C.Obj) : Hom X X :=
  Hom.descend X X (Knobs.id X.wire)
    (fun h => by rwa [C.act_id]) (fun h => by rwa [C.act_id])

theorem idHom_apply {s : Obs G} (x : X.El s) : idHom X x = x := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  change X.view (C.act (Knobs.id X.wire) p) _ = X.view p hp
  rw [view_eq_iff, C.act_id, sub_self]
  exact (C.repr s X.den).zero_mem

def ker (f : Hom X Y) : X.Sub := f.preimage ⊥
def range (f : Hom X Y) : Y.Sub := f.image ⊤

theorem mem_ker (f : Hom X Y) {s : Obs G} {x : X.El s} :
    (ker f).contains x ↔ f x = 0 := by
  rw [ker, Hom.mem_preimage, sub_mem_bot]

theorem mem_range (f : Hom X Y) {s : Obs G} {y : Y.El s} :
    (range f).contains y ↔ ∃ x, f x = y := by
  rw [range, Hom.mem_image]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, sub_mem_top x, h⟩⟩

theorem image_mono (f : Hom X Y) {U V : X.Sub} (h : U ≤ V) : f.image U ≤ f.image V := by
  intro s y hy
  obtain ⟨x, hx, rfl⟩ := (f.mem_image U y).mp hy
  exact (f.mem_image V _).mpr ⟨x, h hx, rfl⟩

theorem preimage_mono (f : Hom X Y) {U V : Y.Sub} (h : U ≤ V) : f.preimage U ≤ f.preimage V := by
  intro s x hx
  exact (f.mem_preimage V x).mpr (h ((f.mem_preimage U x).mp hx))

theorem image_le_iff (f : Hom X Y) {U : X.Sub} {V : Y.Sub} :
    f.image U ≤ V ↔ U ≤ f.preimage V := by
  constructor
  · intro h s x hx
    exact (f.mem_preimage V x).mpr (h ((f.mem_image U (f x)).mpr ⟨x, hx, rfl⟩))
  · intro h s y hy
    obtain ⟨x, hx, rfl⟩ := (f.mem_image U y).mp hy
    exact (f.mem_preimage V x).mp (h hx)

theorem image_sup (f : Hom X Y) (U V : X.Sub) :
    f.image (U ⊔ V) = f.image U ⊔ f.image V := by
  apply le_antisymm
  · rw [image_le_iff]
    exact sup_le ((image_le_iff f).mp le_sup_left) ((image_le_iff f).mp le_sup_right)
  · exact sup_le (image_mono f le_sup_left) (image_mono f le_sup_right)

theorem preimage_inf (f : Hom X Y) (U V : Y.Sub) :
    f.preimage (U ⊓ V) = f.preimage U ⊓ f.preimage V := by
  apply le_antisymm
  · exact le_inf (preimage_mono f inf_le_left) (preimage_mono f inf_le_right)
  · intro s x hx
    rw [Sub.mem_inf, Hom.mem_preimage, Hom.mem_preimage] at hx
    exact (Hom.mem_preimage f (U ⊓ V) x).mpr (Sub.mem_inf.mpr hx)

theorem image_inf_preimage (f : Hom X Y) (U : X.Sub) (V : Y.Sub) :
    f.image (U ⊓ f.preimage V) = f.image U ⊓ V := by
  apply le_antisymm
  · exact le_inf (image_mono f inf_le_left) ((image_le_iff f).mpr inf_le_right)
  · intro s y hy
    rw [Sub.mem_inf, Hom.mem_image] at hy
    obtain ⟨⟨x, hx, rfl⟩, hyV⟩ := hy
    exact (Hom.mem_image f _ _).mpr ⟨x, Sub.mem_inf.mpr ⟨hx, (Hom.mem_preimage f V x).mpr hyV⟩, rfl⟩

/-- Rank-nullity theorem for morphisms on `HXSysGlobal.Obj`. -/
theorem dim_inf_ker_add_image (f : Hom X Y) (U : X.Sub) :
    (U ⊓ ker f).dim + (f.image U).dim = U.dim := by
  let L := f.leftGraph U
  have h1 : C.imageZone L (Knobs.fst X.wire Y.wire) = U.zone := by
    apply C.ext; ext x
    rw [Hom.proj_fst (X := X) (Y := Y)]
    constructor
    · rintro ⟨y, hy⟩
      exact (f.pair_left.mp hy).1
    · intro hx
      obtain ⟨y, hy, he⟩ := view_exists (f (X.view x (U.hi ⊤ hx)))
      exact ⟨y, f.pair_left.mpr ⟨hx, hy, he.symm⟩⟩
  have hk1 : C.cutZone L (Knobs.fst X.wire Y.wire) = C.prodZone (C.botZone X.wire) Y.den := by
    apply C.ext; ext z
    rw [C.repr_cut, C.repr_prod, C.repr_bot, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨hz, hfst⟩
      have hp := C.pairPin_fst_snd z
      rw [← hp] at hz
      obtain ⟨hx, hy, he⟩ := f.pair_left.mp hz
      have h0 : X.view (C.act (Knobs.fst X.wire Y.wire) z) (U.hi ⊤ hx) = 0 :=
        view_eq_zero_iff.mpr (by rw [hfst]; exact (C.repr ⊤ X.den).zero_mem)
      rw [h0, f.apply_zero, eq_comm, view_eq_zero_iff] at he
      exact ⟨hfst, he⟩
    · rintro ⟨hfst, hsnd⟩
      refine ⟨?_, hfst⟩
      rw [← C.pairPin_fst_snd z]
      refine f.pair_left.mpr ⟨by rw [hfst]; exact (C.repr ⊤ U.zone).zero_mem, Y.le ⊤ hsnd, ?_⟩
      have h0 : X.view (C.act (Knobs.fst X.wire Y.wire) z)
          (U.hi ⊤ (by rw [hfst]; exact (C.repr ⊤ U.zone).zero_mem)) = 0 :=
        view_eq_zero_iff.mpr (by rw [hfst]; exact (C.repr ⊤ X.den).zero_mem)
      rw [h0, f.apply_zero, eq_comm, view_eq_zero_iff]
      exact hsnd
  have hr1 := C.rank_length L (Knobs.fst X.wire Y.wire)
  rw [h1, hk1, zone_length_prod, zone_length_bot, zero_add] at hr1
  -- So length L = length U.zone + length Y.den.
  have h2 : C.imageZone L (Knobs.snd X.wire Y.wire) = (f.image U).zone := (f.image_zone U).symm
  have hk2 : C.cutZone L (Knobs.snd X.wire Y.wire) =
      C.prodZone (U ⊓ ker f).zone (C.botZone Y.wire) := by
    apply C.ext; ext z
    rw [C.repr_cut, C.repr_prod, C.repr_bot, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨hz, hsnd⟩
      have hp := C.pairPin_fst_snd z
      rw [← hp] at hz
      obtain ⟨hx, hy, he⟩ := f.pair_left.mp hz
      have h0 : Y.view (C.act (Knobs.snd X.wire Y.wire) z) hy = 0 :=
        view_eq_zero_iff.mpr (by rw [hsnd]; exact (C.repr ⊤ Y.den).zero_mem)
      rw [h0] at he
      have hmem : (U ⊓ ker f).contains (X.view (C.act (Knobs.fst X.wire Y.wire) z) (U.hi ⊤ hx)) :=
        Sub.mem_inf.mpr ⟨⟨_, hx, rfl⟩, (mem_ker f).mpr he⟩
      exact ⟨(Sub.view_mem (U ⊓ ker f) (U.hi ⊤ hx)).mp hmem, hsnd⟩
    · rintro ⟨hx, hsnd⟩
      have hxu : C.act (Knobs.fst X.wire Y.wire) z ∈ C.repr ⊤ U.zone :=
        (Sub.cut5_zone_le.mpr inf_le_left) ⊤ hx
      have hmem := (Sub.view_mem (U ⊓ ker f) (U.hi ⊤ hxu)).mpr hx
      have hfk : f (X.view (C.act (Knobs.fst X.wire Y.wire) z) (U.hi ⊤ hxu)) = 0 :=
        (mem_ker f).mp (Sub.mem_inf.mp hmem).2
      refine ⟨?_, hsnd⟩
      rw [← C.pairPin_fst_snd z]
      refine f.pair_left.mpr ⟨hxu, by rw [hsnd]; exact (C.repr ⊤ Y.num).zero_mem, ?_⟩
      rw [hfk]
      exact (view_eq_zero_iff.mpr (by rw [hsnd]; exact (C.repr ⊤ Y.den).zero_mem)).symm
  have hr2 := C.rank_length L (Knobs.snd X.wire Y.wire)
  rw [h2, hk2, zone_length_prod, zone_length_bot, add_zero] at hr2
  unfold Sub.dim
  linarith [hr1, hr2]

theorem dim_image_le (f : Hom X Y) (U : X.Sub) : (f.image U).dim ≤ U.dim := by
  linarith [dim_inf_ker_add_image f U, sub_dim_nonneg (U ⊓ ker f)]

theorem leak_image (f : Hom X Y) (U : X.Sub) (V : Y.Sub) :
    subLeak (f.image U) V = subLeak U (f.preimage V) := by
  unfold subLeak
  rw [← image_inf_preimage f U V]
  have h1 := dim_inf_ker_add_image f U
  have h2 := dim_inf_ker_add_image f (U ⊓ f.preimage V)
  have hker : ker f ≤ f.preimage V := preimage_mono f bot_le
  have heq : (U ⊓ f.preimage V) ⊓ ker f = U ⊓ ker f := by
    rw [inf_assoc, inf_eq_right.mpr hker]
  rw [heq] at h2
  linarith

theorem leak_image_le (f : Hom X Y) (U V : X.Sub) :
    subLeak (f.image U) (f.image V) ≤ subLeak U V := by
  rw [leak_image]
  exact subLeak_anti_right U ((image_le_iff f).mp le_rfl)

theorem leak_preimage_le (f : Hom X Y) (U V : Y.Sub) :
    subLeak (f.preimage U) (f.preimage V) ≤ subLeak U V := by
  rw [← leak_image f (f.preimage U) V]
  exact subLeak_mono_left ((image_le_iff f).mpr le_rfl) V

/-- Universal leak bound on `HXSysGlobal.Obj.Sub`. -/
theorem subLeak_le {U V : X.Sub} {P Q : Y.Sub} (R : Z.Sub)
    (f : Hom Z X) (g : Hom Z Y)
    (cover : U ≤ f.image R) (maps : g.image R ≤ P)
    (wins : ∀ x : Z.El ⊤, R.contains x → Q.contains (g x) → V.contains (f x)) :
    subLeak U V ≤ subLeak P Q := by
  refine (subLeak_mono_left cover V).trans (le_trans ?_ (subLeak_mono_left maps Q))
  rw [leak_image, leak_image]
  unfold subLeak
  have hinc : R ⊓ g.preimage Q ≤ R ⊓ f.preimage V := by
    apply sub_le_iff_top.mpr
    intro x hx
    rw [Sub.mem_inf, Hom.mem_preimage] at hx ⊢
    exact ⟨hx.1, wins x hx.1 hx.2⟩
  exact sub_le_sub le_rfl (sub_dim_mono hinc)

end HomOps

/-! ## 5. Hyperproduct morphisms, `Zone.dim_pi`, `Sub.pi`, `Sub.join`, and `Sub.meet` -/

namespace PiOps
open SubOps HomOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ}

private theorem truth_germ {j : Stage} {P : Sample → Prop} :
    Truth (germ j P) ↔ ∀ᶠ s in base j, P s := by
  have h1 : Truth (germ j P) ↔ germ j P = germ j (fun _ => True) := by
    unfold Truth
    rw [germ_const j True]
    exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
      fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
  rw [h1, germ_eq]
  exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩

private theorem truth_lt_nat (a b : Hy ℕ) :
    Truth (hyMap₂ (fun x y : ℕ => x < y) a b) ↔ a < b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· < ·)).symm

/-- Bijective reindexing of `hsum`. -/
theorem hsum_reindex {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J)
    (e : Arr I J) (hbij : Function.Bijective (ieval e))
    {f : J → G.R} {u : Arr J (fixed ℝ)} (hu : Approx f u) :
    hsum (I := I) (fun i => f (ieval e i)) = hsum (I := J) f :=
  (Conjectures.Bsd.S1P751XtrLiveScores_aux.hsum_reindex smI smJ e hbij ⟨u, hu⟩ (fun _ => rfl)).symm

private theorem prefix_bijective {I : Obj.{0}} (hfin : IsHFinite I)
    {e : Arr I (HFin (hcard I))} (hinj : Function.Injective (ieval e)) :
    Function.Bijective (ieval e) := by
  refine ⟨hinj, ?_⟩
  obtain ⟨j, A, hI⟩ := obj_single_tok I
  have hn_eq : hcard I = germ j (fun k => Nat.card (A k)) := cardAt hI
  obtain ⟨r, es, he⟩ := exists_pay ((tok_payload e).trans (arrTok hI (fin_token hn_eq)))
  have hI' := atStage hI r
  have hn' := reindexNat hn_eq r
  have hinj_at := injective_at hI' (fin_token hn') he.symm hinj
  have hbij_at : ∀ᶠ k in base r.stage, Function.Bijective (es k) := by
    filter_upwards [(finiteAt hI').mp hfin, hinj_at] with k hf hi
    let _ := hf
    let _ := Fintype.ofFinite (A (r k))
    have hc : Fintype.card (A (r k)) = Fintype.card (Fin (Nat.card (A (r k)))) := by
      simp [Nat.card_eq_fintype_card]
    exact (Fintype.bijective_iff_injective_and_card (es k)).mpr ⟨hi, hc⟩
  intro y
  obtain ⟨q, ys, hy⟩ := exists_pay ((tok_payload y).trans (fin_token hn'))
  have hbij_q : ∀ᶠ k in base q.stage, Function.Bijective (es (q k)) := by
    change ∀ᶠ w in full, Function.Bijective (es (q (trim q.stage w)))
    filter_upwards [hbij_at, q.eqv] with w hw heq
    change q (trim q.stage w) = trim r.stage w at heq
    rw [heq]; exact hw
  obtain ⟨s, _, hs⟩ := reindex_of_eventually hbij_q
  let xs : ∀ k, A (r (q (s k))) := fun k => (Equiv.ofBijective _ (hs k)).symm (ys (s k))
  let x := pack (atStage (atStage hI' q) s) xs
  have hx_pay : payload x = pay s.stage xs := payPack _ _
  refine ⟨x, payload_inj ?_⟩
  have hev := evalPay (atStage (atStage (fin_token hn') q) s) (payAt (payAt he.symm q) s) hx_pay
  refine hev.trans ((pay_eq.mpr (Eventually.of_forall fun k => ?_)).trans (payAt hy.symm s).symm)
  exact (Equiv.ofBijective _ (hs k)).apply_symm_apply (ys (s k))

/-- Exact dimension of `C.piZone sm U` via `prefix_embedding` and `hsum_hFin_step`! -/
theorem zone_length_pi [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I)
    {W : I → κ.Wire} (hW : LegalFam W) {U : ∀ i, C.Zone (W i)} (hU : LegalFam U) :
    C.length (C.piZone sm U) = hsum (I := I) (fun i => C.length (U i)) := by
  let _ : HFinite I := ⟨sm.1⟩
  let _ : Testable I := small_testable sm
  let _ : κ.toKnobs.Ar I := κ.arity sm
  let n := hcard I
  have hn : G.Mod (hnatToReal n) := sm.2
  have smN : G.Small (HFin n) :=
    ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact hn⟩
  obtain ⟨e, hinj, _⟩ := prefix_embedding I (le_refl n)
  have hbij : Function.Bijective (ieval e) := prefix_bijective sm.1 hinj
  let inv : HFin n → I := (Equiv.ofBijective (ieval e) hbij).symm
  have hinv_e (i : I) : inv (ieval e i) = i := (Equiv.ofBijective (ieval e) hbij).symm_apply_apply i
  have he_inv (j : HFin n) : ieval e (inv j) = j := (Equiv.ofBijective (ieval e) hbij).apply_symm_apply j
  let P (k : Hy ℕ) : C.Zone (Knobs.pi W) :=
    C.piZone sm (fun i => if hval (ieval e i) < k then U i else C.botZone (W i))
  have hP_legal (k : Hy ℕ) : LegalFam (fun i => if hval (ieval e i) < k then U i else C.botZone (W i)) := by
    intro Q r
    have hu := hU Q r
    have hb := C.legal_botZone (fun q => W (ieval r q)) (hW Q r)
    have hval_int : IsInternal (A := Q.obj) (B := fixed ℕ) (fun q => hval (ieval e (ieval r q))) :=
      internalComp (hval_internal n) (internalComp ⟨e, rfl⟩ ⟨r, rfl⟩)
    obtain ⟨p, hp⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x < y) hval_int
      (internalConst Q.obj (B := fixed ℕ) k)
    refine C.zoneSpace.patch p hu hb ?_ ?_
    · intro q hq
      have hlt : hval (ieval e (ieval r q)) < k := by
        rw [← congrFun hp q] at hq
        exact (truth_lt_nat _ _).mp hq
      simp only [ite_eq_left hlt]
    · intro q hq
      have hnlt : ¬ hval (ieval e (ieval r q)) < k := by
        rw [← congrFun hp q] at hq
        exact mt (truth_lt_nat _ _).mpr hq
      simp only [ite_eq_right hnlt]
  have hstep (j : HFin n) :
      C.length (P (hval j + 1)) - C.length (P (hval j)) = C.length (U (inv j)) := by
    let i0 := inv j
    have he0 : ieval e i0 = j := he_inv j
    have hker : C.cutZone (P (hval j + 1)) (Knobs.eval W i0) = P (hval j) := by
      apply C.ext; ext x
      rw [C.repr_cut, C.repr_pi (s := ⊤) sm sm hW (hP_legal (hval j + 1)),
        C.repr_pi (s := ⊤) sm sm hW (hP_legal (hval j))]
      constructor
      · rintro ⟨hx, h0⟩ i
        by_cases hi : i = i0
        · subst hi
          rw [he0, ite_eq_right (lt_irrefl _), C.repr_bot, AddSubgroup.mem_bot]
          exact h0
        · have hne : hval (ieval e i) ≠ hval j := fun heq =>
            hi (hinj (by rw [he0]; exact hFin_val_inj heq))
          have hlt : hval (ieval e i) < hval j + 1 ↔ hval (ieval e i) < hval j :=
            ⟨fun h => lt_of_le_of_ne (nat_le_of_lt_succ h) hne,
              fun h => lt_trans h (nat_lt_succ (hval j))⟩
          simpa only [hlt] using hx i
      · intro hx
        have h0 : C.act (Knobs.eval W i0) x = 0 := by
          have hi0 := hx i0
          rw [he0, ite_eq_right (lt_irrefl _), C.repr_bot, AddSubgroup.mem_bot] at hi0
          exact hi0
        refine ⟨fun i => ?_, h0⟩
        by_cases hi : i = i0
        · subst hi
          rw [he0, ite_eq_left (nat_lt_succ (hval j)), h0]
          exact (C.repr ⊤ (U i0)).zero_mem
        · by_cases hlt : hval (ieval e i) < hval j
          · rw [ite_eq_left (lt_trans hlt (nat_lt_succ (hval j)))]
            simpa only [ite_eq_left hlt] using hx i
          · have hne : hval (ieval e i) ≠ hval j := fun heq =>
              hi (hinj (by rw [he0]; exact hFin_val_inj heq))
            have hnlt1 : ¬ hval (ieval e i) < hval j + 1 := fun h1 =>
              hlt (lt_of_le_of_ne (nat_le_of_lt_succ h1) hne)
            rw [ite_eq_right hnlt1]
            simpa only [ite_eq_right hlt] using hx i
    have hsp := zone_length_split C (P (hval j + 1)) (U i0) (Knobs.eval W i0) (Knobs.single W i0)
      (by
        intro s y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        have htop : C.repr ⊤ (C.imageZone (P (hval j + 1)) (Knobs.eval W i0)) ≤ C.repr ⊤ (U i0) := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := (C.repr_image _ _ z).mp hz
          have hwi := ((C.repr_pi (s := ⊤) sm sm hW (hP_legal (hval j + 1)) w).mp hw) i0
          rwa [he0, ite_eq_left (nat_lt_succ (hval j))] at hwi
        exact subzone_top htop s ((C.repr_image _ _ _).mpr ⟨x, hx, rfl⟩))
      (by
        intro y hy
        refine ⟨(C.repr_pi (s := ⊤) sm sm hW (hP_legal (hval j + 1)) _).mpr fun i => ?_, ?_⟩
        · by_cases hi : i = i0
          · subst hi
            rw [he0, ite_eq_left (nat_lt_succ (hval j)), ← C.act_comp,
              κ.coherent.eval_single_self hW, C.act_id]
            exact hy
          · rw [← C.act_comp, κ.coherent.eval_single_of_ne hi hW, C.act_zero_map]
            exact (C.repr ⊤ _).zero_mem
        · rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id])
    rw [hker] at hsp
    linarith
  have smN1 : G.Small (HFin (n + 1)) := ⟨(finite_fin (n + 1)).out, by
    change G.Mod (hnatToReal (hcard _))
    rw [card_fin, real_add_nat, real_one_nat]; exact mod_add hn (mod_one G)⟩
  let Q0 : Probe := ⟨HFin (n + 1), small_testable smN1⟩
  have hplotP : C.zoneSpace.plot (I := Q0) (fun q => Law.code (P (hval q))) := by
    apply C.legal_piZone (indexPlot_const_rc Q0 I) (fun _ => sm)
    · exact row_of_legalFam hW
    · intro R r k hk
      by_cases hne : Nonempty R
      · obtain ⟨r0⟩ := hne
        obtain ⟨a, ha⟩ := hk.2 r0 (fun _ => rfl)
        have hka : ∀ q : R, k q = ieval a q := fun q => payload_inj (ha q)
        have hu := hU R a
        have hb := C.legal_botZone (fun q => W (ieval a q)) (hW R a)
        have h1_int : IsInternal (A := R.obj) (B := fixed ℕ) (fun q => hval (ieval e (ieval a q))) :=
          internalComp (hval_internal n) (internalComp ⟨e, rfl⟩ ⟨a, rfl⟩)
        have h2_int : IsInternal (A := R.obj) (B := fixed ℕ) (fun q => hval (ieval r q)) :=
          internalComp (hval_internal (n + 1)) ⟨r, rfl⟩
        obtain ⟨p, hp⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x < y) h1_int h2_int
        refine C.zoneSpace.patch p hu hb ?_ ?_
        · intro q hq
          have hlt : hval (ieval e (ieval a q)) < hval (ieval r q) := by
            rw [← congrFun hp q] at hq; exact (truth_lt_nat _ _).mp hq
          dsimp only; rw [hka q, ite_eq_left hlt]
        · intro q hq
          have hnlt : ¬ hval (ieval e (ieval a q)) < hval (ieval r q) := by
            rw [← congrFun hp q] at hq; exact mt (truth_lt_nat _ _).mpr hq
          rw [hka q, ite_eq_right hnlt]
      · exact C.zoneSpace.empty hne _
  have hglob := C.legal_length (fun _ : Q0 => Knobs.pi W) (fun q : Q0 => P (hval q))
    (κ.allWire.legal_all (Knobs.pi W) Q0) hplotP
  obtain ⟨u0, hu0⟩ := hglob
  obtain ⟨j1, ns, hn1⟩ := hy_single_germ n
  have hn1s : n + 1 = germ j1 (fun s => ns s + 1) := by
    rw [← hn1, show (1 : Hy ℕ) = germ j1 (fun _ => 1) from (germ_const _ _).symm]
    exact hyMap₂_germ (· + ·) _ _ _
  obtain ⟨r1, us, hus⟩ := exists_pay ((tok_payload u0).trans (arrTok (fin_token hn1s) (fixedTok ℝ j1)))
  have hn1s' := reindexNat hn1s r1
  have hn1' := reindexNat hn1.symm r1
  let us' : ∀ s, ℕ → ℝ := fun s m => if hm : m < ns (r1 s) + 1 then us s ⟨m, hm⟩ else 0
  let u : Arr (fixed ℕ) (fixed ℝ) := pack (arrTok (fixedTok ℕ r1.stage) (fixedTok ℝ r1.stage)) us'
  have hu_pay : payload u = pay r1.stage us' := payPack _ _
  have hu : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (C.length (P k)).val := by
    intro k hk
    obtain ⟨q, ks, hks⟩ := exists_pay ((tok_payload (I := fixed ℕ) k).trans (fixedTok ℕ r1.stage))
    have hk_eq := fixedPay (x := (show fixed ℕ from k)) hks.symm
    rw [hk_eq, reindexNat hn1' q] at hk
    have hlt_ev : ∀ᶠ s in base q.stage, ks s < ns (r1 (q s)) + 1 :=
      ((hyPred₂_iff (· ≤ ·)).mp hk).mono fun _ h => Nat.lt_succ_of_le h
    obtain ⟨s0, _, hs0⟩ := reindex_of_eventually hlt_ev
    let q0 : HFin (n + 1) := pack (atStage (atStage (fin_token hn1s') q) s0) fun s => ⟨ks (s0 s), hs0 s⟩
    have hq0_pay : payload q0 = pay s0.stage (fun s => (⟨ks (s0 s), hs0 s⟩ : Fin (ns (r1 (q (s0 s))) + 1))) :=
      payPack _ _
    have hvq0 : hval q0 = k := by
      rw [valPay (reindexNat (reindexNat hn1s' q) s0) hq0_pay, hk_eq]
      exact (reindexNat rfl s0).symm
    have heval : (ieval u k : Hy ℝ) = ieval u0 q0 := by
      have h1 := fixedPay (evalPay (fixedTok ℝ s0.stage) (payAt (payAt hu_pay q) s0) (payAt hks.symm s0))
      have h2 := fixedPay (evalPay (fixedTok ℝ s0.stage) (payAt (payAt hus.symm q) s0) hq0_pay)
      rw [h1, h2]
      apply germ_eq.mpr
      exact Eventually.of_forall fun s => by dsimp only [us']; exact dite_eq_left (hs0 s)
    rw [heval, ← hvq0]
    exact hu0 q0
  have htel := hsum_hFin_step hn hu
  have hP0 : P 0 = C.botZone (Knobs.pi W) := by
    apply C.ext; ext x
    rw [C.repr_pi (s := ⊤) sm sm hW (hP_legal 0), C.repr_bot, AddSubgroup.mem_bot]
    constructor
    · intro hx
      apply C.tuple_ext (s := ⊤) sm hW
      intro i
      have h0 := hx i
      rw [ite_eq_right (not_lt.mpr (nat_zero_le _)), C.repr_bot, AddSubgroup.mem_bot] at h0
      rw [h0, C.act_zero]
    · intro hx i
      rw [hx, C.act_zero]
      exact (C.repr ⊤ _).zero_mem
  have hPn : P n = C.piZone sm U := by
    apply C.ext; ext x
    rw [C.repr_pi (s := ⊤) sm sm hW (hP_legal n), C.repr_pi (s := ⊤) sm sm hW hU]
    refine forall_congr' fun i => ?_
    rw [ite_eq_left (hFin_val_lt (ieval e i))]
  rw [hPn, hP0, zone_length_bot, sub_zero] at htel
  rw [← htel]
  have hcongr : (fun j : HFin n => C.length (P (hval j + 1)) - C.length (P (hval j))) =
      fun j : HFin n => C.length (U (inv j)) := funext hstep
  rw [hcongr]
  have hW_plot : κ.wireSpace.plot (I := ⟨I, small_testable sm⟩) (fun i => Law.code (W i)) := by
    convert hW ⟨I, small_testable sm⟩ (iid I) using 1; funext i; rw [idEval]
  have hU_plot : C.zoneSpace.plot (I := ⟨I, small_testable sm⟩) (fun i => Law.code (U i)) := by
    convert hU ⟨I, small_testable sm⟩ (iid I) using 1; funext i; rw [idEval]
  obtain ⟨v, hv⟩ := C.legal_length (P := ⟨I, small_testable sm⟩) W U hW_plot hU_plot
  have hinv_approx : ∃ w : Arr (HFin n) (fixed ℝ), Approx (fun j => C.length (U (inv j))) w := by
    obtain ⟨j0, A0, hI0⟩ := obj_single_tok I
    have hn0 : n = germ j0 (fun k => Nat.card (A0 k)) := cardAt hI0
    obtain ⟨r0, es0, he0⟩ := exists_pay ((tok_payload e).trans (arrTok hI0 (fin_token hn0)))
    have hI0' := atStage hI0 r0
    have hn0' := reindexNat hn0 r0
    obtain ⟨r2, vs0, hvs0⟩ := exists_pay ((tok_payload v).trans (arrTok hI0' (fixedTok ℝ r0.stage)))
    have hI2 := atStage hI0' r2
    have hn2 := reindexNat hn0' r2
    have he2 := payAt he0.symm r2
    have hinj2 := injective_at hI2 (fin_token hn2) he2 hinj
    have hbij2 : ∀ᶠ k in base r2.stage, Function.Bijective (es0 (r2 k)) := by
      filter_upwards [(finiteAt hI2).mp sm.1, hinj2] with k hfin hi
      let _ := hfin; let _ := Fintype.ofFinite (A0 (r0 (r2 k)))
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, by simp [Nat.card_eq_fintype_card]⟩
    obtain ⟨s0, _, hs0⟩ := reindex_of_eventually hbij2
    let ws : ∀ k, Fin (Nat.card (A0 (r0 (r2 (s0 k))))) → ℝ :=
      fun k y => vs0 (s0 k) ((Equiv.ofBijective _ (hs0 k)).symm y)
    let w := pack (arrTok (atStage (fin_token hn2) s0) (fixedTok ℝ s0.stage)) ws
    have hw_pay : payload w = pay s0.stage ws := payPack _ _
    refine ⟨w, fun y => ?_⟩
    have hx := hv (inv y)
    have hye : ieval e (inv y) = y := he_inv y
    obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload (inv y)).trans (atStage hI2 s0))
    have hev_e := evalPay (atStage (atStage (fin_token hn2) s0) q) (payAt (payAt he2 s0) q) hxs.symm
    have hpy : payload y = pay q.stage (fun k => es0 (r2 (s0 (q k))) (xs k)) :=
      (congrArg payload hye).symm.trans hev_e
    have hw_ev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) hpy)
    have hv_ev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hvs0.symm s0) q) hxs.symm)
    have heqw : (ieval w y : Hy ℝ) = ieval v (inv y) := by
      rw [hw_ev, hv_ev]
      apply germ_eq.mpr
      exact Eventually.of_forall fun k => by
        dsimp only [ws]
        congr 1
        exact (Equiv.ofBijective _ (hs0 (q k))).symm_apply_apply (xs k)
    rw [heqw]; exact hx
  obtain ⟨w, hw⟩ := hinv_approx
  have hre := hsum_reindex sm smN e hbij hw
  have hf_eq : (fun i => C.length (U (inv (ieval e i)))) = fun i => C.length (U i) :=
    funext fun i => by rw [hinv_e i]
  rw [hf_eq] at hre
  exact hre.symm

private theorem pi_num_eq {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F) :
    (HXSysGlobal.Obj.pi sm F).num = C.piZone sm (fun i => (F i).num) :=
  HXSysGlobal.Obj.piNum_eq sm F hF

private theorem pi_den_eq {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F) :
    (HXSysGlobal.Obj.pi sm F).den = C.piZone sm (fun i => (F i).den) :=
  HXSysGlobal.Obj.piDen_eq sm F hF

/-- Product subspace `Sub.pi sm U` on `HXSysGlobal.Obj.pi sm F`. -/
def subPi {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F)
    (U : ∀ i, (F i).Sub) (hU : LegalFam (fun i => (U i).zone)) :
    (HXSysGlobal.Obj.pi sm F).Sub where
  zone := C.piZone sm (fun i => (U i).zone)
  lo := by
    rw [pi_den_eq sm hF]
    apply subzone_top
    intro x hx
    have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
    have hD := (HXSysGlobal.legal_obj_iff.mp hF).2.2
    exact (C.repr_pi (s := ⊤) sm sm hW hU x).mpr fun i =>
      (U i).lo ⊤ ((C.repr_pi (s := ⊤) sm sm hW hD x).mp hx i)
  hi := by
    rw [pi_num_eq sm hF]
    apply subzone_top
    intro x hx
    have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
    have hN := (HXSysGlobal.legal_obj_iff.mp hF).2.1
    exact (C.repr_pi (s := ⊤) sm sm hW hN x).mpr fun i =>
      (U i).hi ⊤ ((C.repr_pi (s := ⊤) sm sm hW hU x).mp hx i)

theorem subPi_dim [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F)
    (U : ∀ i, (F i).Sub) (hU : LegalFam (fun i => (U i).zone)) :
    (subPi sm hF U hU).dim = hsum (I := I) (fun i => (U i).dim) := by
  have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
  have hD := (HXSysGlobal.legal_obj_iff.mp hF).2.2
  unfold Sub.dim subPi
  dsimp only [HXSysGlobal.Obj.pi]
  rw [HXSysGlobal.Obj.piDen_eq sm F hF, zone_length_pi sm hW hU, zone_length_pi sm hW hD]
  have hW_p : κ.wireSpace.plot (I := ⟨I, small_testable sm⟩) (fun i => Law.code (F i).wire) := by
    convert hW ⟨I, small_testable sm⟩ (iid I) using 1; funext i; rw [idEval]
  have hU_p : C.zoneSpace.plot (I := ⟨I, small_testable sm⟩) (fun i => Law.code (U i).zone) := by
    convert hU ⟨I, small_testable sm⟩ (iid I) using 1; funext i; rw [idEval]
  have hD_p : C.zoneSpace.plot (I := ⟨I, small_testable sm⟩) (fun i => Law.code (F i).den) := by
    convert hD ⟨I, small_testable sm⟩ (iid I) using 1; funext i; rw [idEval]
  have hu : ∃ u, Approx (fun i => C.length (U i).zone) u :=
    C.legal_length (P := ⟨I, small_testable sm⟩) (fun i => (F i).wire) (fun i => (U i).zone) hW_p hU_p
  have hd : ∃ u, Approx (fun i => C.length (F i).den) u :=
    C.legal_length (P := ⟨I, small_testable sm⟩) (fun i => (F i).wire) (fun i => (F i).den) hW_p hD_p
  exact (hsum_sub sm hu hd).symm

/-- Constant-index power object `HXSysGlobal.Obj.pi sm (fun _ => X)`. -/
abbrev objPow {I : Obj.{0}} (sm : G.Small I) (X : C.Obj) : C.Obj :=
  HXSysGlobal.Obj.pi sm (fun _ : I => X)

/-- Evaluation morphism `evalHom : HXSysGlobal.Obj.pi sm F → F i`. -/
def evalHom {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F) (i : I) :
    Hom (HXSysGlobal.Obj.pi sm F) (F i) :=
  Hom.descend (HXSysGlobal.Obj.pi sm F) (F i) (Knobs.eval (fun j => (F j).wire) i)
    (fun {s p} hp => by
      have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
      have hN := (HXSysGlobal.legal_obj_iff.mp hF).2.1
      have htop : C.imageZone (HXSysGlobal.Obj.pi sm F).num (Knobs.eval (fun j => (F j).wire) i) ≤ (F i).num := by
        apply subzone_top
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        rw [pi_num_eq sm hF] at hx
        exact ((C.repr_pi (s := ⊤) sm sm hW hN x).mp hx) i
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))
    (fun {s p} hp => by
      have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
      have hD := (HXSysGlobal.legal_obj_iff.mp hF).2.2
      have htop : C.imageZone (HXSysGlobal.Obj.pi sm F).den (Knobs.eval (fun j => (F j).wire) i) ≤ (F i).den := by
        apply subzone_top
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        rw [pi_den_eq sm hF] at hx
        exact ((C.repr_pi (s := ⊤) sm sm hW hD x).mp hx) i
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))

/-- Single-coordinate inclusion morphism `singleHom : F i → HXSysGlobal.Obj.pi sm F`. -/
def singleHom {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F) (i : I) :
    Hom (F i) (HXSysGlobal.Obj.pi sm F) :=
  let _ : κ.toKnobs.Ar I := κ.arity sm
  Hom.descend (F i) (HXSysGlobal.Obj.pi sm F) (Knobs.single (fun j => (F j).wire) i)
    (fun {s p} hp => by
      have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
      have hN := (HXSysGlobal.legal_obj_iff.mp hF).2.1
      have htop : C.imageZone (F i).num (Knobs.single (fun j => (F j).wire) i) ≤ (HXSysGlobal.Obj.pi sm F).num := by
        apply subzone_top
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        rw [pi_num_eq sm hF, C.repr_pi (s := ⊤) sm sm hW hN]
        intro j
        by_cases hj : j = i
        · subst hj; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]; exact hx
        · rw [← C.act_comp, κ.coherent.eval_single_of_ne hj hW, C.act_zero_map]
          exact (C.repr ⊤ _).zero_mem
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))
    (fun {s p} hp => by
      have hW := (HXSysGlobal.legal_obj_iff.mp hF).1
      have hD := (HXSysGlobal.legal_obj_iff.mp hF).2.2
      have htop : C.imageZone (F i).den (Knobs.single (fun j => (F j).wire) i) ≤ (HXSysGlobal.Obj.pi sm F).den := by
        apply subzone_top
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        rw [pi_den_eq sm hF, C.repr_pi (s := ⊤) sm sm hW hD]
        intro j
        by_cases hj : j = i
        · subst hj; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]; exact hx
        · rw [← C.act_comp, κ.coherent.eval_single_of_ne hj hW, C.act_zero_map]
          exact (C.repr ⊤ _).zero_mem
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))

/-- Extensionality for internal arrows `Arr I J`. -/
theorem arr_ext {I J : Obj.{0}} {f g : Arr I J} (h : ∀ i : I, ieval f i = ieval g i) : f = g := by
  obtain ⟨j, A, B, hI, hJ⟩ := obj_pair_tok I J
  obtain ⟨r1, fs, hfs⟩ := exists_pay ((tok_payload f).trans (arrTok hI hJ))
  obtain ⟨r2, gs, hgs⟩ := exists_pay ((tok_payload g).trans (arrTok (atStage hI r1) (atStage hJ r1)))
  have hI' := atStage (atStage hI r1) r2
  have hJ' := atStage (atStage hJ r1) r2
  have hf' := payAt hfs.symm r2
  have hg' := hgs.symm
  have heq : ∀ᶠ k in base r2.stage, (fun a => fs (r2 k) a) = gs k := by
    have h1 : (∀ᶠ k in base r2.stage, (fun a => fs (r2 k) a) = gs k) ∨
        (∀ᶠ k in base r2.stage, (fun a => fs (r2 k) a) ≠ gs k) :=
      (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
        (Eventually.of_forall fun _ => Classical.em _)
    refine h1.resolve_right fun hne => ?_
    obtain ⟨q, _, hq⟩ := reindex_of_eventually (hne.mono fun _ hn => Function.ne_iff.mp hn)
    choose xs hxs using hq
    let x : I := pack (atStage hI' q) xs
    have hx_pay : payload x = pay q.stage xs := payPack _ _
    have e1 := evalPay (atStage hJ' q) (payAt hf' q) hx_pay
    have e2 := evalPay (atStage hJ' q) (payAt hg' q) hx_pay
    have hsame := pay_eq.mp (e1.symm.trans ((congrArg payload (h x)).trans e2))
    obtain ⟨k, hk⟩ := hsame.exists
    exact hxs k hk
  apply payload_inj
  exact hf'.trans ((pay_eq.mpr heq).trans hg'.symm)

theorem hyProp_eq_of_truth_iff {a b : Hy Prop} (h : Truth a ↔ Truth b) : a = b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [truth_germ, truth_germ] at h
  apply germ_eq.mpr
  have ha : (∀ᶠ k in base j, fa k) ∨ (∀ᶠ k in base j, ¬ fa k) :=
    (Ultrafilter.eventually_or (f := uf.map (trim j))).mp (Eventually.of_forall fun _ => Classical.em _)
  rcases ha with ha | ha
  · have hb := h.mp ha
    filter_upwards [ha, hb] with k h1 h2
    exact propext ⟨fun _ => h2, fun _ => h1⟩
  · have hnb : ∀ᶠ k in base j, ¬ fb k := by
      have hb : (∀ᶠ k in base j, fb k) ∨ (∀ᶠ k in base j, ¬ fb k) :=
        (Ultrafilter.eventually_or (f := uf.map (trim j))).mp (Eventually.of_forall fun _ => Classical.em _)
      refine hb.resolve_left fun hbt => ?_
      have hat := h.mpr hbt
      obtain ⟨k, h1, h2⟩ := (ha.and hat).exists
      exact h1 h2
    filter_upwards [ha, hnb] with k h1 h2
    exact propext ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

theorem ipred_ext {I : Obj.{0}} {p q : IPred I}
    (h : ∀ i : I, Truth (ieval p i) ↔ Truth (ieval q i)) : p = q :=
  arr_ext fun i => hyProp_eq_of_truth_iff (h i)

theorem truth_emptyIPred {I : Obj.{0}} (i : I) : ¬ Truth (ieval (Knobs.emptyIPred I) i) := by
  let s := obj_single_tok I
  have hI : I.token = g s.choose s.choose_spec.choose := s.choose_spec.choose_spec
  have hp : payload (Knobs.emptyIPred I) =
      pay s.choose (fun k (_ : s.choose_spec.choose k) => False) := by
    unfold Knobs.emptyIPred
    exact payFrom _ _
  obtain ⟨r, x, hx⟩ := exists_pay ((tok_payload i).trans hI)
  have hev := evalPay (fixedTok Prop r.stage) (payAt hp r) hx.symm
  have hfg : (ieval (Knobs.emptyIPred I) i : Hy Prop) = germ r.stage (fun _ => False) := fixedPay hev
  rw [hfg, truth_germ]
  intro ht
  obtain ⟨w, hw⟩ := ht.exists
  exact hw

theorem truth_fullIPred {I : Obj.{0}} (i : I) : Truth (ieval (Knobs.fullIPred I) i) := by
  let s := obj_single_tok I
  have hI : I.token = g s.choose s.choose_spec.choose := s.choose_spec.choose_spec
  have hp : payload (Knobs.fullIPred I) =
      pay s.choose (fun k (_ : s.choose_spec.choose k) => True) := by
    unfold Knobs.fullIPred
    exact payFrom _ _
  obtain ⟨r, x, hx⟩ := exists_pay ((tok_payload i).trans hI)
  have hev := evalPay (fixedTok Prop r.stage) (payAt hp r) hx.symm
  have hfg : (ieval (Knobs.fullIPred I) i : Hy Prop) = germ r.stage (fun _ => True) := fixedPay hev
  rw [hfg, truth_germ]
  exact Eventually.of_forall fun _ => trivial

theorem truth_plusIPred {I : Obj.{0}} (x : I) (p : IPred I) (i : I) :
    Truth (ieval (Knobs.plusIPred x p) i) ↔ i = x ∨ Truth (ieval p i) := by
  let s := obj_single_tok I
  let j := s.choose
  let α := s.choose_spec.choose
  have hI : I.token = g j α := s.choose_spec.choose_spec
  have hP : (IPred I).token = g j (fun k => α k → Prop) := by
    change (Arr I (fixed Prop)).token = _; exact arrTok hI (fixedTok Prop j)
  let px := exists_pay ((tok_payload x).trans hI)
  let rx := px.choose
  let xv := px.choose_spec.choose
  let pp := exists_pay ((tok_payload p).trans (atStage hP rx))
  let rp := pp.choose
  let pv := pp.choose_spec.choose
  have hplus : payload (Knobs.plusIPred x p) = pay rp.stage (fun k a => a = xv (rp k) ∨ pv k a) := by
    unfold Knobs.plusIPred
    exact payFrom _ _
  have hI' := atStage (atStage hI rx) rp
  obtain ⟨q, iv, hi⟩ := exists_pay ((tok_payload i).trans hI')
  have hev1 := evalPay (fixedTok Prop q.stage) (payAt hplus q) hi.symm
  have hev2 := evalPay (fixedTok Prop q.stage) (payAt pp.choose_spec.choose_spec.symm q) hi.symm
  have h1 : (ieval (Knobs.plusIPred x p) i : Hy Prop) =
      germ q.stage (fun k => iv k = xv (rp (q k)) ∨ pv (q k) (iv k)) := fixedPay hev1
  have h2 : (ieval p i : Hy Prop) = germ q.stage (fun k => pv (q k) (iv k)) := fixedPay hev2
  rw [h1, h2, truth_germ, truth_germ]
  have heq_iff : i = x ↔ ∀ᶠ k in base q.stage, iv k = xv (rp (q k)) := by
    constructor
    · intro h
      have hp1 := hi.trans ((congrArg payload h).trans (payAt (payAt px.choose_spec.choose_spec.symm rp) q))
      exact pay_eq.mp hp1
    · intro h
      apply payload_inj
      exact hi.symm.trans ((pay_eq.mpr h).trans (payAt (payAt px.choose_spec.choose_spec.symm rp) q).symm)
  rw [heq_iff]
  exact Ultrafilter.eventually_or (f := uf.map (trim q.stage))

private theorem hFin_antitone_of_step {G : Scale} {n : Hy ℕ} (hn : G.Mod (hnatToReal n))
    {f : Hy ℕ → G.R} {u0 : Arr (HFin (n + 1)) (fixed ℝ)}
    (hu0 : ∀ q : HFin (n + 1), G.EqMod (ieval u0 q) (f (hval q)).val)
    (hstep : ∀ j : HFin n, f (hval j + 1) ≤ f (hval j)) :
    f n ≤ f 0 := by
  have smN : G.Small (HFin n) :=
    ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact hn⟩
  obtain ⟨j1, ns, hn1⟩ := hy_single_germ n
  have hn1s : n + 1 = germ j1 (fun s => ns s + 1) := by
    rw [← hn1, show (1 : Hy ℕ) = germ j1 (fun _ => 1) from (germ_const _ _).symm]
    exact hyMap₂_germ (· + ·) _ _ _
  obtain ⟨r1, us, hus⟩ := exists_pay ((tok_payload u0).trans (arrTok (fin_token hn1s) (fixedTok ℝ j1)))
  have hn1s' := reindexNat hn1s r1
  have hn1' := reindexNat hn1.symm r1
  let us' : ∀ s, ℕ → ℝ := fun s m => if hm : m < ns (r1 s) + 1 then us s ⟨m, hm⟩ else 0
  let u : Arr (fixed ℕ) (fixed ℝ) := pack (arrTok (fixedTok ℕ r1.stage) (fixedTok ℝ r1.stage)) us'
  have hu_pay : payload u = pay r1.stage us' := payPack _ _
  have hu : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (f k).val := by
    intro k hk
    obtain ⟨q, ks, hks⟩ := exists_pay ((tok_payload (I := fixed ℕ) k).trans (fixedTok ℕ r1.stage))
    have hk_eq := fixedPay (x := (show fixed ℕ from k)) hks.symm
    rw [hk_eq, reindexNat hn1' q] at hk
    have hlt_ev : ∀ᶠ s in base q.stage, ks s < ns (r1 (q s)) + 1 :=
      ((hyPred₂_iff (· ≤ ·)).mp hk).mono fun _ h => Nat.lt_succ_of_le h
    obtain ⟨s0, _, hs0⟩ := reindex_of_eventually hlt_ev
    let q0 : HFin (n + 1) := pack (atStage (atStage (fin_token hn1s') q) s0) fun s => ⟨ks (s0 s), hs0 s⟩
    have hq0_pay : payload q0 = pay s0.stage (fun s => (⟨ks (s0 s), hs0 s⟩ : Fin (ns (r1 (q (s0 s))) + 1))) :=
      payPack _ _
    have hvq0 : hval q0 = k := by
      rw [valPay (reindexNat (reindexNat hn1s' q) s0) hq0_pay, hk_eq]
      exact (reindexNat rfl s0).symm
    have heval : (ieval u k : Hy ℝ) = ieval u0 q0 := by
      have h1 := fixedPay (evalPay (fixedTok ℝ s0.stage) (payAt (payAt hu_pay q) s0) (payAt hks.symm s0))
      have h2 := fixedPay (evalPay (fixedTok ℝ s0.stage) (payAt (payAt hus.symm q) s0) hq0_pay)
      rw [h1, h2]
      apply germ_eq.mpr
      exact Eventually.of_forall fun s => by dsimp only [us']; exact dite_eq_left (hs0 s)
    rw [heval, ← hvq0]
    exact hu0 q0
  have htel := hsum_hFin_step hn hu
  let ds : ∀ s, Fin (ns (r1 s)) → ℝ := fun s i => us' s (i.val + 1) - us' s i.val
  let d : Arr (HFin n) (fixed ℝ) := pack (arrTok (fin_token hn1') (fixedTok ℝ r1.stage)) ds
  have hd_pay : payload d = pay r1.stage ds := payPack _ _
  have hd : Approx (I := HFin n) (fun j => f (hval j + 1) - f (hval j)) d := by
    intro j
    obtain ⟨q, js, hj⟩ := exists_pay ((tok_payload j).trans (fin_token hn1'))
    have hv := valPay (reindexNat hn1' q) hj.symm
    have hvs : hval j + 1 = germ q.stage (fun s => (js s).val + 1) := by
      rw [hv, show (1 : Hy ℕ) = germ q.stage (fun _ => 1) from (germ_const _ _).symm]
      exact hyMap₂_germ (· + ·) _ _ _
    have hlt : hval j < n := hFin_val_lt j
    have hles : hval j + 1 ≤ n := nat_succ_le_of_lt hlt
    have ed1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hd_pay q) hj.symm)
    have eu1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu_pay q) (payFixed (hval j + 1) hvs))
    have eu0 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu_pay q) (payFixed (hval j) hv))
    have ed : (ieval d j : Hy ℝ) = ieval u (hval j + 1) - ieval u (hval j) := by
      rw [ed1, eu1, eu0]; exact (hyMap₂_germ (· - ·) _ _ _).symm
    change G.Tiny (ieval d j - ((f (hval j + 1)).val - (f (hval j)).val))
    rw [ed, show (ieval u (hval j + 1) : Hy ℝ) - ieval u (hval j) -
      ((f (hval j + 1)).val - (f (hval j)).val) =
      (ieval u (hval j + 1) - (f (hval j + 1)).val) +
      -(ieval u (hval j) - (f (hval j)).val) by ring]
    exact tiny_add (hu _ hles) (tiny_neg (hu _ hlt.le))
  have h0 := hsum_le smN ⟨d, hd⟩ (approx_const (HFin n) (0 : G.R)) (fun j => sub_nonpos.mpr (hstep j))
  rw [hsum_const smN (0 : G.R), mul_zero, htel] at h0
  exact sub_nonpos.mp h0

private theorem exists_prefix_pred {I : Obj.{0}} (hfin : IsHFinite I) :
    ∃ (e : Arr I (HFin (hcard I))) (predArr : Arr (fixed ℕ) (IPred I)),
      Function.Bijective (ieval e) ∧
      ∀ k i, Truth (ieval (ieval predArr k) i) ↔ hval (ieval e i) < k := by
  let _ : HFinite I := ⟨hfin⟩
  let n := hcard I
  obtain ⟨e, hinj, _⟩ := prefix_embedding I (le_refl n)
  have hbij : Function.Bijective (ieval e) := prefix_bijective hfin hinj
  obtain ⟨j0, B0, hI0⟩ := obj_single_tok I
  have hn0 : n = germ j0 (fun s => Nat.card (B0 s)) := cardAt hI0
  obtain ⟨r0, es0, he0⟩ := exists_pay ((tok_payload e).trans (arrTok hI0 (fin_token hn0)))
  have hI0' := atStage hI0 r0
  have hn0' := reindexNat hn0 r0
  have hP_tok : (IPred I).token = g r0.stage (fun s => B0 (r0 s) → Prop) := by
    change (Arr I (fixed Prop)).token = _; exact arrTok hI0' (fixedTok Prop r0.stage)
  let predArr : Arr (fixed ℕ) (IPred I) :=
    pack (arrTok (fixedTok ℕ r0.stage) hP_tok) (fun s k a => (es0 s a).val < k)
  have hpredArr : payload predArr = pay r0.stage (fun s k a => (es0 s a).val < k) := payPack _ _
  refine ⟨e, predArr, hbij, fun k i => ?_⟩
  obtain ⟨q1, ks, hks⟩ := exists_pay ((tok_payload (I := fixed ℕ) k).trans (fixedTok ℕ r0.stage))
  obtain ⟨q2, xs, hxs⟩ := exists_pay ((tok_payload i).trans (atStage hI0' q1))
  have hpk := evalPay (atStage (atStage hP_tok q1) q2)
    (payAt (payAt hpredArr q1) q2) (payAt hks.symm q2)
  have hev := evalPay (fixedTok Prop q2.stage) hpk hxs.symm
  have hevi := evalPay (atStage (atStage (fin_token hn0') q1) q2)
    (payAt (payAt he0.symm q1) q2) hxs.symm
  have hval_i := valPay (reindexNat (reindexNat hn0' q1) q2) hevi
  have hk_eq := fixedPay (x := (show fixed ℕ from k)) (payAt hks.symm q2)
  have hp_eq : (ieval (ieval predArr k) i : Hy Prop) =
      germ q2.stage (fun s => (es0 (q1 (q2 s)) (xs s)).val < ks (q2 s)) := fixedPay hev
  rw [hp_eq, hval_i, hk_eq, truth_germ]
  exact (hyPred₂_iff (· < ·)).symm

private theorem plot_subtotal_sup [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I)
    {A : κ.Wire} (U : C.Zone A) (P : C.Zone (Knobs.pi (fun _ : I => A)))
    {n : Hy ℕ} (tN1 : Testable (HFin (n + 1))) (predArr : Arr (fixed ℕ) (IPred I)) :
    C.zoneSpace.plot (I := ⟨HFin (n + 1), tN1⟩)
      (fun q => Law.code (C.zoneSup U (C.imageZone P (Knobs.subtotal A (ieval predArr (hval q)))))) := by
  let Q0 : Probe := ⟨HFin (n + 1), tN1⟩
  have hpredQ : IsInternal (A := Q0.obj) (B := IPred I) (fun q : Q0 => ieval predArr (hval q)) :=
    internalComp ⟨predArr, rfl⟩ (hval_internal (n + 1))
  have hsub : κ.arrSpace.plot (I := Q0) (fun q => Law.code (Knobs.subtotal A (ieval predArr (hval q)))) :=
    EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := Q0) (I := fun _ => I)
      (indexPlot_const Q0 I) (fun _ => κ.arity sm) (κ.allWire.legal_all A Q0)
      (boxedU_of_internal hpredQ)
  have hP_plot : C.zoneSpace.plot (I := Q0) (fun _ => Law.code P) :=
    (C.zoneAll _).legal_all P Q0
  have him : C.zoneSpace.plot (I := Q0)
      (fun q => Law.code (C.imageZone P (Knobs.subtotal A (ieval predArr (hval q))))) :=
    C.legal_imageZone (P := Q0) (fun _ : Q0 => Knobs.pi (fun _ : I => A)) (fun _ : Q0 => A)
      (fun _ : Q0 => P) (fun q : Q0 => Knobs.subtotal A (ieval predArr (hval q)))
      (κ.allWire.legal_all _ Q0) (κ.allWire.legal_all _ Q0) hP_plot hsub
  have hprod := C.legal_prodZone (P := Q0) (fun _ : Q0 => A) (fun _ : Q0 => A) (fun _ : Q0 => U)
    (fun q : Q0 => C.imageZone P (Knobs.subtotal A (ieval predArr (hval q))))
    (κ.allWire.legal_all A Q0) (κ.allWire.legal_all A Q0) ((C.zoneAll A).legal_all U Q0) him
  change C.zoneSpace.plot (I := Q0)
    (fun q => Law.code (C.imageZone (C.prodZone U
      (C.imageZone P (Knobs.subtotal A (ieval predArr (hval q))))) (Knobs.add A)))
  exact C.legal_imageZone (P := Q0) (fun _ : Q0 => Knobs.prod A A) (fun _ : Q0 => A) _
    (fun _ : Q0 => Knobs.add A)
    (κ.allWire.legal_all _ Q0) (κ.allWire.legal_all _ Q0) hprod ((κ.allArr _ _).legal_all _ Q0)

/-- Product of copies of a zone folds down into the zone under `Knobs.codiag`. -/
theorem zone_image_codiag_le [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I)
    {A : κ.Wire} (U : C.Zone A) :
    C.imageZone (C.piZone sm (fun _ : I => U)) (Knobs.codiag I A) ≤ U := by
  have _ : HFinite I := ⟨sm.1⟩
  have _ : κ.toKnobs.Ar I := κ.arity sm
  let n := hcard I
  have hn : G.Mod (hnatToReal n) := sm.2
  have smN1 : G.Small (HFin (n + 1)) := ⟨(finite_fin (n + 1)).out, by
    change G.Mod (hnatToReal (hcard _))
    rw [card_fin, real_add_nat, real_one_nat]; exact mod_add hn (mod_one G)⟩
  have tN1 : Testable (HFin (n + 1)) := small_testable smN1
  obtain ⟨e, predArr, hbij, hpred_truth⟩ := exists_prefix_pred sm.1
  have hinj : Function.Injective (ieval e) := hbij.1
  obtain ⟨inv, he_inv⟩ : ∃ inv : HFin n → I, ∀ j, ieval e (inv j) = j :=
    ⟨(Equiv.ofBijective (ieval e) hbij).symm, (Equiv.ofBijective (ieval e) hbij).apply_symm_apply⟩
  let pred (k : Hy ℕ) : IPred I := ieval predArr k
  have hpred0 : pred 0 = Knobs.emptyIPred I := by
    apply ipred_ext; intro i
    rw [hpred_truth]
    exact ⟨fun hlt => (not_lt.mpr (nat_zero_le _) hlt).elim, fun h => (truth_emptyIPred i h).elim⟩
  have hpredn : pred n = Knobs.fullIPred I := by
    apply ipred_ext; intro i
    rw [hpred_truth]
    exact ⟨fun _ => truth_fullIPred i, fun _ => hFin_val_lt (ieval e i)⟩
  have hpred_step (j : HFin n) :
      pred (hval j + 1) = Knobs.plusIPred (inv j) (pred (hval j)) := by
    apply ipred_ext; intro i
    rw [hpred_truth, truth_plusIPred, hpred_truth]
    have heq_iff : i = inv j ↔ hval (ieval e i) = hval j :=
      ⟨fun h => by rw [h, he_inv], fun h => hinj (by rw [he_inv]; exact hFin_val_inj h)⟩
    rw [heq_iff]
    constructor
    · intro h
      rcases (nat_le_of_lt_succ h).eq_or_lt with he | hlt
      · exact Or.inl he
      · exact Or.inr hlt
    · rintro (he | hlt)
      · rw [he]; exact nat_lt_succ (hval j)
      · exact lt_trans hlt (nat_lt_succ (hval j))
  let P := C.piZone sm (fun _ : I => U)
  let Z (k : Hy ℕ) : C.Zone A := C.zoneSup U (C.imageZone P (Knobs.subtotal A (pred k)))
  have hstep (j : HFin n) : Z (hval j + 1) ≤ Z (hval j) := by
    apply C.zoneSup_le (C.le_zoneSup_left _ _)
    apply subzone_top
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
    have hnot : ¬ Truth (ieval (pred (hval j)) (inv j)) := by
      rw [hpred_truth, he_inv]; exact lt_irrefl _
    rw [hpred_step j, κ.coherent.subtotal_plus A hnot, C.act_add_map]
    refine (C.repr_zoneSup _ _ ⊤ _).mpr ⟨C.act (Knobs.eval (fun _ : I => A) (inv j)) x, ?_,
      C.act (Knobs.subtotal A (pred (hval j))) x, (C.repr_image _ _ _).mpr ⟨x, hx, rfl⟩, rfl⟩
    have hW : LegalFam (fun _ : I => A) := fun Q _ => κ.allWire.legal_all A Q
    have hU' : LegalFam (fun _ : I => U) := fun Q _ => (C.zoneAll A).legal_all U Q
    exact (C.repr_pi (s := ⊤) sm sm hW hU' x).mp hx (inv j)
  have hZ0 : Z 0 = U := by
    apply le_antisymm _ (C.le_zoneSup_left _ _)
    apply C.zoneSup_le le_rfl
    apply subzone_top
    intro y hy
    obtain ⟨x, _, rfl⟩ := (C.repr_image _ _ y).mp hy
    rw [hpred0, κ.coherent.subtotal_empty, C.act_zero_map]
    exact (C.repr ⊤ U).zero_mem
  have hplotZ : C.zoneSpace.plot (I := ⟨HFin (n + 1), tN1⟩) (fun q => Law.code (Z (hval q))) :=
    plot_subtotal_sup sm U P tN1 predArr
  obtain ⟨u0, hu0⟩ := C.legal_length (P := ⟨HFin (n + 1), tN1⟩) (fun _ => A) (fun q => Z (hval q))
    (κ.allWire.legal_all A ⟨HFin (n + 1), tN1⟩) hplotZ
  have hle : C.length (Z n) ≤ C.length (Z 0) :=
    hFin_antitone_of_step (f := fun k => C.length (Z k)) hn hu0
      (fun j => C.length_mono _ _ (hstep j ⊤))
  rw [hZ0] at hle
  have hZn : Z n = U := (zone_eq_of_le_of_length_ge C (C.le_zoneSup_left _ _) hle).symm
  have hsub : C.imageZone P (Knobs.codiag I A) ≤ Z n := by
    change C.imageZone P (Knobs.subtotal A (Knobs.fullIPred I)) ≤ _
    rw [← hpredn]
    exact C.le_zoneSup_right _ _
  exact hsub.trans hZn.le

/-- Codiagonal summation morphism `codiagHom : objPow sm X → X`. -/
def codiagHom [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) (X : C.Obj) :
    Hom (objPow sm X) X :=
  let _ : κ.toKnobs.Ar I := κ.arity sm
  Hom.descend (objPow sm X) X (Knobs.codiag I X.wire)
    (fun {s p} hp => by
      have htop : C.imageZone (objPow sm X).num (Knobs.codiag I X.wire) ≤ X.num := by
        rw [pi_num_eq sm (HXSysGlobal.Obj.legal_const X)]
        exact zone_image_codiag_le sm X.num
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))
    (fun {s p} hp => by
      have htop : C.imageZone (objPow sm X).den (Knobs.codiag I X.wire) ≤ X.den := by
        rw [pi_den_eq sm (HXSysGlobal.Obj.legal_const X)]
        exact zone_image_codiag_le sm X.den
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))

/-- Hyperfinite join `subJoin sm U` (`⋁ₕ i, U i`) of a legal family of subspaces of `X`. -/
def subJoin [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    (U : I → X.Sub) (hU : LegalFam (fun i => (U i).zone)) : X.Sub :=
  (codiagHom sm X).image (subPi sm (HXSysGlobal.Obj.legal_const X) U hU)

theorem le_subJoin [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    (U : I → X.Sub) (hU : LegalFam (fun i => (U i).zone)) (i : I) :
    U i ≤ subJoin sm U hU := by
  let _ : κ.toKnobs.Ar I := κ.arity sm
  apply sub_le_iff_top.mpr
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hx
  refine (Hom.mem_image _ _ _).mpr ⟨singleHom sm (HXSysGlobal.Obj.legal_const X) i (X.view p ((U i).hi ⊤ hp)), ?_, ?_⟩
  · change (subPi sm (HXSysGlobal.Obj.legal_const X) U hU).contains
      ((objPow sm X).view (C.act (Knobs.single (fun _ : I => X.wire) i) p) _)
    rw [Sub.view_mem]
    have hW : LegalFam (fun _ : I => X.wire) := fun P _ => κ.allWire.legal_all X.wire P
    exact (C.repr_pi (s := ⊤) sm sm hW hU _).mpr fun j => by
      dsimp only [objPow, HXSysGlobal.Obj.pi]
      rw [← C.act_comp (Knobs.eval (fun _ : I => X.wire) j) (Knobs.single (fun _ : I => X.wire) i) p]
      by_cases hj : j = i
      · subst hj; rw [κ.coherent.eval_single_self hW, C.act_id]; exact hp
      · rw [κ.coherent.eval_single_of_ne hj hW, C.act_zero_map]
        exact (C.repr ⊤ _).zero_mem
  · change X.view (C.act (Knobs.codiag I X.wire) (C.act (Knobs.single (fun _ : I => X.wire) i) p)) _ =
      X.view p ((U i).hi ⊤ hp)
    exact view_eq_iff.mpr (by
      rw [← C.act_comp (Knobs.codiag I X.wire) (Knobs.single (fun _ : I => X.wire) i) p,
        κ.coherent.codiag_single, C.act_id, sub_self]
      exact (C.repr ⊤ X.den).zero_mem)

theorem subJoin_le [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U : I → X.Sub} {hU : LegalFam (fun i => (U i).zone)} {W : X.Sub}
    (h : ∀ i, U i ≤ W) : subJoin sm U hU ≤ W := by
  let _ : κ.toKnobs.Ar I := κ.arity sm
  apply sub_le_iff_top.mpr
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (Hom.mem_image _ _ y).mp hy
  obtain ⟨p, hp, rfl⟩ := view_exists z
  have hmem := (Sub.view_mem (subPi sm (HXSysGlobal.Obj.legal_const X) U hU) hp).mp hz
  have hW : LegalFam (fun _ : I => X.wire) := fun P _ => κ.allWire.legal_all X.wire P
  have hWz : LegalFam (fun _ : I => W.zone) := fun P _ => (C.zoneAll _).legal_all W.zone P
  have hpW : p ∈ C.repr ⊤ (C.piZone sm (fun _ : I => W.zone)) :=
    (C.repr_pi (s := ⊤) sm sm hW hWz p).mpr fun i =>
      (Sub.cut5_zone_le.mpr (h i)) ⊤ (((C.repr_pi (s := ⊤) sm sm hW hU p).mp hmem) i)
  have him : C.act (Knobs.codiag I X.wire) p ∈ C.repr ⊤ W.zone :=
    zone_image_codiag_le sm W.zone ⊤ ((C.repr_image _ _ _).mpr ⟨p, hpW, rfl⟩)
  exact (Sub.view_mem W _).mpr him

theorem subJoin_leak_le [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U V : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) (hV : LegalFam (fun i => (V i).zone)) :
    subLeak (subJoin sm U hU) (subJoin sm V hV) ≤ hsum (I := I) (fun i => subLeak (U i) (V i)) := by
  unfold subJoin
  refine (leak_image_le (codiagHom sm X) _ _).trans (le_of_eq ?_)
  unfold subLeak
  have hW : LegalFam (fun _ : I => X.wire) := fun P _ => κ.allWire.legal_all X.wire P
  have hUV : LegalFam (fun i => (U i ⊓ V i).zone) := by
    intro Q r
    have hu := hU Q r; have hv := hV Q r
    have hp := C.legal_prodZone (fun _ => X.wire) (fun _ => X.wire)
      (fun q => (U (ieval r q)).zone) (fun q => (V (ieval r q)).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hu hv
    have hc := C.legal_cutZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
      (fun _ => Knobs.sub X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
      (fun _ => Knobs.fst X.wire X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  have hinf : subPi sm (HXSysGlobal.Obj.legal_const X) U hU ⊓
      subPi sm (HXSysGlobal.Obj.legal_const X) V hV =
      subPi sm (HXSysGlobal.Obj.legal_const X) (fun i => U i ⊓ V i) hUV := by
    apply le_antisymm
    · apply Sub.cut5_zone_le.mp; apply subzone_top; intro x hx
      change x ∈ C.repr ⊤ (C.zoneInf _ _) at hx
      rw [C.repr_zoneInf] at hx
      dsimp only [subPi, HXSysGlobal.Obj.pi] at x hx ⊢
      exact (C.repr_pi (s := ⊤) sm sm hW hUV x).mpr fun i =>
        (C.repr_zoneInf _ _ ⊤ _).mpr
          ⟨((C.repr_pi (s := ⊤) sm sm hW hU x).mp hx.1) i, ((C.repr_pi (s := ⊤) sm sm hW hV x).mp hx.2) i⟩
    · apply Sub.cut5_zone_le.mp; apply subzone_top; intro x hx
      change x ∈ C.repr ⊤ (C.zoneInf _ _)
      rw [C.repr_zoneInf]
      dsimp only [subPi, HXSysGlobal.Obj.pi] at x hx ⊢
      have hxi := (C.repr_pi (s := ⊤) sm sm hW hUV x).mp hx
      exact ⟨(C.repr_pi (s := ⊤) sm sm hW hU x).mpr fun i => ((C.repr_zoneInf _ _ ⊤ _).mp (hxi i)).1,
        (C.repr_pi (s := ⊤) sm sm hW hV x).mpr fun i => ((C.repr_zoneInf _ _ ⊤ _).mp (hxi i)).2⟩
  rw [hinf, subPi_dim, subPi_dim]
  have happrox_dim (W' : I → X.Sub) (hW' : LegalFam (fun i => (W' i).zone)) :
      ∃ u, Approx (fun i => (W' i).dim) u := by
    let _ : HFinite I := ⟨sm.1⟩
    have hW'_p : C.zoneSpace.plot (I := ⟨I, small_testable sm⟩) (fun i => Law.code (W' i).zone) := by
      convert hW' ⟨I, small_testable sm⟩ (iid I) using 1; funext i; rw [idEval]
    obtain ⟨u, hu⟩ := C.legal_length (P := ⟨I, small_testable sm⟩) (fun _ => X.wire)
      (fun i => (W' i).zone) (κ.allWire.legal_all _ _) hW'_p
    obtain ⟨v, hv⟩ := approx_const I (C.length X.den)
    obtain ⟨w, ew, _⟩ := sumInternal_sub (I := I) u v
    refine ⟨w, fun i => ?_⟩
    change G.Tiny (ieval w i - ((C.length (W' i).zone).val - (C.length X.den).val))
    rw [ew i, show (ieval u i : Hy ℝ) - ieval v i - ((C.length (W' i).zone).val - (C.length X.den).val) =
      (ieval u i - (C.length (W' i).zone).val) + -(ieval v i - (C.length X.den).val) by ring]
    exact tiny_add (hu i) (tiny_neg (hv i))
  exact (hsum_sub sm (happrox_dim U hU) (happrox_dim (fun i => U i ⊓ V i) hUV)).symm

theorem subJoin_leak [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) (W : X.Sub) :
    subLeak (subJoin sm U hU) W ≤ hsum (I := I) (fun i => subLeak (U i) W) := by
  have hW : LegalFam (fun _ : I => W.zone) := fun Q _ => (C.zoneAll _).legal_all W.zone Q
  exact (subLeak_anti_right _ (subJoin_le sm (fun _ => le_rfl))).trans (subJoin_leak_le sm hU hW)

theorem subJoin_leak_const_le [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) (W : X.Sub) :
    subLeak (subJoin sm U hU) W ≤ hsum (I := I) (fun i => subLeak (U i) W) :=
  subJoin_leak sm hU W

theorem subJoin_dim_le [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    (subJoin sm U hU).dim ≤ hsum (I := I) (fun i => (U i).dim) := by
  simpa only [subLeak_bot] using subJoin_leak sm hU ⊥

theorem subJoin_dim_le_hsum [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    (subJoin sm U hU).dim ≤ hsum (I := I) (fun i => (U i).dim) :=
  subJoin_dim_le sm hU

/-- Diagonal morphism `diagHom : X → objPow sm X`. -/
def diagHom {I : Obj.{0}} (sm : G.Small I) (X : C.Obj) : Hom X (objPow sm X) :=
  let _ : κ.toKnobs.Ar I := κ.arity sm
  Hom.descend X (objPow sm X) (Knobs.diag I X.wire)
    (fun {s p} hp => by
      have htop : C.imageZone X.num (Knobs.diag I X.wire) ≤ (objPow sm X).num := by
        apply subzone_top
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        have hW : LegalFam (fun _ : I => X.wire) := fun Q _ => κ.allWire.legal_all X.wire Q
        have hN : LegalFam (fun _ : I => X.num) := fun Q _ => (C.zoneAll _).legal_all X.num Q
        rw [pi_num_eq sm (HXSysGlobal.Obj.legal_const X), C.repr_pi (s := ⊤) sm sm hW hN]
        intro i; rw [← C.act_comp, κ.coherent.eval_diag, C.act_id]; exact hx
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))
    (fun {s p} hp => by
      have htop : C.imageZone X.den (Knobs.diag I X.wire) ≤ (objPow sm X).den := by
        apply subzone_top
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ y).mp hy
        have hW : LegalFam (fun _ : I => X.wire) := fun Q _ => κ.allWire.legal_all X.wire Q
        have hD : LegalFam (fun _ : I => X.den) := fun Q _ => (C.zoneAll _).legal_all X.den Q
        rw [pi_den_eq sm (HXSysGlobal.Obj.legal_const X), C.repr_pi (s := ⊤) sm sm hW hD]
        intro i; rw [← C.act_comp, κ.coherent.eval_diag, C.act_id]; exact hx
      exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩))

/-- Hyperfinite meet `subMeet sm U` (`⋀ₕ i, U i`) of a legal family of subspaces of `X`. -/
def subMeet {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    (U : I → X.Sub) (hU : LegalFam (fun i => (U i).zone)) : X.Sub :=
  (diagHom sm X).preimage (subPi sm (HXSysGlobal.Obj.legal_const X) U hU)

theorem subMeet_le {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    (U : I → X.Sub) (hU : LegalFam (fun i => (U i).zone)) (i : I) :
    subMeet sm U hU ≤ U i := by
  let _ : κ.toKnobs.Ar I := κ.arity sm
  apply sub_le_iff_top.mpr
  intro x hx
  obtain ⟨p, hp, rfl⟩ := view_exists x
  have hm := (Hom.mem_preimage (diagHom sm X) _ _).mp hx
  have hW : LegalFam (fun _ : I => X.wire) := fun Q _ => κ.allWire.legal_all X.wire Q
  have hpi := (Sub.view_mem (subPi sm (HXSysGlobal.Obj.legal_const X) U hU) _).mp hm
  have hi := ((C.repr_pi (s := ⊤) sm sm hW hU _).mp hpi) i
  dsimp only [objPow, HXSysGlobal.Obj.pi] at hi
  rw [← C.act_comp (Knobs.eval (fun _ : I => X.wire) i) (Knobs.diag I X.wire) p,
    κ.coherent.eval_diag, C.act_id] at hi
  exact (Sub.view_mem (U i) hp).mpr hi

theorem le_subMeet {I : Obj.{0}} (sm : G.Small I) {X : C.Obj}
    {U : I → X.Sub} {hU : LegalFam (fun i => (U i).zone)} {W : X.Sub}
    (h : ∀ i, W ≤ U i) : W ≤ subMeet sm U hU := by
  let _ : κ.toKnobs.Ar I := κ.arity sm
  apply sub_le_iff_top.mpr
  intro x hx
  obtain ⟨p, hp, rfl⟩ := view_exists x
  have hW : LegalFam (fun _ : I => X.wire) := fun Q _ => κ.allWire.legal_all X.wire Q
  have hpW := (Sub.view_mem W hp).mp hx
  refine (Hom.mem_preimage (diagHom sm X) _ _).mpr ?_
  change (subPi sm (HXSysGlobal.Obj.legal_const X) U hU).contains
    ((objPow sm X).view (C.act (Knobs.diag I X.wire) p) _)
  rw [Sub.view_mem]
  exact (C.repr_pi (s := ⊤) sm sm hW hU _).mpr fun i => by
    dsimp only [objPow, HXSysGlobal.Obj.pi]
    rw [← C.act_comp (Knobs.eval (fun _ : I => X.wire) i) (Knobs.diag I X.wire) p,
      κ.coherent.eval_diag, C.act_id]
    exact (Sub.cut5_zone_le.mpr (h i)) ⊤ hpW

end PiOps

/-! ## 6. Sector and Stack operations -/

namespace SectorOps
open SubOps HomOps PiOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}

def up (s : Sector V) (U : s.obj.Sub) : V.Sub :=
  ⟨U.zone, s.lo.lo.trans U.lo, U.hi.trans s.hi.hi⟩

def down (s : Sector V) (U : V.Sub) : s.obj.Sub :=
  ⟨(U ⊓ s.hi ⊔ s.lo).zone, Sub.cut5_zone_le.mpr le_sup_right,
    Sub.cut5_zone_le.mpr (sup_le inf_le_right s.le)⟩

theorem up_down (s : Sector V) (U : V.Sub) : up s (down s U) = U ⊓ s.hi ⊔ s.lo := by
  cases U; rfl

theorem up_le_up (s : Sector V) {U W : s.obj.Sub} : up s U ≤ up s W ↔ U ≤ W := by
  rw [← Sub.cut5_zone_le, ← Sub.cut5_zone_le]; rfl

theorem up_injective (s : Sector V) : Function.Injective (up s) :=
  fun _ _ h => le_antisymm ((up_le_up s).mp h.le) ((up_le_up s).mp h.ge)

theorem down_mono (s : Sector V) {U W : V.Sub} (h : U ≤ W) : down s U ≤ down s W := by
  rw [← up_le_up s, up_down, up_down]
  exact sup_le_sup_right (inf_le_inf_right _ h) _

theorem dim_up (s : Sector V) (U : s.obj.Sub) : (up s U).dim = U.dim + s.lo.dim := by
  change C.length U.zone - C.length V.den =
    (C.length U.zone - C.length s.lo.zone) + (C.length s.lo.zone - C.length V.den)
  ring

theorem dim_obj (s : Sector V) : s.obj.dim = s.hi.dim - s.lo.dim := by
  have h := dim_up s ⊤
  change s.hi.dim = s.obj.dim + s.lo.dim at h
  linarith

theorem leak_up (s : Sector V) (U W : s.obj.Sub) : subLeak (up s U) (up s W) = subLeak U W := by
  unfold subLeak
  have hinf : up s (U ⊓ W) = up s U ⊓ up s W := rfl
  rw [← hinf, dim_up, dim_up]; ring

theorem dim_down (s : Sector V) (U : V.Sub) :
    (down s U).dim = (U ⊓ s.hi).dim - (U ⊓ s.lo).dim := by
  have d := dim_up s (down s U)
  rw [up_down] at d
  have e := sub_dim_inf_add_sup (U ⊓ s.hi) s.lo
  rw [inf_assoc, inf_eq_right.mpr s.le] at e
  linarith

def subSector (s : Sector V) (t : Sector s.obj) : Sector V :=
  ⟨up s t.lo, up s t.hi, (up_le_up s).mpr t.le⟩

theorem subSector_obj (s : Sector V) (t : Sector s.obj) : (subSector s t).obj = t.obj := rfl

end SectorOps

/-! ## 7. General `LegalFam` and `Approx` combinators for subspaces and morphisms -/

namespace SubOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {X Y : C.Obj}

theorem legalFam_const_sub {I : Obj.{0}} (U : X.Sub) :
    LegalFam (fun _ : I => U.zone) :=
  fun Q _ => (C.zoneAll _).legal_all U.zone Q

theorem legalFam_comp {I J : Obj.{0}} {U : J → X.Sub} (hU : LegalFam (fun j => (U j).zone))
    {e : I → J} (he : IsInternal (A := I) e) :
    LegalFam (fun i => (U (e i)).zone) := by
  intro Q u
  obtain ⟨v, hv⟩ := legalMap_of_internal he Q u
  have h1 := hU Q v; convert h1 using 1; funext q; rw [← congrFun hv q]

theorem legalFam_inf_sub {I : Obj.{0}} {U V : I → X.Sub}
    (hU : LegalFam (fun i => (U i).zone)) (hV : LegalFam (fun i => (V i).zone)) :
    LegalFam (fun i => (U i ⊓ V i).zone) := by
  intro Q u
  have hp := C.legal_prodZone (fun _ => X.wire) (fun _ => X.wire) _ _
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (hU Q u) (hV Q u)
  have hc := C.legal_cutZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
    (fun _ => Knobs.sub X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
    ((κ.allArr _ _).legal_all _ Q)
  exact C.legal_imageZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
    (fun _ => Knobs.fst X.wire X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
    ((κ.allArr _ _).legal_all _ Q)

theorem legalFam_sup_sub {I : Obj.{0}} {U V : I → X.Sub}
    (hU : LegalFam (fun i => (U i).zone)) (hV : LegalFam (fun i => (V i).zone)) :
    LegalFam (fun i => (U i ⊔ V i).zone) := by
  intro Q u
  have hp := C.legal_prodZone (fun _ => X.wire) (fun _ => X.wire) _ _
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (hU Q u) (hV Q u)
  exact C.legal_imageZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
    (fun _ => Knobs.add X.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
    ((κ.allArr _ _).legal_all _ Q)

theorem legalFam_ite_sub {I : Obj.{0}} {p : I → Prop}
    (hp : ∃ q : Arr I (fixed Prop), ∀ i, Truth (ieval q i) ↔ p i)
    {U V : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) (hV : LegalFam (fun i => (V i).zone)) :
    LegalFam (fun i => (if p i then U i else V i).zone) := by
  obtain ⟨q, hq⟩ := hp
  intro Q u
  obtain ⟨v, hv⟩ := legalMap_of_internal ⟨q, rfl⟩ Q u
  exact C.zoneSpace.patch v (hU Q u) (hV Q u)
    (fun a ha => by dsimp only; rw [ite_eq_left ((hq _).mp (by rwa [← congrFun hv a] at ha))])
    (fun a ha => by dsimp only; rw [ite_eq_right (fun h => ha (by rw [← congrFun hv a]; exact (hq _).mpr h))])

theorem approx_dim_of_legal [EngineHxLaws C] {I : Obj.{0}} (t : Testable I)
    {U : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    ∃ u, Approx (fun i => (U i).dim) u := by
  have hU_p : C.zoneSpace.plot (I := ⟨I, t⟩) (fun i => Law.code (U i).zone) := by
    convert hU ⟨I, t⟩ (iid I) using 1; funext j; rw [idEval]
  obtain ⟨u, hu⟩ := C.legal_length (P := ⟨I, t⟩) (fun _ => X.wire) (fun i => (U i).zone)
    (κ.allWire.legal_all _ _) hU_p
  obtain ⟨v, hv⟩ := approx_const I (C.length X.den)
  exact approx_sub ⟨u, hu⟩ ⟨v, hv⟩

theorem approx_subLeak_of_legal [EngineHxLaws C] {I : Obj.{0}} (t : Testable I)
    {U V : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) (hV : LegalFam (fun i => (V i).zone)) :
    ∃ u, Approx (fun i => subLeak (U i) (V i)) u :=
  approx_sub (approx_dim_of_legal t hU) (approx_dim_of_legal t (legalFam_inf_sub hU hV))

theorem Hom.wireMap_image_zone {X Y : C.Obj} (f : WireMap X Y) (U : X.Sub) :
    (f.hom.image U).zone = C.zoneSup (C.imageZone U.zone f.op) Y.den := by
  apply C.ext; ext y
  simp only [C.repr_zoneSup, C.repr_image]
  constructor
  · intro hy
    have hmem : (f.hom.image U).contains (Y.view y ((f.hom.image U).hi ⊤ hy)) :=
      (Sub.view_mem _ _).mpr hy
    obtain ⟨x, hx, heq⟩ := (Hom.mem_image f.hom U _).mp hmem
    obtain ⟨px, hpx, rfl⟩ := hx
    have hdiff : C.act f.op px - y ∈ C.repr ⊤ Y.den := view_eq_iff.mp heq
    refine ⟨C.act f.op px, ⟨px, hpx, rfl⟩, y - C.act f.op px, ?_, by abel⟩
    simpa only [neg_sub] using (C.repr ⊤ Y.den).neg_mem hdiff
  · rintro ⟨_, ⟨px, hpx, rfl⟩, d, hd, rfl⟩
    have hmem : (f.hom.image U).contains (Y.view (C.act f.op px + d)
        ((C.repr ⊤ Y.num).add_mem (f.n (U.hi ⊤ hpx)) (Y.le ⊤ hd))) := by
      refine (Hom.mem_image f.hom U _).mpr ⟨X.view px (U.hi ⊤ hpx), ⟨px, hpx, rfl⟩, ?_⟩
      change Y.view (C.act f.op px) _ = Y.view (C.act f.op px + d) _
      rw [view_eq_iff, show C.act f.op px - (C.act f.op px + d) = -d by abel]
      exact (C.repr ⊤ Y.den).neg_mem hd
    exact (Sub.view_mem _ _).mp hmem

end SubOps

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

import Conjectures.Bsd.W28P709RoomTask.RoomLift.Calibration
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.UPCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C10/Actual/UPRep and RoomRep. Tensor operations on the canonical sheet
   use the definitions of RadcomMegaC07C08/UPTensor. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model instUPTensor)
open Conjectures.Bsd.PatchC09C13Faithful (nwUl finTen)
open Filter Topology
namespace Conjectures.Bsd.SpineP677.C10
open C09
namespace UPRep

private abbrev data {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : UP.Data U C (upSheet U C) :=
  (model U C).data

private abbrev uob {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (X : ∀ i, (C i).Ob) : (upSheet U C).Ob :=
  (data U C).ob X

private abbrev ucut {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (A : ∀ i, (C i).Cut) : (upSheet U C).Cut :=
  (data U C).cut A

private abbrev uarr {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (f : ∀ i, (C i).Arr) : (upSheet U C).Arr :=
  (data U C).arr f

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {C : ι → Sheet} [∀ i, (C i).Length]

open Conjectures.Bsd.DiagFirst (fits_of_le fits_congr fitsCut_bot fitsCut_map fitsCut_comap
  uob_rk ucut_im ucut_ker fits_one fits_mul fitsArr_mul upRep_uob uob_mul uarr_mul)
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength] [∀ i, (C i).Reg]
local instance tensor : (upSheet U C).Tensor := instUPTensor

lemma ob_mul {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U (fun i => X i * Y i) = uob U X * uob U Y := uob_mul hx hy

lemma arr_mul {f g : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    uarr U (fun i => f i * g i) = uarr U f * uarr U g := uarr_mul hf hg

lemma fitsCut_mul {a b : ∀ i, (C i).Cut} (ha : UP.FitsCut U a) (hb : UP.FitsCut U b) :
    UP.FitsCut U (fun i => a i * b i) := by
  induction ha with
  | full hx =>
    induction hb with
    | full hy =>
      simp only [← Rectangle.full_mul]
      exact .full (fits_mul hx hy)
    | sup hc hd ih ik =>
      simp only [Rectangle.mul_sup]
      exact .sup ih ik
    | mono hb h ih =>
      refine .mono ih (h.mono fun i hi => ?_)
      apply sup_eq_right.mp
      rw [← Rectangle.mul_sup, sup_eq_right.mpr hi]
  | sup hc hd ih ik =>
    simp only [Rectangle.sup_mul]
    exact .sup ih ik
  | mono hb h ih =>
    refine .mono ih (h.mono fun i hi => ?_)
    apply sup_eq_right.mp
    rw [← Rectangle.sup_mul, sup_eq_right.mpr hi]

private lemma fitsArr_of_on {X Y : ∀ i, (C i).Ob} {f : ∀ i, (C i).Arr}
    (hx : UP.Fits U X) (hy : UP.Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (X i) (Y i)) : UP.FitsArr U f :=
  ⟨fits_congr hx (h.mono fun _ hi => hi.src.symm),
   fits_congr hy (h.mono fun _ hi => hi.tgt.symm)⟩

structure RepOb (x : ∀ i, (C i).Ob) (X : (upSheet U C).Ob) : Prop where
  fits : UP.Fits U x
  eq : (model U C).data.ob x = X

structure RepArr (f : ∀ i, (C i).Arr) (F : (upSheet U C).Arr) : Prop where
  fits : UP.FitsArr U f
  eq : (model U C).data.arr f = F

structure RepCut (a : ∀ i, (C i).Cut) (A : (upSheet U C).Cut) : Prop where
  fits : UP.FitsCut U a
  eq : (model U C).data.cut a = A

variable {x y : ∀ i, (C i).Ob} {X Y : (upSheet U C).Ob}
variable {f g : ∀ i, (C i).Arr} {F G : (upSheet U C).Arr}
variable {a b : ∀ i, (C i).Cut} {A B : (upSheet U C).Cut}


lemma RepOb.congr (hx : RepOb x X) (h : ∀ᶠ i in (U : Filter ι), x i = y i) : RepOb y X :=
  ⟨fits_congr hx.fits h, ((data U C).ob_congr h).symm.trans hx.eq⟩

lemma RepOb.eq_of_eq (hx : RepOb x X) (hy : RepOb y Y)
    (h : ∀ᶠ i in (U : Filter ι), x i = y i) : X = Y := by
  rw [← hx.eq, ← hy.eq]
  exact (data U C).ob_congr h

lemma RepArr.congr (hf : RepArr f F) (h : ∀ᶠ i in (U : Filter ι), f i = g i) : RepArr g F :=
  ⟨⟨fits_congr hf.fits.src (h.mono fun _ e => congrArg Arr.src e),
    fits_congr hf.fits.tgt (h.mono fun _ e => congrArg Arr.tgt e)⟩,
    ((data U C).arr_congr h).symm.trans hf.eq⟩

lemma RepArr.eq_of_eq (hx : RepArr f F) (hy : RepArr g G)
    (h : ∀ᶠ i in (U : Filter ι), f i = g i) : F = G := by
  rw [← hx.eq, ← hy.eq]
  exact (data U C).arr_congr h

lemma RepCut.congr (ha : RepCut a A) (h : ∀ᶠ i in (U : Filter ι), a i = b i) : RepCut b A :=
  ⟨.mono ha.fits (h.mono fun _ e => e.ge), ((data U C).cut_congr h).symm.trans ha.eq⟩

lemma RepCut.eq_of_eq (ha : RepCut a A) (hb : RepCut b B)
    (h : ∀ᶠ i in (U : Filter ι), a i = b i) : A = B := by
  rw [← ha.eq, ← hb.eq]
  exact (data U C).cut_congr h

lemma RepOb.id (hx : RepOb x X) : RepArr (fun i => (x i).id) X.id :=
  ⟨⟨hx.fits, hx.fits⟩, by rw [← hx.eq, (data U C).arr_id hx.fits]⟩

lemma RepOb.full (hx : RepOb x X) : RepCut (fun i => (x i).full) X.full :=
  ⟨.full hx.fits, by rw [← hx.eq, (data U C).cut_full hx.fits]⟩

lemma RepArr.im (hf : RepArr f F) : RepCut (fun i => (f i).im) F.im :=
  ⟨.mono (.full hf.fits.tgt) (.of_forall fun i => (f i).im_le_full),
    by rw [← hf.eq]; exact ucut_im hf.fits⟩

lemma RepArr.ker (hf : RepArr f F) : RepCut (fun i => (f i).ker) F.ker :=
  ⟨.mono (.full hf.fits.src) (.of_forall fun i => (f i).ker_le_full),
    by rw [← hf.eq]; exact ucut_ker hf.fits⟩

lemma RepArr.map (hf : RepArr f F) (ha : RepCut a A) :
    RepCut (fun i => (f i).map (a i)) (F.map A) :=
  ⟨fitsCut_map hf.fits, by rw [← hf.eq, ← ha.eq, (data U C).cut_map hf.fits ha.fits]⟩

lemma RepArr.comap (hf : RepArr f F) (ha : RepCut a A) :
    RepCut (fun i => (f i).comap (a i)) (F.comap A) :=
  ⟨fitsCut_comap hf.fits, by rw [← hf.eq, ← ha.eq, (data U C).cut_comap hf.fits ha.fits]⟩

lemma RepCut.inf (ha : RepCut a A) (hb : RepCut b B) :
    RepCut (fun i => a i ⊓ b i) (A ⊓ B) :=
  ⟨.mono ha.fits (.of_forall fun _ => inf_le_left),
    by rw [← ha.eq, ← hb.eq, (data U C).cut_inf ha.fits hb.fits]⟩

lemma RepCut.sup (ha : RepCut a A) (hb : RepCut b B) :
    RepCut (fun i => a i ⊔ b i) (A ⊔ B) :=
  ⟨.sup ha.fits hb.fits, by rw [← ha.eq, ← hb.eq, (data U C).cut_sup ha.fits hb.fits]⟩

lemma RepArr.comp (hg : RepArr g G) (hf : RepArr f F) :
    RepArr (fun i => Arr.comp (g i) (f i)) (Arr.comp G F) :=
  ⟨⟨hf.fits.src, hg.fits.tgt⟩,
    by rw [← hg.eq, ← hf.eq, (data U C).arr_comp hg.fits hf.fits]⟩

lemma RepOb.exists_rep (X : (upSheet U C).Ob) : ∃ x, RepOb x X := by
  obtain ⟨x, h, e⟩ := (data U C).ob_lift X
  exact ⟨x, h, e⟩

lemma RepCut.exists_rep (A : (upSheet U C).Cut) : ∃ a, RepCut a A := by
  obtain ⟨a, h, e⟩ := (data U C).cut_lift A
  exact ⟨a, h, e⟩

lemma RepArr.src (hf : RepArr f F) : RepOb (fun i => (f i).src) F.src :=
  ⟨hf.fits.src, by rw [← hf.eq, (data U C).src_arr]⟩

lemma RepArr.tgt (hf : RepArr f F) : RepOb (fun i => (f i).tgt) F.tgt :=
  ⟨hf.fits.tgt, by rw [← hf.eq, (data U C).tgt_arr]⟩

lemma RepOb.rk (hx : RepOb x X) : Tendsto (fun i => (x i).rk) U (𝓝 X.rk) := by
  rw [← hx.eq]; exact uob_rk hx.fits

lemma RepCut.len (ha : RepCut a A) :
    Tendsto (fun i => len (a i)) U (𝓝 (len A)) := by
  rw [← ha.eq]; exact (data U C).cut_len ha.fits

lemma RepCut.le (ha : RepCut a A) (hb : RepCut b B)
    (h : ∀ᶠ i in (U : Filter ι), a i ≤ b i) : A ≤ B := by
  rw [← ha.eq, ← hb.eq]
  apply inf_eq_left.mp
  rw [← (data U C).cut_inf ha.fits hb.fits]
  exact (data U C).cut_congr (h.mono fun i hi => inf_eq_left.mpr hi)

lemma RepCut.lift_le (ha : RepCut a A) (h : B ≤ A) :
    ∃ b, (∀ i, b i ≤ a i) ∧ RepCut b B := by
  obtain ⟨b, hb⟩ := RepCut.exists_rep B
  exact ⟨_, fun _ => inf_le_right, inf_eq_left.mpr h ▸ hb.inf ha⟩

lemma RepCut.bot : RepCut (U := U) (C := C) (fun _ => ⊥) ⊥ :=
  ⟨fitsCut_bot, (data U C).cut_bot⟩

lemma RepArr.on (hf : RepArr f F) (hx : RepOb x X) (hy : RepOb y Y)
    (h : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (x i) (y i)) : Arr.On F X Y :=
  ⟨hf.src.eq_of_eq hx (h.mono fun _ hi => hi.src),
   hf.tgt.eq_of_eq hy (h.mono fun _ hi => hi.tgt)⟩

lemma RepArr.epi (hf : RepArr f F) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) : F.Epi :=
  hf.im.eq_of_eq hf.tgt.full h

lemma RepOb.one : RepOb (U := U) (C := C) (fun _ => 1) 1 := ⟨fits_one, rfl⟩
lemma RepArr.one : RepArr (U := U) (C := C) (fun _ => 1) 1 :=
  ⟨fitsArr_of_on fits_one fits_one (.of_forall fun i => by
    rw [← Tensor.id_one]; exact ⟨rfl, rfl⟩), by
    simp only [← Tensor.id_one]
    exact (data U C).arr_id fits_one⟩

lemma RepOb.mul (hx : RepOb x X) (hy : RepOb y Y) :
    RepOb (fun i => x i * y i) (X * Y) :=
  ⟨fits_mul hx.fits hy.fits, by rw [← hx.eq, ← hy.eq]; exact ob_mul hx.fits hy.fits⟩

lemma RepArr.mul (hf : RepArr f F) (hg : RepArr g G) :
    RepArr (fun i => f i * g i) (F * G) :=
  ⟨fitsArr_mul hf.fits hg.fits, by rw [← hf.eq, ← hg.eq]; exact arr_mul hf.fits hg.fits⟩

lemma RepOb.swap (hx : RepOb x X) (hy : RepOb y Y) :
    RepArr (fun i => (x i).swap (y i)) (X.swap Y) := by
  refine ⟨fitsArr_of_on (fits_mul hx.fits hy.fits) (fits_mul hy.fits hx.fits)
    (.of_forall fun i => Tensor.braid_on _ _), ?_⟩
  rw [← hx.eq, ← hy.eq]
  exact ((data U C).arr_congr (((upRep_uob hx.fits).and (upRep_uob hy.fits)).mono
    fun i ⟨h1, h2⟩ => congrArg₂ Ob.swap h1 h2)).symm

lemma RepOb.apart (hx : RepOb x X) (hy : RepOb y Y)
    (h : ∀ᶠ i in (U : Filter ι), (x i).Apart (y i)) : X.Apart Y :=
  (hx.swap hy).eq_of_eq (hx.mul hy).id h

variable {κ : Type*}
lemma RepOb.ten {s : Finset κ} {w : ∀ i, κ → (C i).Ob} {v : κ → (upSheet U C).Ob}
    (h : ∀ j ∈ s, RepOb (fun i => w i j) (v j)) :
    RepOb (fun i => finTen s (w i)) (finTen s v) := by
  unfold finTen
  have hs : ∀ i ∈ s.toList, i ∈ s := fun i hi => Finset.mem_toList.mp hi
  generalize s.toList = l at hs ⊢
  induction l with
  | nil => exact .one
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j (hs j (List.mem_cons_self ..))).mul
      (ih fun i hi => hs i (List.mem_cons_of_mem _ hi))

lemma RepArr.ten {s : Finset κ} {w : ∀ i, κ → (C i).Arr} {v : κ → (upSheet U C).Arr}
    (h : ∀ j ∈ s, RepArr (fun i => w i j) (v j)) :
    RepArr (fun i => finTen s (w i)) (finTen s v) := by
  unfold finTen
  have hs : ∀ i ∈ s.toList, i ∈ s := fun i hi => Finset.mem_toList.mp hi
  generalize s.toList = l at hs ⊢
  induction l with
  | nil => exact .one
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j (hs j (List.mem_cons_self ..))).mul
      (ih fun i hi => hs i (List.mem_cons_of_mem _ hi))


lemma RepCut.mul {D : (upSheet U C).Rectangle}
    (ha : RepCut a A) (hb : RepCut b B)
    (hm : ∀ {u v : ∀ i, (C i).Cut}, UP.FitsCut U u → UP.FitsCut U v →
      (model U C).data.cut (fun i => u i * v i) =
        D.cutMonoid.mul ((model U C).data.cut u) ((model U C).data.cut v)) :
    RepCut (fun i => a i * b i) (D.cutMonoid.mul A B) :=
  ⟨fitsCut_mul ha.fits hb.fits, by rw [← ha.eq, ← hb.eq, hm ha.fits hb.fits]⟩

lemma RepOb.tag [∀ i, (C i).Tag] {T : (upSheet U C).Tag}
    (hx : RepOb x X) (r : ℝ)
    (ht : ∀ {u : ∀ i, (C i).Ob}, UP.Fits U u →
      (model U C).data.ob (fun i => (u i).tag r) = T.tagged ((model U C).data.ob u) r) :
    RepOb (fun i => (x i).tag r) (T.tagged X r) := by
  refine ⟨fits_of_le hx.fits (.of_forall fun i => ?_), by rw [← hx.eq, ht hx.fits]⟩
  let D := C i
  let e := (x i).enter r
  have he : e.Iso := Tag.enter_iso _ _
  have h := (Length.charge D).map e le_rfl
  rw [show e.ker = ⊥ from he.1, inf_bot_eq, (Length.charge D).zero, add_zero] at h
  have hl : e.tgt.rk = e.src.rk := by
    change len e.tgt.full = _
    rw [← show e.im = e.tgt.full from he.2]
    exact h
  have hon : Arr.On e (x i) ((x i).tag r) := Tag.enter_on _ _
  rw [hon.src, hon.tgt] at hl
  exact hl.le


end UPRep

open UPRep
open scoped Classical

local instance repPinsFintype {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance repPinsFinite {I : Type} (P : Pins I) : Finite P.J := P.fin.finite
local instance repAtomFintype {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance repAtomFinite {I : Type} (A : Atom I) : Finite A.K := A.fin.finite
local instance repKitLen (s : Kit) : s.N.Length := s.length
local instance repKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance repKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance repKitTag (s : Kit) : s.N.Tag := s.tag
local instance repUpTensor {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).ProductLength] [∀ i, (C i).Reg] : (upSheet U C).Tensor := instUPTensor

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} [UPTheory]
variable (r : Room W G a) (hQ : r.QueryLaw)
include hQ
lemma rep_plug (c p) : RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).plug c p) (r.limit.plug c p) := by
  refine ⟨?_, rfl⟩
  cases p with
  | anc => exact ⟨1, .of_forall fun x => ((hQ.atoms x).toPlugLaw.rk_plug_anc _).le⟩
  | spr w t => exact ⟨1, .of_forall fun x => (hQ.atoms x).toPlugLaw.rk_plug_spr_le ..⟩
  | ind w l t => exact ⟨_, .of_forall fun x => (hQ.atoms x).toPlugLaw.rk_plug_ind_le ..⟩

lemma rep_exit (c p q) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).exit c p q) (r.limit.exit c p q) :=
  ⟨UPRep.fitsArr_of_on (r.rep_plug hQ c p).fits (r.rep_plug hQ c q).fits
    (.of_forall fun x => (hQ.atoms x).toPlugLaw.exit_on ..), rfl⟩

lemma rep_retag (c d p) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).retag c d p) (r.limit.retag c d p) :=
  ⟨UPRep.fitsArr_of_on (r.rep_plug hQ c p).fits (r.rep_plug hQ d p).fits
    (.of_forall fun x => (hQ.atoms x).toPlugLaw.retag_on ..), rfl⟩

variable {I I' : Type} [Fintype I] [Fintype I']

lemma rep_passiveWindow (k b) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).passiveWindow k b) (r.limit.passiveWindow k b) :=
  r.rep_plug hQ ..

lemma rep_window (v : Ind I) (k l u) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).window v k l u) (r.limit.window v k l u) :=
  r.rep_plug hQ (.ind k) (r.fees.indPlug v l u)

lemma rep_full (v : Ind I) (k) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).full v k) (r.limit.full v k) :=
  r.rep_window hQ v k _ _

lemma rep_project (v : Ind I) (k l u) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).project v k l u) (r.limit.project v k l u) :=
  r.rep_exit hQ (.ind k) (r.fees.indPlug v 0 v.h) (r.fees.indPlug v l u)

lemma rep_ancOn (t : I ↪ ℕ) (S) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).ancOn t S) (r.limit.ancOn t S) :=
  .ten fun _ _ => r.rep_plug hQ ..

lemma rep_anc (t : I ↪ ℕ) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).anc t) (r.limit.anc t) :=
  r.rep_ancOn hQ t _

lemma rep_trayOn (A : Atom I) (S) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).trayOn A S) (r.limit.trayOn A S) :=
  .ten fun _ _ => r.rep_full hQ ..

lemma rep_tray (A : Atom I) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).tray A) (r.limit.tray A) :=
  r.rep_trayOn hQ A _

lemma rep_plateOn (P : Pins I) (c S) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).plateOn P c S) (r.limit.plateOn P c S) :=
  .ten fun i _ => r.rep_plug hQ _ (r.fees.sprPlug P i 1)

lemma rep_plate (P : Pins I) (c) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).plate P c) (r.limit.plate P c) :=
  r.rep_plateOn hQ P c _

lemma rep_pinWindows (P : Pins I) (c u) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).pinWindows P c u) (r.limit.pinWindows P c u) :=
  .ten fun i _ => r.rep_plug hQ _ (r.fees.sprPlug P i (u i))

lemma rep_panel (A : Atom I) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).panel A) (r.limit.panel A) :=
  (r.rep_plate hQ ..).mul (r.rep_tray hQ A)

lemma rep_board (t : I ↪ ℕ) (A : Atom I) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).board t A) (r.limit.board t A) :=
  (r.rep_anc hQ t).mul (r.rep_panel hQ A)

lemma rep_panelRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).panelRest e) (r.limit.panelRest e) :=
  (r.rep_plateOn hQ ..).mul (r.rep_trayOn hQ ..)

lemma rep_boardRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    RepOb (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).boardRest t' e) (r.limit.boardRest t' e) :=
  (r.rep_ancOn hQ ..).mul (r.rep_panelRest hQ e)

lemma rep_exitInd (t : I ↪ ℕ) (A : Atom I) (k l u) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).exitInd t A k l u) (r.limit.exitInd t A k l u) :=
  (r.rep_project hQ ..).mul ((r.rep_anc hQ t).mul ((r.rep_plate hQ ..).mul (r.rep_trayOn hQ A _))).id

lemma rep_exitSpr (t : I ↪ ℕ) (A : Atom I) (j u) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).exitSpr t A j u) (r.limit.exitSpr t A j u) :=
  (r.rep_exit hQ _ (r.fees.sprPlug A.spr j 1) (r.fees.sprPlug A.spr j u)).mul
    ((r.rep_anc hQ t).mul ((r.rep_plateOn hQ ..).mul (r.rep_tray hQ A))).id

lemma rep_ancRetag (t : I ↪ ℕ) (s) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).ancRetag t s) (r.limit.ancRetag t s) :=
  .ten fun _ _ => r.rep_retag hQ ..

lemma rep_plateRetag (P : Pins I) (c d : P.J ↪ Shade) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).plateRetag P c d) (r.limit.plateRetag P c d) :=
  .ten fun i _ => r.rep_retag hQ _ _ (r.fees.sprPlug P i 1)

lemma rep_trayRetag (A : Atom I) (d : A.K ↪ ℕ) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).trayRetag A d) (r.limit.trayRetag A d) :=
  .ten fun i _ => r.rep_retag hQ _ _ (r.fees.indPlug (A.ind i) 0 (A.ind i).h)

omit [Fintype I'] in
lemma rep_boardMap {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (t : I ↪ ℕ) (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    RepArr (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).boardMap t t' e) (r.limit.boardMap t t' e) :=
  (r.rep_ancRetag hQ ..).mul ((r.rep_plateRetag hQ ..).mul (r.rep_trayRetag hQ ..))

lemma rep_atom (t : I ↪ ℕ) (A : Atom I) :
    RepCut (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).atom t A) (r.limit.atom t A) :=
  ⟨UP.FitsCut.mono (.full (r.rep_board hQ t A).fits) (.of_forall fun x => (hQ.atoms x).atom_le t A), rfl⟩

lemma rep_passive (k l b b' p) :
    RepCut (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).passive k l b b' p) (r.limit.passive k l b b' p) :=
  ⟨UP.FitsCut.mono (fitsCut_mul (r.rep_passiveWindow hQ k b).full.fits (r.rep_passiveWindow hQ l b').full.fits)
    (.of_forall fun x => ((hQ.atoms x).passive_grille k l b b' p).le), rfl⟩

lemma rep_passivePanel (A : Atom I) (i j p) :
    RepCut (U := nwUl) (C := fun _ => cohN W) (fun x => (r.kit x).passivePanel A i j p) (r.limit.passivePanel A i j p) :=
  (r.rep_plate hQ ..).full.mul (D := r.limExtra.rectangle)
    ((r.rep_passive hQ ..).mul (D := r.limExtra.rectangle)
      (r.rep_trayOn hQ ..).full r.limExtra.rect_cut_mul) r.limExtra.rect_cut_mul

private lemma rk_plug (c p) (n : ℝ) (h : ∀ x, ((r.kit x).plug c p).rk = n) :
    (r.limit.plug c p).rk = n :=
  tendsto_nhds_unique (r.rep_plug hQ c p).rk
    (tendsto_const_nhds.congr (fun x => (h x).symm))

private lemma limit_plug : r.limit.PlugLaw where
  plug_apart h :=
    (r.rep_plug hQ ..).apart (r.rep_plug hQ ..)
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.plug_apart h)
  plug_apart_extra c p Y k := by
    obtain ⟨y, hy⟩ := RepOb.exists_rep (C := fun _ => cohN W) (U := nwUl) Y
    exact (r.rep_plug hQ c p).apart (hy.tag (T := r.limExtra.tag) (r.extra k) (r.limExtra.tag_ob _))
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.plug_apart_extra c p _ k)
  retag_on c d p :=
    (r.rep_retag hQ ..).on (r.rep_plug hQ ..) (r.rep_plug hQ ..)
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.retag_on ..)
  retag_self c p :=
    (r.rep_retag hQ ..).eq_of_eq (r.rep_plug hQ ..).id
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.retag_self ..)
  retag_comp c d e p :=
    ((r.rep_retag hQ ..).comp (r.rep_retag hQ ..)).eq_of_eq (r.rep_retag hQ ..)
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.retag_comp ..)
  exit_on c p q :=
    (r.rep_exit hQ ..).on (r.rep_plug hQ ..) (r.rep_plug hQ ..)
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.exit_on ..)
  exit_self c p :=
    (r.rep_exit hQ ..).eq_of_eq (r.rep_plug hQ ..).id
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.exit_self ..)
  exit_epi c _ _ h :=
    (r.rep_exit hQ ..).epi (.of_forall fun x => (hQ.atoms x).toPlugLaw.exit_epi _ h)
  exit_comp c _ _ _ h h' :=
    ((r.rep_exit hQ ..).comp (r.rep_exit hQ ..)).eq_of_eq (r.rep_exit hQ ..)
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.exit_comp c h h')
  retag_exit c d p q :=
    ((r.rep_retag hQ ..).comp (r.rep_exit hQ ..)).eq_of_eq
      ((r.rep_exit hQ ..).comp (r.rep_retag hQ ..))
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.retag_exit ..)
  rk_plug_anc c := rk_plug r hQ _ _ _ fun x => (hQ.atoms x).toPlugLaw.rk_plug_anc c
  rk_plug_spr_le c w t :=
    le_of_tendsto (r.rep_plug hQ ..).rk
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.rk_plug_spr_le ..)
  rk_plug_spr c _ _ hw hp hr :=
    rk_plug r hQ _ _ _ fun x => (hQ.atoms x).toPlugLaw.rk_plug_spr c hw hp hr
  rk_plug_ind_le c w l t :=
    le_of_tendsto (r.rep_plug hQ ..).rk
      (.of_forall fun x => (hQ.atoms x).toPlugLaw.rk_plug_ind_le ..)
  rk_plug_ind c _ _ _ hl hw :=
    rk_plug r hQ _ _ _ fun x => (hQ.atoms x).toPlugLaw.rk_plug_ind c hl hw


omit hQ in
private theorem grille_const (x y : (cohN W).Ob) (a₀ : (cohN W).Cut)
    {X Y : r.limit.N.Ob} {A : r.limit.N.Cut}
    (hx : RepOb (U := nwUl) (C := fun _ => cohN W) (fun _ => x) X)
    (hy : RepOb (U := nwUl) (C := fun _ => cohN W) (fun _ => y) Y)
    (ha : RepCut (U := nwUl) (C := fun _ => cohN W) (fun _ => a₀) A)
    (h : (r.kit 0).Grille x y a₀) : r.limit.Grille X Y A := by
  refine ⟨ha.le (hx.full.mul (D := r.limExtra.rectangle) hy.full r.limExtra.rect_cut_mul)
    (.of_forall fun _ => h.le), ?_⟩
  intro ε hε
  obtain ⟨v, hv, le, lt⟩ := h.approx ε hε
  have step (b) (hb : (r.kit 0).Grid x y b) :
      ∃ B, r.limit.Grid X Y B ∧ RepCut (U := nwUl) (C := fun _ => cohN W) (fun _ => b) B := by
    induction hb with
    | @cross u v hc hd =>
      have rc : RepCut (U := nwUl) (C := fun _ => cohN W) (fun _ => u)
          ((model nwUl (fun _ => cohN W)).data.cut (fun _ => u)) :=
        ⟨.mono hx.full.fits (.of_forall fun _ => hc), rfl⟩
      have rd : RepCut (U := nwUl) (C := fun _ => cohN W) (fun _ => v)
          ((model nwUl (fun _ => cohN W)).data.cut (fun _ => v)) :=
        ⟨.mono hy.full.fits (.of_forall fun _ => hd), rfl⟩
      exact ⟨_, .cross (rc.le hx.full (.of_forall fun _ => hc))
        (rd.le hy.full (.of_forall fun _ => hd)),
        (rc.mul (D := r.limExtra.rectangle) hy.full r.limExtra.rect_cut_mul).sup
          (hx.full.mul (D := r.limExtra.rectangle) rd r.limExtra.rect_cut_mul)⟩
    | inf _ _ ih ij =>
      obtain ⟨_, hs, rs⟩ := ih
      obtain ⟨_, ht, rt⟩ := ij
      exact ⟨_, .inf hs ht, rs.inf rt⟩
  obtain ⟨B, hb, rb⟩ := step v hv
  refine ⟨B, hb, ha.le rb (.of_forall fun _ => le), ?_⟩
  have hB : len B = len v := tendsto_nhds_unique rb.len tendsto_const_nhds
  have hA : len A = len a₀ := tendsto_nhds_unique ha.len tendsto_const_nhds
  rw [hB, hA]
  exact lt

/-- Transfer atom law to limit. Passive diagonals (and slots)
are themselves stable on the nose, not just approximable in each
finite system, ensuring uniformity for grid approximation. -/
theorem limit_atomLaw
    (stable : ∀ x y k b,
      (r.kit x).passiveWindow k b = (r.kit y).passiveWindow k b)
    (diag : ∀ x y k l b b' p,
      (r.kit x).passive k l b b' p = (r.kit y).passive k l b b' p) :
    r.limit.AtomLaw where
  toPlugLaw := limit_plug r hQ
  atom_le t A :=
    (r.rep_atom hQ t A).le (r.rep_board hQ t A).full
      (.of_forall fun x => (hQ.atoms x).atom_le ..)
  atom_free t A hm hi hb :=
    (r.rep_atom hQ t A).eq_of_eq (r.rep_board hQ t A).full
      (.of_forall fun x => (hQ.atoms x).atom_free t A hm hi hb)
  atom_emb t e he :=
    (r.rep_atom hQ ..).le ((r.rep_atom hQ ..).mul (D := r.limExtra.rectangle) (r.rep_boardRest hQ t e).full r.limExtra.rect_cut_mul)
      (.of_forall fun x => (hQ.atoms x).atom_emb t he)
  atom_iso t t' e hf he :=
    (r.rep_atom hQ ..).eq_of_eq ((r.rep_boardMap hQ t t' e).map (r.rep_atom hQ ..))
      (.of_forall fun x => (hQ.atoms x).atom_iso t t' hf he)
  atom_split t _ _ h h₁ h₂ :=
    (r.rep_atom hQ ..).eq_of_eq ((r.rep_atom hQ ..).mul (D := r.limExtra.rectangle) (r.rep_atom hQ ..) r.limExtra.rect_cut_mul)
      (.of_forall fun x => (hQ.atoms x).atom_split t h h₁ h₂)
  passive_grille k l b b' p :=
    grille_const r _ _ _
      ((r.rep_passiveWindow hQ k b).congr (.of_forall fun x => stable x 0 k b))
      ((r.rep_passiveWindow hQ l b').congr (.of_forall fun x => stable x 0 l b'))
      ((r.rep_passive hQ k l b b' p).congr (.of_forall fun x => diag x 0 k l b b' p))
      ((hQ.atoms 0).passive_grille ..)
  atom_passive t A i j h hi hj hz p :=
    (r.rep_atom hQ ..).eq_of_eq
      ((r.rep_atom hQ t A).inf ((r.rep_anc hQ t).full.mul (D := r.limExtra.rectangle) (r.rep_passivePanel hQ A i j p) r.limExtra.rect_cut_mul))
      (.of_forall fun x => (hQ.atoms x).atom_passive t A h hi hj hz p)


class Actual (r : Room W G a) : Prop
    extends QueryLaw r, TrialLaw r, Rounded r where
  stable (x y k b) : (r.kit x).passiveWindow k b = (r.kit y).passiveWindow k b
  diag (x y k l b b' p) :
    (r.kit x).passive k l b b' p = (r.kit y).passive k l b b' p


omit hQ in
theorem atomLaw_of_actual [hA : r.Actual] : r.limit.AtomLaw :=
  r.limit_atomLaw hA.toQueryLaw (Actual.stable (r := r)) (Actual.diag (r := r))

end Room

namespace Calib
open Conjectures.Bsd.RadcomMegaC07C08 (pullCharge_apply)
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (r : Room W G a) (hQ : r.QueryLaw) [r.Rounded]
include hQ
variable {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)

theorem atom_volume (x : NW) :
    len ((r.kit x).atom t A) = r.sky.v (A.leafEdges x) (A.leafWidths x 0) := by
  rw [← r.query_volume x t A 0]
  change _ = len (r.query x t A fun _ => Pulse.zero)
  rw [hQ.query_zero]
  exact pullCharge_apply (cohNuEta W) (Length.charge W.G) ((hQ.atoms x).atom_le t A)

variable [UPTheory] (hM : r.sky.MatrixLaw)
include hM

theorem atom_eq :
    len (r.limit.atom t A) = r.sky.spreadVol A.bg (A.raw a) :=
  tendsto_nhds_unique (r.rep_atom hQ t A).len
    ((query_limit r.sky hM A 0).congr' (.of_forall fun x => (atom_volume r hQ t A x).symm))

theorem secants : r.Secants where
  query_loss x t A C _ hε := by
    obtain ⟨K, h⟩ := late_loss r.sky hM A x C hε
    refine ⟨K, fun p hb ho => ?_⟩
    rw [atom_volume r hQ, r.query_volume]
    exact h p hb ho
  query_len t A σ := by
    rw [atom_eq r hQ _ _ hM]
    exact (query_limit r.sky hM A σ).congr' (.of_forall fun x =>
      (r.query_volume x t A (signals σ x)).symm)
  query_secant t A σ q hq s c hs hc := by
    have flip {a b : ℝ} (h : a < -b) : b < -a := by linarith only [h]
    filter_upwards [probe_bound r.sky hM A σ hq hs (flip hc)] with x hx
    obtain ⟨b, hb, h⟩ := hx
    exact (flip hb).trans_le (r.query_deg x t A (signals σ x) h)

omit hQ [r.Rounded] in
theorem bare_eq : @bare _ _ r.sky = @Kit.bareVol r.limit := by
  funext K _ D
  change _ = r.sky.spreadVol (J := Empty) 0 (hmatBlock 1 0 D)
  rw [hM.spreadVol_no_spread, recover_lr]
  rfl

theorem calibration (law : Sweep.Law (bare r.sky) a) : r.limit.Calib where
  len_atom t A := atom_eq r hQ t A hM
  len_ker_exitInd t A k l u hl hlu hu :=
    tendsto_nhds_unique ((r.rep_atom hQ t A).inf (r.rep_exitInd hQ t A k l u).ker).len
      ((ind_limit r.sky hM A k (u-l)).congr'
        (.of_forall fun x => (r.ker_volume x t A k hl hlu hu).symm))
  len_ker_exitSpr_le t A j u _ _ _ _ hu hbg peel := by
    letI := hM.toCenterLaw.raw_laws
    letI := r.sky.base
    change _ ≤ _ * Sweep.bill (@Kit.bareVol r.limit) a u _ _ _
    rw [← bare_eq r hM]
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto ((r.rep_atom hQ t A).inf (r.rep_exitSpr hQ t A j u).ker).len
    exact (sweep_bound r.sky A j u law hbg hu.1 peel hε).mono
      fun x hx => (r.ker_sweep x t A j hu).trans hx


end Calib

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} [UPTheory]

/-- Calibration, transfer of finite atoms, and secants for the same directed sky. -/
theorem good_of_actual (r : Room W G a) [actual : r.Actual]
    (hM : r.sky.MatrixLaw) (law : Sweep.Law (Calib.bare r.sky) a) : r.Good where
  toQueryLaw := actual.toQueryLaw
  toTrialLaw := actual.toTrialLaw
  toSecants := Calib.secants r actual.toQueryLaw hM
  skyLaw := hM
  atomLaw := r.atomLaw_of_actual
  calib := Calib.calibration r actual.toQueryLaw hM law

end Room

end Conjectures.Bsd.SpineP677.C10
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C10/Sweep/Bill, Dup, Step, C10/Actual/RoomService and C09/Stage.
   Scalar pivots and block operations use the existing quaternion matrices. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (EvalTheory)
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes price)
open Filter
open scoped Topology Classical
namespace Conjectures.Bsd.SpineP677.C10
open C09 C09.Raw
namespace Sweep

variable {G : QGroup} {a : ℕ} (S : Raw.Sky G a) (hM : S.MatrixLaw)

abbrev Interval := Set.Icc (0 : ℝ) 1

lemma eventually_forall_compact {α β : Type} (f : β → α) (s : β → Interval)
    {u : Filter α} {p : β → Prop}
    (h : ∀ (v : Filter β) (z : Interval), Tendsto f v u → Tendsto s v (𝓝 z) →
      ∀ᶠ b in v, p b) :
    ∀ᶠ a in u, ∀ b, f b = a → p b := by
  have : {b | p b} ∈ comap f u := by
    apply mem_iff_ultrafilter.mpr
    intro v hv
    exact h v _ (tendsto_comap.mono_left hv) (v.map s).le_nhds_lim
  exact mem_comap'.mp this

variable {K : Type} {r c : ℝ}

lemma continuous_path (c : ℝ) : Continuous (fun s : Interval => path c s) := by
  unfold path; fun_prop

lemma continuous_rate (hc : 0 < c) : Continuous (fun s : Interval => rate c s) :=
  continuous_const.div (continuous_path c) fun s => (path_pos hc s.2).ne'


variable [Finite K]

lemma continuous_test (hr : 0 < r) (hc : 0 < c) (b : QCol K) (C : HMat K) :
    Continuous (fun s : Interval => test r c b C s) := by
  have hg : ∀ s : Interval, path c s ≠ 0 := fun s => (path_pos hc s.2).ne'
  have hq := continuous_subtype_val.div (continuous_path c) hg
  have hi := (continuous_path c).inv₀ hg
  have ht := (continuous_rate hc).sub (continuous_rate hr)
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_entries.mpr
  rintro (i | ⟨⟩) (j | ⟨⟩)
  · exact tendsto_entries.mp ((continuous_const (y := C) |>.sub
      (hq.smul (continuous_const (y := b.cov)))).tendsto s) i j
  · exact (hi.smul (continuous_const (y := b i ()))).tendsto s
  · exact ((hi.smul (continuous_const (y := b j ()))).star).tendsto s
  · simp only [test, hmatAug, entry_block_rr, HMat.mat_diag, QMat.diag_apply, if_true]
    exact (Quaternion.continuous_coe.comp ht).tendsto s

abbrev center : Vol := fun D => S.center 0 D

include hM in
lemma le_bill [Fintype K] (hr : 0 < r) (hc : 0 < c) (b : QCol K) (C : HMat K) (s : Interval) :
    path c s ^ a * S.center 0 (test r c b C s) ≤ bill (center S) a r c b C := by
  letI := hM.toCenterLaw.raw_laws
  letI := S.base
  have h := ((continuous_path c).pow a).mul
    ((S.continuous_center 0).comp (continuous_test hr hc b C))
  exact le_ciSup (isCompact_range h).bddAbove s

private def unitEntry : QMat Unit Unit ≃ₗ[ℝ] ℍ where
  toFun M := M () ()
  invFun t := QMat.ofMatrix (Matrix.of fun _ _ => t)
  left_inv M := by apply QMat.ext; rintro ⟨⟩ ⟨⟩; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma detP_unit {t : ℝ} (ht : 0 < t) : (t • (1 : HMat Unit)).detP = t := by
  have hp : (t • (1 : HMat Unit)).PosDef := by
    intro x hx
    rw [HMat.smul_quad]
    apply mul_pos ht
    have hh := trace_col_pos hx
    simp only [HMat.quad, HMat.mat_one, QMat.mul_one, QMat.tr_fintype,
      Fintype.sum_unique, QMat.mul_apply_fintype, QMat.adj_apply,
      Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self]
    simpa [finsum_eq_sum_of_fintype, pow_two] using hh
  have e : (t • (1 : QMat Unit Unit)).colMap =
      t • (LinearMap.id : QMat Unit Unit →ₗ[ℝ] QMat Unit Unit) :=
    LinearMap.ext fun x => by change (t • (1 : QMat Unit Unit)) * x = t • x; simp
  have d : Module.finrank ℝ (QMat Unit Unit) = 1 * 2 * 2 := by
    rw [unitEntry.finrank_eq, Quaternion.finrank_eq_four]
  rw [HMat.detP, ite_eq_left hp, HMat.det, HMat.mat_smul, HMat.mat_one, QMat.gdet, e,
    LinearMap.det_smul, d, LinearMap.det_id, mul_one, abs_pow, abs_of_pos ht,
    pow_mul, pow_mul, pow_one, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq ht.le]

lemma scalar_inv {t : ℝ} (ht : t ≠ 0) :
    (Conjectures.Bsd.RadcomC14C15A.hmatInv (t • (1 : HMat Unit))).mat =
      t⁻¹ • (1 : QMat Unit Unit) := by
  let x : QMat Unit Unit := t • 1
  let y : QMat Unit Unit := t⁻¹ • 1
  have hxy : x * y = 1 := by simp [x, y, smul_smul, ht]
  have hyx : y * x = 1 := by simp [x, y, smul_smul, ht]
  have hu : IsUnit x := ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  change Ring.inverse x = y
  calc
    _ = Ring.inverse x * (x * y) := by rw [hxy, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel x hu, one_mul]

variable {I J : Type} [Finite I] [Finite J]

def dup (r s : ℝ) (C : HMat (K ⊕ Unit)) : HMat (Unit ⊕ (K ⊕ Unit)) :=
  let h := hmatLr C - 1
  hmatBlock (1 + s • h)
    (Real.sqrt s • QMat.ofMatrix (Matrix.of fun i j => Sum.elim
      (fun k => star (C (.inl k) (.inr i))) (fun j => h i j) j))
    (hmatBlock (hmatUl C) (hmatUr C) (h - rate r s • 1))

def dupEdge (s : ℝ) (B : QMat I (K ⊕ Unit)) : QMat I (Unit ⊕ (K ⊕ Unit)) :=
  QMat.ofMatrix (Matrix.of fun i j => Sum.elim
    (fun u => Real.sqrt s • B i (.inr u)) (fun k => B i k) j)

def doubled (r s : ℝ) (D : HMat (I ⊕ (K ⊕ Unit))) : HMat ((I ⊕ Unit) ⊕ (K ⊕ Unit)) :=
  (hmatBlock (hmatUl D) (dupEdge s (hmatUr D)) (dup r s (hmatLr D))).select
    (Equiv.sumAssoc ..)

@[simp] lemma entry_ul (C : HMat (I ⊕ K)) (i j : I) :
    hmatUl C i j = C (.inl i) (.inl j) := entry_select C _ i j
@[simp] lemma entry_lr (C : HMat (I ⊕ K)) (i j : K) :
    hmatLr C i j = C (.inr i) (.inr j) := entry_select C _ i j
@[simp] lemma entry_ur (C : HMat (I ⊕ K)) (i : I) (j : K) :
    hmatUr C i j = C (.inl i) (.inr j) := rfl

set_option maxHeartbeats 550000 in
lemma continuous_doubled (r : ℝ) (hr : 0 < r) :
    Continuous (fun x : Interval × HMat (I ⊕ (K ⊕ Unit)) => doubled r x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he := tendsto_entries.mp (continuous_snd.tendsto x)
  have ha := ((continuous_rate hr).comp continuous_fst).tendsto x
  have hs := (continuous_subtype_val.comp continuous_fst).tendsto x
  have ht := hs.sqrt
  apply tendsto_entries.mpr
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp only [doubled, entry_select, Equiv.sumAssoc_apply_inl_inl,
      Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr, entry_block_ll,
      entry_block_rr, entry_block_lr, entry_block_rl, entry_ul, entry_lr, entry_ur,
      dup, dupEdge, QMat.ofMatrix_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      HMat.mat_add, QMat.add_apply, HMat.mat_smul, QMat.smul_apply, HMat.mat_sub,
      QMat.sub_apply, star_smul, star_trivial, star_star]
  · exact he (.inl i) (.inl j)
  · exact ht.smul (he (.inl i) (.inr (.inr j)))
  · exact he (.inl i) (.inr (.inl j))
  · exact he (.inl i) (.inr (.inr j))
  · exact ht.smul (he (.inl j) (.inr (.inr i))).star
  · exact tendsto_const_nhds.add (hs.smul ((he (.inr (.inr i)) (.inr (.inr j))).sub tendsto_const_nhds))
  · exact ht.smul (he (.inr (.inl j)) (.inr (.inr i))).star
  · exact ht.smul ((he (.inr (.inr i)) (.inr (.inr j))).sub tendsto_const_nhds)
  · exact (he (.inl j) (.inr (.inl i))).star
  · exact ht.smul (he (.inr (.inl i)) (.inr (.inr j)))
  · exact he (.inr (.inl i)) (.inr (.inl j))
  · exact he (.inr (.inl i)) (.inr (.inr j))
  · exact (he (.inl j) (.inr (.inr i))).star
  · exact ht.smul ((he (.inr (.inr j)) (.inr (.inr i))).sub tendsto_const_nhds).star
  · exact (he (.inr (.inl j)) (.inr (.inr i))).star
  · exact ((he (.inr (.inr i)) (.inr (.inr j))).sub tendsto_const_nhds).sub
      (ha.smul tendsto_const_nhds)

lemma doubled_zero (r : ℝ) (D : HMat (I ⊕ (K ⊕ Unit))) (i : (I ⊕ Unit) ⊕ (K ⊕ Unit)) :
    (doubled r 0 D - 1) (.inl (.inr ())) i = 0 := by
  rw [HMat.mat_sub, QMat.sub_apply, doubled, entry_select]
  rcases i with (i|i)|(i|i) <;> simp [dup, dupEdge, QMat.one_apply, -HMat.mat_select]


private def coords : Unit ⊕ (K ⊕ Unit) → K ⊕ Unit := Sum.elim Sum.inr id
private def factor (s : ℝ) : Unit ⊕ (K ⊕ Unit) → ℝ :=
  Sum.elim (fun _ => Real.sqrt s) (fun _ => 1)

private theorem dupEdge_apply (s : ℝ) (B : QMat I (K ⊕ Unit))
    (i : I) (j : Unit ⊕ (K ⊕ Unit)) :
    dupEdge s B i j = factor s j • B i (coords j) := by
  cases j <;> simp [dupEdge, factor, coords]

private theorem pull_dupEdge (s : ℝ) (A : HMat I) (B : QMat I (K ⊕ Unit))
    (x y : Unit ⊕ (K ⊕ Unit)) :
    A.pull (dupEdge s B) x y = factor s y • factor s x • A.pull B (coords x) (coords y) := by
  letI := Fintype.ofFinite I
  simp only [HMat.mat_pull, QMat.mul_apply_fintype, QMat.adj_apply, dupEdge_apply,
    star_smul, star_trivial, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [← Finset.smul_sum, smul_mul_assoc, mul_smul_comm]

set_option maxHeartbeats 750000 in
lemma schur_dup (r : ℝ) (s : Interval) (A : HMat I) (B : QMat I (K ⊕ Unit))
    (C : HMat (K ⊕ Unit)) :
    hmatSchur A (dupEdge s B) (dup r s C) = dup r s (hmatSchur A B C) := by
  apply HMat.ext_apply
  rintro (i | (i | i)) (j | (j | j)) <;>
    simp [hmatSchur, dup, pull_dupEdge, factor, coords, smul_smul, Real.mul_self_sqrt s.prop.1,
      star_sub, HMat.star_apply, smul_sub, -HMat.mat_pull, -HMat.mat_select] <;> abel

private lemma unit_path (s c : ℝ) :
    (1 : HMat Unit) + s • (HMat.diag (fun _ => c) - 1) = path c s • (1 : HMat Unit) := by
  apply HMat.ext_apply
  rintro ⟨⟩ ⟨⟩
  simp [QMat.one_apply, QMat.diag_apply, path, ← Quaternion.coe_mul_eq_smul]

private def pivotEdge (s c : ℝ) (b : QCol K) : QMat Unit (K ⊕ Unit) :=
  Real.sqrt s • QMat.ofMatrix (Matrix.of fun i j => Sum.elim (fun k => star (b k i))
    (fun j => (HMat.diag (fun _ : Unit => c) - 1 : HMat Unit) i j) j)

private def pivotBase (r s c : ℝ) (b : QCol K) (C : HMat K) : HMat (K ⊕ Unit) :=
  hmatBlock C b (HMat.diag (fun _ => c) - 1 - rate r s • 1)

private lemma dup_aug (r s c : ℝ) (b : QCol K) (C : HMat K) :
    dup r s (hmatAug C b c) =
      hmatBlock (path c s • (1 : HMat Unit)) (pivotEdge s c b) (pivotBase r s c b C) := by
  simp only [dup, hmatAug, recover_lr, recover_ur, recover_ul, entry_block_lr, unit_path]
  rfl

set_option maxHeartbeats 750000 in
private lemma schur_pivot (r : ℝ) (s : Interval) (hc : 0 < c) (b : QCol K) (C : HMat K) :
    hmatSchur (path c s • (1 : HMat Unit)) (pivotEdge s c b) (pivotBase r s c b C) =
      test r c b C s := by
  have hp := path_pos hc s.prop
  have he : 1 - s.val * (path c s)⁻¹ * (c - 1) = (path c s)⁻¹ := by
    field_simp
    unfold path
    ring
  have he' : c - 1 - rate r s - s.val * (path c s)⁻¹ * ((c - 1) * (c - 1)) =
      rate c s - rate r s := by
    rw [mul_left_comm, ← mul_assoc]
    unfold rate
    field_simp
    unfold path
    ring
  have hz (z : ℍ) :
      z - ((c-1) * (s.val * (path c s)⁻¹)) • z = (path c s)⁻¹ • z := by
    have H := congrArg (fun t : ℝ => t • z) he
    simpa only [sub_smul, one_smul, mul_comm (c - 1)] using H
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;>
    simp [hmatSchur, pivotEdge, pivotBase, test, hmatAug, scalar_inv hp.ne',
      QMat.mul_apply_fintype, QMat.one_apply, QMat.diag_apply, star_smul, star_trivial,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, Real.mul_self_sqrt s.prop.1]
  all_goals simp only [← Quaternion.coe_inv, ← Quaternion.coe_one,
    ← Quaternion.coe_sub, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul,
    smul_smul, div_eq_mul_inv]
  all_goals try simp only [mul_comm, mul_left_comm, mul_assoc,
    Real.mul_self_sqrt s.prop.1, smul_smul]

  all_goals rw [← mul_assoc (Real.sqrt s.val), Real.mul_self_sqrt s.prop.1]
  · exact hz _
  · exact hz _
  · rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul, ← Quaternion.coe_mul, mul_one,
      ← Quaternion.coe_sub, ← Quaternion.coe_sub]
    rw [← he']
    congr 1
    ring

lemma spreadVol_dup (r : ℝ) (s : Interval) {c : ℝ} (hc : 0 < c) (b : QCol K) (C : HMat K) :
    S.spreadVol 0 (dup r s (hmatAug C b c)) = path c s ^ a * S.center 0 (test r c b C s) := by
  rw [dup_aug, S.spreadVol_block, detP_unit (path_pos hc s.prop), schur_pivot r s hc]

include hM in
lemma spreadVol_doubled_le [Fintype K] (r : ℝ) (s : Interval)
    (A : HMat I) (B : QMat I (K ⊕ Unit)) (C₀ : HMat (K ⊕ Unit))
    (hr : 0 < r) (hA : A.PosDef) {c : ℝ} {C : HMat K} {b : QCol K}
    (hc : 0 < c) (hs : hmatSchur A B C₀ = hmatAug C b c) :
    S.spreadVol 0 (doubled r s (hmatBlock A B C₀)) ≤
      A.detP ^ a * bill (center S) a r c b C := by
  have he := hM.spreadVol_elim (0 : Edges (K ⊕ Unit) Packet) A (dupEdge s B) (dup r s C₀)
  unfold hmatSelect at he
  rw [doubled, recover_ul, recover_ur, recover_lr, he,
      schur_dup, hs, spreadVol_dup S r s hc]
  exact mul_le_mul_of_nonneg_left (le_bill S hM hr hc b C s) (pow_nonneg A.detP_nonneg _)

section
variable {J₁ K₁ : Type} [Finite J₁] [Finite K₁]
include hM

theorem tendsto_center_expand {α : Type} {l : Filter α}
    {A : α → HMat (J₁ ⊕ K₁)} {E : HMat (J₁ ⊕ K₁)}
    (ht : Tendsto A l (𝓝 E)) {L : α → Type} [∀ i, Finite (L i)]
    (f : ∀ i, L i → J₁)
    (hf : ∀ j, (∀ i, (E - 1) (.inl j) i = 0) ∨
      Tendsto (fun t => fiberSize (f t) j) l atTop) :
    Tendsto (fun x => S.center 0 (expandMat a (f x) (A x))) l (𝓝 (S.spreadVol 0 E)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := hM.center_expand E hε
  have he : ∀ᶠ x in l, ∀ i j, ‖A x i j - E i j‖ < (m + 1 : ℝ)⁻¹ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (tendsto_entries.mp ht i j) ((m + 1 : ℝ)⁻¹) (by positivity)
  have hlarge : ∀ᶠ x in l, ∀ j, (∀ i, E (.inl j) i = (1 : HMat (J₁ ⊕ K₁)) (.inl j) i) ∨
      m ≤ fiberSize (f x) j := by
    apply eventually_all.mpr
    intro j
    rcases hf j with h|h
    · refine .of_forall fun _ => Or.inl fun i => sub_eq_zero.mp ?_
      exact h i
    · exact (h.eventually (eventually_ge_atTop m)).mono fun _ h => Or.inr h
  filter_upwards [he, hlarge] with x hx hx'
  rw [Real.dist_eq]
  simpa only [Edges.block_zero] using hm _ hx 0 (f x) hx'
end

abbrev Leaves (I : Type) {n : ℕ} (i : Fin n) := (I × Fin n) ⊕ Fin i.val
abbrev LeavesPlus (I K : Type) {n : ℕ} (i : Fin n) := Leaves I i ⊕ (K ⊕ Unit)

variable {n : ℕ} (i : Fin n)

def leafMap : Leaves I i → I ⊕ Unit := Sum.map Prod.fst (fun _ => ())

def frac : Interval := ⟨_, frac_mem i⟩

def replicate (a : ℕ) (r : ℝ) (D : HMat (I ⊕ (K ⊕ Unit))) : HMat (LeavesPlus I K i) :=
  expandMat a (leafMap i) (doubled r (frac i) D)

lemma fiberSize_leafMap_inl (j : I) : fiberSize (leafMap i) (.inl j) = n := by
  let f : Fin n → {l : Leaves I i // leafMap i l = .inl j} := fun k => ⟨.inl (j, k), rfl⟩
  have hf : f.Bijective := by
    constructor
    · intro x y h
      have hh := congrArg Subtype.val h
      simpa [f] using hh
    · rintro ⟨(⟨j', k⟩ | k), h⟩
      · cases h; exact ⟨k, rfl⟩
      · cases h
  simpa [fiberSize] using (Nat.card_congr (Equiv.ofBijective f hf)).symm

lemma fiberSize_leafMap_inr (x : Unit) : fiberSize (leafMap (I := I) i) (.inr x) = i.val := by
  let f : Fin i.val → {l : Leaves I i // leafMap i l = .inr ()} := fun k => ⟨.inr k, rfl⟩
  have hf : f.Bijective := by
    constructor
    · intro x y h
      have hh := congrArg Subtype.val h
      simpa [f] using hh
    · rintro ⟨(l|k), h⟩
      · cases h
      · exact ⟨k, rfl⟩
  simpa [fiberSize] using (Nat.card_congr (Equiv.ofBijective f hf)).symm

variable {ι : Type} {u : Filter ι}

variable (r : ℝ)
include hM
lemma tendsto_replicate (hr : 0 < r)
    {D : HMat (I ⊕ (K ⊕ Unit))} {D' : ι → HMat (I ⊕ (K ⊕ Unit))}
    (hD : Tendsto D' u (𝓝 D))
    {N : ι → ℕ} (hN : Tendsto N u atTop)
    {s : Interval} (j : ∀ t, Fin (N t))
    (hs : Tendsto (fun t => frac (j t)) u (𝓝 s)) :
    Tendsto (fun t => S.center 0 (replicate (j t) a r (D' t))) u
      (𝓝 (S.spreadVol 0 (doubled r s D))) := by
  have ht : Tendsto (fun t => doubled r (frac (j t)) (D' t)) u (𝓝 (doubled r s D)) := by
    simpa only [Function.comp_def] using
      ((continuous_doubled r hr).tendsto (s, D)).comp (hs.prodMk_nhds hD)
  apply tendsto_center_expand S hM ht (fun t => leafMap (j t))
  rintro (k|⟨⟩)
  · right; simpa only [fiberSize_leafMap_inl] using hN
  · rcases s.prop.1.eq_or_lt with hz|hp
    · left; rw [← hz]; exact doubled_zero _ _
    · right
      simp only [fiberSize_leafMap_inr]
      apply tendsto_natCast_atTop_iff (R := ℝ) |>.mp
      refine (Tendsto.pos_mul_atTop hp
        (continuous_subtype_val.continuousAt.tendsto.comp hs)
        (tendsto_natCast_atTop_iff.mpr hN)).congr fun t =>
          div_mul_cancel₀ _ (by exact_mod_cast (j t).pos.ne')

lemma eventually_replicate [Fintype K] (hr : 0 < r)
    (A : HMat I) (B : QMat I (K ⊕ Unit)) (C₀ : HMat (K ⊕ Unit))
    (hA : A.PosDef) {c : ℝ} {C : HMat K} {b : QCol K}
    (hc : 0 < c) (hs : hmatSchur A B C₀ = hmatAug C b c)
    {D' : ι → HMat (I ⊕ (K ⊕ Unit))} (hD : Tendsto D' u (𝓝 (hmatBlock A B C₀)))
    {N : ι → ℕ} (hN : Tendsto N u atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u, ∀ j : Fin (N t), S.center 0 (replicate j a r (D' t)) ≤
      A.detP ^ a * bill (center S) a r c b C + ε := by
  suffices ∀ᶠ t in u, ∀ x : (t : ι) × Fin (N t), x.1 = t →
      S.center 0 (replicate x.2 a r (D' x.1)) ≤ A.detP ^ a * bill (center S) a r c b C + ε from
    this.mono fun t ht j => ht ⟨t, j⟩ rfl
  apply eventually_forall_compact (β := (t : ι) × Fin (N t)) Sigma.fst (fun x => frac x.2)
  intro v z ht hz
  exact (tendsto_replicate S hM r hr (N := fun x => N x.1) (hD.comp ht) (hN.comp ht)
    (fun x => x.2) hz).eventually
    (ge_mem_nhds ((spreadVol_doubled_le S hM r z A B C₀ hr hA hc hs).trans_lt
      (lt_add_of_pos_right _ hε)))



omit hM
end Sweep
namespace Sweep
open C09 C09.Raw
variable {G : QGroup} {a : ℕ} (S : Raw.Sky G a) (hM : S.MatrixLaw)

def peelMap {I J K : Type} (f : I → J) (q : J) :
    I ⊕ (K ⊕ Unit) → J ⊕ K :=
  Sum.elim (Sum.inl <| f ·) (Sum.elim Sum.inr fun _ => Sum.inl q)

variable {I J K : Type} {n : ℕ}
variable (f : I ↪ J) (q : J) (i : Fin n)

def stepMap : LeavesPlus I K i → (J × Fin n) ⊕ K :=
  Sum.elim (Sum.elim
    (fun j => Sum.inl (f j.1, j.2))
    (fun k => Sum.inl (q, k.castLE i.isLt.le)))
    (Sum.elim Sum.inr (fun _ => Sum.inl (q, i)))

def last : LeavesPlus I K i := .inr (.inr ())

lemma stepMap_last : stepMap f q i (K := K) (last i) = .inl (q, i) := rfl

private lemma cast_lt (k : Fin i.val) : k.castLE i.isLt.le < i := k.isLt

lemma stepMap_injective (hf : ∀ j, f j ≠ q) : Function.Injective (stepMap f q i (K := K)) := by
  rintro ((⟨j, k⟩|k)|(x|_)) ((⟨j', k'⟩|k')|(y|_)) <;>
    simp [stepMap, hf, Ne.symm (hf _), (cast_lt i _).ne, (cast_lt i _).ne']

lemma stepMap_range (hf : ∀ j, j ∈ Set.range f ↔ j ≠ q) (x : (J × Fin n) ⊕ K) :
    x ∈ Set.range (stepMap f q i) ↔ ∀ k, x = .inl (q, k) → k ≤ i := by
  constructor
  · rintro ⟨((⟨j, k⟩|k)|(x|_)), rfl⟩
    · simp [stepMap, (hf _).mp ⟨j, rfl⟩]
    · simpa [stepMap] using (cast_lt i k).le
    · simp [stepMap]
    · simp [stepMap]
  · intro hx
    rcases x with ⟨j, k⟩|x
    · rcases eq_or_ne j q with rfl|hne
      · rcases (hx k rfl).lt_or_eq with hk|rfl
        · exact ⟨.inl (.inr ⟨k.val, hk⟩), rfl⟩
        · exact ⟨.inr (.inr ()), rfl⟩
      · obtain ⟨j', rfl⟩ := (hf _).mpr hne
        exact ⟨.inl (.inl (j', k)), rfl⟩
    · exact ⟨.inr (.inl x), rfl⟩

def scaleLast (x : LeavesPlus I K i) : ℝ := if x = last i then Real.sqrt n else 1

/-- Linearized length divided by a. -/
def cut (a : ℕ) (r : ℝ) : ℝ := (a : ℝ)⁻¹ + rate r (frac i) / n

variable [Fintype I] [Fintype J] [Fintype K]

private lemma push_diag (D : HMat K) (d : K → ℝ) (x y : K) :
    D.push (HMat.diag d).mat x y = d y • d x • D x y := by
  simp [HMat.mat_push, QMat.mul_apply, QMat.diag_apply, finsum_eq_sum_of_fintype,
    mul_smul, apply_ite star]
  rw [Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul]

private lemma diagId_nonneg {I : Type} [Finite I] (i : I) : 0 ≤ HMat.diagId {i} := by
  have e : HMat.diagId {i} = (QMat.unitCol i).cov := by
    apply HMat.ext_apply
    intro j k
    by_cases h : j = i
    · subst j
      simp [QMat.diagId_apply, QMat.unitCol, QMat.single_apply, QMat.mul_apply_fintype, eq_comm, apply_ite star]
    · simp [QMat.diagId_apply, QMat.unitCol, QMat.single_apply, QMat.mul_apply_fintype, h, Ne.symm h]
  rw [e]
  exact col_positive _

omit [Fintype I] in
private lemma leafMap_inl (x : I × Fin n) : leafMap i (.inl x) = .inl x.1 := rfl

omit [Fintype I] in
private lemma leafMap_inr (x : Fin i.val) : leafMap (I := I) i (.inr x) = .inr () := rfl

private lemma fractions (_ : Fin i.val) :
    let x := (Real.sqrt n)⁻¹
    let y := (Real.sqrt i.val)⁻¹
    let z := (frac i).val
    y * Real.sqrt z = x ∧ x * y * Real.sqrt z = x * x ∧
      y * x * Real.sqrt z = x * x ∧ y * y * z = x * x := by
  intro x y z
  have h : y * Real.sqrt z = x := by
    have hi : 0 < (i.val : ℝ) := by exact_mod_cast (‹Fin i.val›).pos
    dsimp only [z, frac, x, y]
    rw [Real.sqrt_div hi.le, div_eq_mul_inv, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨h, by rw [mul_assoc, h], by rw [mul_comm y x, mul_assoc, h], ?_⟩
  rw [← h, mul_mul_mul_comm y (Real.sqrt z), Real.mul_self_sqrt (frac i).prop.1]

set_option maxHeartbeats 1800000 in
lemma push_step (hf : ∀ j, f j ≠ q) (r : ℝ) (D : HMat (J ⊕ K)) :
    ((expand a n D).select (stepMap f q i) - cut i a r • HMat.diagId {last i}).push
        (HMat.diag (scaleLast i)).mat =
      replicate i a r (D.select (peelMap f q)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hz := (Real.sqrt_pos.2 hn).ne'
  apply HMat.ext_apply
  intro x y
  rw [push_diag, HMat.mat_sub, QMat.sub_apply, entry_select]
  rcases x with (⟨j, l⟩|l)|(k|_) <;> rcases y with (⟨j', l'⟩|l')|(k'|_) <;>
    simp [scaleLast, last, expand, stepMap, QMat.diagId_apply, replicate, -HMat.mat_select,
      expandMat_inl_inl, expandMat_inl_inr, expandMat_inr_inl, expandMat_inr_inr,
      QMat.one_apply, doubled, dup, dupEdge, amplitude, peelMap,
      hf, Ne.symm (hf _), (cast_lt i _).ne, (cast_lt i _).ne',
      leafMap_inl, leafMap_inr, fiberSize_leafMap_inl, fiberSize_leafMap_inr, HMat.star_apply,
      smul_smul, mul_inv_cancel₀ hz, mul_inv_cancel_left₀ hz]
  case inr.inr.inr.inr =>
    rw [cut, add_smul, add_sub_add_left_eq_sub, smul_sub, smul_smul, smul_smul,
      mul_div_cancel₀ _ hn.ne', ← mul_inv, Real.mul_self_sqrt hn.le, mul_inv_cancel₀ hn.ne',
      one_smul]
  all_goals obtain ⟨h, h₁, h₂, h₃⟩ := fractions i ‹Fin i.val›; simp only [h, h₁, h₂, h₃]

lemma cut_le (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    cut i a r ≤ length a r i / a := by
  have ha' : 0 < (a : ℝ) := by positivity
  rw [le_div_iff₀ ha', cut, add_mul, inv_mul_cancel₀ ha'.ne', mul_comm _ (a : ℝ)]
  exact length_lower a hr i

include hM in
lemma center_step_le (hf : ∀ j, f j ≠ q) {r : ℝ} (hr : 0 < r) (D : HMat (J ⊕ K)) :
    n * S.center 0 ((expand a n D).select (stepMap f q i) -
      (length a r i / a) • HMat.diagId {last i}) ≤
    S.center 0 (replicate i a r (D.select (peelMap f q))) := by
  have hz : 0 ≤ scaleLast (I := I) (K := K) i := fun x => by
    rw [Pi.zero_apply, scaleLast]; split <;> positivity
  rw [← push_step f q i hf, hM.toCenterLaw.center_scale _ _ _ hz (fun _ _ _ => rfl)]
  have hp : ∏ x : LeavesPlus I K i, scaleLast i x ^ 2 = (n : ℝ) := by
    simp [scaleLast, apply_ite (· ^ 2)]
  rw [hp]
  apply mul_le_mul_of_nonneg_left (hM.toCenterLaw.center_mono 0 (sub_le_sub_left ?_ _)) (by positivity)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr (cut_le i hM.toCenterLaw.raw_laws.toBasic.pos' hr))
    (diagId_nonneg _)

lemma select_trim (D : HMat K) (t : ℝ) {e : J → K} (he : e.Injective) (j : J) :
    (D - t • HMat.diagId {e j}).select e = D.select e - t • HMat.diagId {j} := by
  apply HMat.ext_apply
  intro x y
  simp only [entry_select, HMat.mat_sub, QMat.sub_apply, HMat.mat_smul,
    QMat.smul_apply, HMat.mat_diagId, QMat.diagId_apply, Finset.mem_singleton, he.eq_iff]

include hM in
lemma center_select {L : Type} [Finite L] (D : HMat K) (g : L ≃ K) :
    S.center 0 (D.select g) = S.center 0 D := hM.toCenterLaw.center_reindex 0 D g

include hM in
lemma center_trim_congr (D : HMat K) (t : ℝ) {e : I → K} {e' : J → K}
    (he : e.Injective) (he' : e'.Injective) (hr : Set.range e = Set.range e')
    {x : I} {y : J} (h : e x = e' y) :
    S.center 0 (D.select e - t • HMat.diagId {x}) =
    S.center 0 (D.select e' - t • HMat.diagId {y}) := by
  rw [← select_trim D t he, ← select_trim D t he', h]
  let u := Equiv.ofInjective e he
  let v := Equiv.ofInjective e' he'
  let g := (u.trans (Set.equivOfEq hr)).trans v.symm
  have hg (i : I) : e' (g i) = e i := by
    change (v (v.symm _)).val = _
    rw [v.apply_symm_apply]; rfl
  rw [← center_select S hM ((D - _).select e') g]
  congr 1
  apply HMat.ext_apply
  intro i j
  simp only [entry_select, hg]

include hM in
lemma eventually_step {q : J} {D : HMat (J ⊕ K)}
    {r m c : ℝ} {b : QCol K} {C : HMat K}
    (hr : 0 < r) (h : Kit.sweepPeel D q m c b C)
    {ι : Type} {u : Filter ι} {N : ι → ℕ} (hN : Tendsto N u atTop)
    {D' : ι → HMat (J ⊕ K)} (hD : Tendsto D' u (𝓝 D)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u, StepLE (center S) a (N t) (D' t) q r (m ^ a * bill (center S) a r c b C + ε) := by
  obtain ⟨hc, I, _, f, hf, A, B, C₀, hD₀, hA, rfl, hs⟩ := h
  have hf' (j : I) := (hf _).mp ⟨j, rfl⟩
  have ht : Tendsto (fun t => (D' t).select (peelMap f q)) u (𝓝 (hmatBlock A B C₀)) := by
    change D.select (peelMap (K := K) f q) = _ at hD₀
    rw [← hD₀]
    apply tendsto_entries.mpr
    intro i j
    simp only [entry_select]
    exact tendsto_entries.mp hD _ _
  filter_upwards [eventually_replicate S hM r hr A B C₀ hA hc hs ht hN hε] with t hrep
  intro i L _ e l hl he
  dsimp only [center]
  rw [center_trim_congr S hM _ _ e.injective (stepMap_injective f q i hf')
    (by ext; rw [he, stepMap_range f q i hf]) (hl.trans (stepMap_last ..).symm),
    le_div_iff₀' (by exact_mod_cast i.pos : 0 < (N t : ℝ))]
  exact (center_step_le S hM f q i hf' hr _).trans (hrep i)


end Sweep

local instance rootPinsFintype {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance rootPinsFinite {I : Type} (P : Pins I) : Finite P.J := P.fin.finite
local instance rootAtomFintype {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance rootAtomFinite {I : Type} (A : Atom I) : Finite A.K := A.fin.finite
local instance rootKitLen (s : Kit) : s.N.Length := s.length

namespace Calib
variable {a : ℕ} {G : QGroup} (S : Raw.Sky G a) (hM : S.MatrixLaw)
variable {I : Type} [Fintype I] (A : Atom I) (j : A.spr.J) (u : ℝ)
include hM

theorem sweep_of_matrix (hbg : A.bg = 0) (hu : 0 < u)
    {m c : ℝ} {b : QCol A.K} {C : HMat A.K}
    (h : Kit.sweepPeel (A.raw a) (.inr j) m c b C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in (NW.ul : Filter NW), (∑ i, stepHere S A j u x i) ≤
      m ^ a * Sweep.bill (bare S) a u c b C + ε := by
  letI := hM.toCenterLaw.raw_laws
  letI := S.base
  apply NW.eventually_iff.mpr
  filter_upwards [Sweep.eventually_step S hM hu h n_limit (mat_limit a A) (half_pos hε)] with n hn
  have lt := (step_sum_le S A j u hn).trans_lt
    (add_lt_add_right (half_lt_self hε) _)
  exact (tendsto_finsetSum _ (fun i _ => step_limit S A j u hbg n i)).eventually
    (ge_mem_nhds lt)



omit hM
variable {W : Coh} [W.Core] [UPTheory]
variable (r : Room W G a) (hQ : r.QueryLaw) [r.Rounded] (hr : r.sky.MatrixLaw)
include hQ hr

theorem calibration_of_matrix : r.limit.Calib where
  len_atom t A := atom_eq r hQ t A hr
  len_ker_exitInd t A k l u hl hlu hu :=
    tendsto_nhds_unique ((r.rep_atom hQ t A).inf (r.rep_exitInd hQ t A k l u).ker).len
      ((ind_limit r.sky hr A k (u-l)).congr'
        (.of_forall fun x => (r.ker_volume x t A k hl hlu hu).symm))
  len_ker_exitSpr_le t A j u _ _ _ _ hu hbg peel := by
    letI := hr.toCenterLaw.raw_laws
    letI := r.sky.base
    change _ ≤ _ * Sweep.bill (@Kit.bareVol r.limit) a u _ _ _
    rw [← bare_eq r hr]
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto ((r.rep_atom hQ t A).inf (r.rep_exitSpr hQ t A j u).ker).len
    exact (sweep_of_matrix r.sky hr A j u hbg hu.1 peel hε).mono
      fun x hx => (r.ker_sweep x t A j hu).trans hx



end Calib

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} [UPTheory]

/-- All fields of Good for the actual room and the given matrix law on its sky. -/
theorem good_of_matrix (r : Room W G a) [actual : r.Actual] (hM : r.sky.MatrixLaw) :
    r.Good where
  toQueryLaw := actual.toQueryLaw
  toTrialLaw := actual.toTrialLaw
  toSecants := Calib.secants r actual.toQueryLaw hM
  skyLaw := hM
  atomLaw := r.atomLaw_of_actual
  calib := Calib.calibration_of_matrix r actual.toQueryLaw hM

end Room

end Conjectures.Bsd.SpineP677.C10

end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   Cat/UP/Complete, Extras, FitsCut and Rectangle for the actual room. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC07C08 (cohN)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model instUPTensor)
open Conjectures.Bsd.PatchC09C13Faithful (nwUl)
open Conjectures.Bsd.DiagFirst
open Filter Topology

namespace Conjectures.Bsd.SpineP677.C10.Canonical
open C09

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y : ∀ i, (C i).Ob} {A B : ∀ i, (C i).Cut}
open scoped Classical
theorem fits_cover (ha : UP.FitsCut U A) :
    ∃ S : Finset (∀ i, (C i).Ob), (∀ X ∈ S, UP.Fits U X) ∧
      ∀ᶠ i in (U : Filter ι), ∀ x ∈ (A i).support, ∃ X ∈ S, X i = x := by
  induction ha with
  | @full X hx =>
    refine ⟨{X}, by simpa using hx, .of_forall fun i x h => ⟨X, by simp, ?_⟩⟩
    exact (Finset.mem_singleton.mp (Cut.support_singleton le_rfl h)).symm
  | sup _ _ ih ik =>
    obtain ⟨S,s,c⟩ := ih
    obtain ⟨T,t,d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c,d] with i c d x h
    rw [Cut.support_sup, Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨X,hx,rfl⟩ := c x h
      exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X,hx,rfl⟩ := d x h
      exact ⟨X, Finset.mem_union_right _ hx, rfl⟩
  | mono _ h ih =>
    obtain ⟨S,s,c⟩ := ih
    refine ⟨S,s,?_⟩
    filter_upwards [c,h] with i c h x hx
    exact c x (Cut.support_mono h hx)

/-- Induct from single hosts and sup. -/
theorem fit_sup
    {p : ∀ A : ∀ i, (C i).Cut, UP.FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : UP.Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full),
      p A (fitsCut_cut hx h))
    (sup : ∀ A B (ha : UP.FitsCut U A) (hb : UP.FitsCut U B),
      p A ha → p B hb → p _ (ha.sup hb)) (ha : UP.FitsCut U A) :
    p A ha := by
  classical
  obtain ⟨S,s,c⟩ := fits_cover ha
  let part (T : Finset (∀ i, (C i).Ob)) i := T.sup fun X => A i ⊓ (X i).full
  have aux (T) (ht : T ⊆ S) : ∃ h, p (part T) h := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [part, Finset.sup_empty]
      exact ⟨fitsCut_bot, single _ _ fits_zero (.of_forall fun _ => bot_le)⟩
    | @insert X T _ ih =>
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨h,pT⟩ := ih ht.2
      simp only [part, Finset.sup_insert]
      have hX := s _ ht.1
      have hi := (fitsCut_inf_left (A := A) (fitsCut_full hX))
      exact ⟨hi.sup h, sup _ _ hi h (single _ _ hX (.of_forall fun _ => inf_le_right)) pT⟩
  obtain ⟨h,pS⟩ := aux S le_rfl
  let err (i : ι) := if part S i = A i then ⊥ else A i
  have eq : (fun i => part S i ⊔ err i) = A := by
    funext i
    unfold err
    split
    · simp [*]
    · exact sup_eq_right.mpr (Finset.sup_le fun _ _ => inf_le_left)
  have e : ∀ᶠ i in (U : Filter ι), err i ≤ (0 : (C i).Ob).full := by
    filter_upwards [c] with i c
    have h' : (A i).support ⊆ S.image (fun X => X i) := fun x hx =>
      Finset.mem_image.mpr (c x hx)
    have hi : part S i = A i := by
      simpa only [part, Finset.sup_image, Function.comp_def] using
        Cut.sup_inf_full_of_subset h'
    simp [err, hi]
  have z : ∃ h, p (fun i => part S i ⊔ err i) h :=
    ⟨h.sup (fitsCut_cut fits_zero e), sup _ _ h (fitsCut_cut fits_zero e) pS (single _ _ fits_zero e)⟩
  rw [eq] at z
  exact z.choose_spec


variable [Small.{1} ι] [UPTheory]

lemma cut_gap (ha : UP.FitsCut U A) (hb : UP.FitsCut U B) :
    Tendsto (fun i => gap (A i) (B i)) U (𝓝 (gap (ucut U A) (ucut U B))) := by
  unfold gap
  rw [← ucut_inf ha hb]
  exact (ucut_len ha).sub (ucut_len (fitsCut_inf_right ha))

lemma cut_dist (ha : UP.FitsCut U A) (hb : UP.FitsCut U B) :
    Tendsto (fun i => dist (A i) (B i)) U (𝓝 (dist (ucut U A) (ucut U B))) :=
  (cut_gap ha hb).add (cut_gap hb ha)

private lemma chooseAlong {P : ℕ → ι → Prop}
    (free : ∃ f : ι → ℕ, Tendsto f U atTop)
    (h : ∀ k, ∀ᶠ i in (U : Filter ι), P k i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ᶠ i in (U : Filter ι), P (d i) i := by
  classical
  obtain ⟨f,hf⟩ := free
  let d i := Nat.findGreatest (fun n => P n i) (f i)
  refine ⟨d, tendsto_atTop.2 (fun k => ?_), ?_⟩
  · filter_upwards [hf.eventually (eventually_ge_atTop k), h k] with i hi hp
    exact Nat.le_findGreatest hi hp
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (P := fun n => P n i) (Nat.zero_le (f i)) hi

theorem diagonal_cut (free : ∃ f : ι → ℕ, Tendsto f U atTop) (ha : UP.FitsCut U A) (B : ℕ → ∀ i, (C i).Cut)
    (hb : ∀ n, ∀ᶠ i in (U : Filter ι), B n i ≤ A i)
    (hc : CauchySeq (fun n => ucut U (B n)))
    (P : ℕ → ι → Prop) (hp : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧
      (∀ᶠ i in (U : Filter ι), B (d i) i ≤ A i ∧ P (d i) i) ∧
      Tendsto (fun n => ucut U (B n)) atTop (𝓝 (ucut U (fun i => B (d i) i))) := by
  obtain ⟨r, -, rpos, rlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let q n := ucut U (B n)
  have hs n := ha.mono (hb n)
  have hm n : ∀ᶠ i in (U : Filter ι), (B n i ≤ A i ∧ P n i) ∧
      ∀ k ≤ n, dist (B k i) (B n i) < dist (q k) (q n) + r n := by
    refine ((hb n).and (hp n)).and ?_
    exact (eventually_all_finite (Set.finite_le_nat n)).mpr fun k _ =>
      (cut_dist (hs k) (hs n)).eventually_lt_const
        (lt_add_of_pos_right _ (rpos n))
  obtain ⟨d, hd, h⟩ := chooseAlong free hm
  refine ⟨d, hd, h.mono fun _ => And.left, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hs' : UP.FitsCut U (fun i => B (d i) i) := ha.mono (h.mono fun _ hi => hi.1.1)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε/3) (by positivity)
  refine ⟨N, fun k hk => lt_of_le_of_lt (le_of_tendsto (cut_dist (hs k) hs') ?_)
    (show ε/3 + ε/3 < ε by linarith only [hε])⟩
  filter_upwards [h, hd.eventually (eventually_ge_atTop k),
    hd.eventually (rlim.eventually_lt_const (show 0 < ε/3 by positivity))] with i hi hi' hr
  exact (hi.2 k hi').le.trans (add_le_add (hN _ hk _ (le_trans hk hi')).le hr.le)

def completed (U : Ultrafilter ι) (C : ι → Sheet) [∀ i, (C i).Length]
    (free : ∃ f : ι → ℕ, Tendsto f U atTop) : (upSheet U C).Complete where
  complete a := by
    obtain ⟨A, ha, rfl⟩ := ucut_lift a
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro q hq
    choose B hb e using fun n => ucut_lift_le ha (q n).property
    have e' : (fun n => ucut U (B n)) = fun n => (q n).val := funext e
    have h : CauchySeq (fun n => ucut U (B n)) := by
      rw [e']
      exact hq.map uniformContinuous_subtype_val
    obtain ⟨d, _, hd, ht⟩ := diagonal_cut free ha B (fun n => .of_forall (hb n)) h
      (fun _ _ => True) (by simp)
    rw [e'] at ht
    exact ⟨⟨_, ucut_mono ha (hd.mono fun _ => And.left)⟩, tendsto_subtype_rng.2 ht⟩



section
variable [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

local instance : (upSheet U C).Tensor := instUPTensor

private lemma fit_incl (hx : UP.Fits U X) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    UP.FitsArr U (fun i => (X i).incl (A i)) :=
  ⟨fits_of_le hx (ha.mono fun i hi => by
      rw [Ob.src_incl, Ob.rk_sub _ _ hi]; exact len_mono hi),
   fits_congr hx (.of_forall fun i => (Ob.tgt_incl _ _).symm)⟩

private lemma image_inclusion (hx : UP.Fits U X)
    (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (uarr U (fun i => (X i).incl (A i))).im = ucut U A := by
  rw [← ucut_im (fit_incl hx ha)]
  exact ucut_congr (ha.mono fun _ hi => Ob.im_incl hi)

private lemma image_product {D : Sheet} [D.Tensor] [D.Rectangle] (f g : D.Arr) :
    (f * g).im = f.im * g.im := by
  rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]; rfl

theorem cut_product (ha : UP.FitsCut U A) (hb : UP.FitsCut U B) :
    ucut U (fun i => A i * B i) = ucut U A * ucut U B := by
  induction ha using fit_sup with
  | sup _ _ a b h k =>
    simp only [Rectangle.sup_mul]
    rw [ucut_sup (UPRep.fitsCut_mul a hb) (UPRep.fitsCut_mul b hb), ucut_sup a b,
      h, k, Rectangle.sup_mul]
  | single X A hx a =>
    induction hb using fit_sup with
    | sup _ _ b c h k =>
      simp only [Rectangle.mul_sup]
      rw [ucut_sup (UPRep.fitsCut_mul (fitsCut_cut hx a) b)
        (UPRep.fitsCut_mul (fitsCut_cut hx a) c), ucut_sup b c, h, k, Rectangle.mul_sup]
    | single Y B hy b =>
      rw [← image_inclusion hx a, ← image_inclusion hy b, ← image_product,
        ← uarr_mul (fit_incl hx a) (fit_incl hy b), ← ucut_im (fitsArr_mul (fit_incl hx a) (fit_incl hy b))]
      exact ucut_congr ((a.and b).mono fun i h => by rw [image_product, Ob.im_incl h.1, Ob.im_incl h.2])

variable [∀ i, (C i).Tag]

lemma fit_tag (hx : UP.Fits U X) (r : ℝ) : UP.Fits U (fun i => (X i).tag r) :=
  fits_of_le hx (.of_forall fun i => by
    have h := (Tag.enter_iso (X i) r).rk_eq
    rw [(Tag.enter_on (X i) r).src, (Tag.enter_on (X i) r).tgt] at h
    exact h.ge)

def chosenTag (U : Ultrafilter ι) (C : ι → Sheet) [∀ i, (C i).Length]
    [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).ProductLength] [∀ i, (C i).Tag] : (upSheet U C).Tag where
  tagged x r := uob U (fun i => (upRep x i).tag r)
  enter x r := uarr U (fun i => (upRep x i).enter r)
  enter_on x r := by
    simpa only [uob_upRep, Ob.tag, Ob.enter] using uarr_on (U := U)
      (.of_forall fun i => Tag.enter_on (upRep x i) r)
  enter_iso x r := uarr_iso
    (fitsArr_of_on (fits_upRep x) (fit_tag (fits_upRep x) r)
      (.of_forall fun i => Tag.enter_on (upRep x i) r))
    (.of_forall fun _ => Tag.enter_iso ..)
  apart x y r s h := by
    have hx := fit_tag (fits_upRep x) r
    have hy := fit_tag (fits_upRep y) s
    unfold Ob.Apart Ob.swap
    rw [← uarr_braid hx hy, ← uob_mul hx hy, ← uarr_id (fits_mul hx hy)]
    exact uarr_congr (.of_forall fun _ => Tag.apart _ _ h)

end

local instance (W : Coh) [W.Core] [UPTheory] : (upSheet nwUl (fun _ => cohN W)).Tensor := instUPTensor

def roomLim (W : Coh) [W.Core] [UPTheory] : RoomLim W where
  ab := inferInstance
  rectangle := instUPRectangle
  biexact := instUPBiexact
  complete := completed nwUl (fun _ => cohN W) ⟨Prod.fst, by
    apply tendsto_atTop.2
    intro n
    apply NW.eventually_iff.mpr
    exact ((eventually_ge_atTop n).filter_mono NW.f_le).mono fun _ hi => .of_forall fun _ => hi⟩
  tag := chosenTag nwUl (fun _ => cohN W)
  rk_mul := uob_mul_rk
  rk_one := by
    change len (1 : (upSheet nwUl (fun _ => cohN W)).Ob).full = 1
    rw [Rectangle.full_one]; exact ProductLength.len_one
  rect_cut_one := by
    change ucut (C := fun _ => cohN W) nwUl (fun _ => 1) = 1
    simp_rw [← Rectangle.full_one, ucut_full fits_one, uob_one]
  rect_cut_mul := cut_product
  tag_ob r hx := by
    symm
    apply uob_congr
    exact (upRep_uob hx).mono fun i hi => by rw [hi]
  tag_enter r hx := by
    symm
    apply uarr_congr
    exact (upRep_uob hx).mono fun i hi => by rw [hi]

end Conjectures.Bsd.SpineP677.C10.Canonical
end

/- C09/Matrix/UniformLoss. Trace bounds for leaf groups. -/
noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Quaternion Classical Topology
namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {G : QGroup} {a : ℕ} {I J K L : Type}
section
variable [Finite I] [Finite J]

theorem trace_block (D : HMat I) (P : QMat I J) (C : HMat J) :
    (hmatBlock D P C).tr = D.tr + C.tr := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [HMat.tr, QMat.tr_fintype, Fintype.sum_sum_type, entry_block_ll, entry_block_rr]

theorem trace_vcat (x : QCol I) (y : QCol J) :
    (qmatVcat x y).cov.tr = x.cov.tr + y.cov.tr := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

theorem trace_onesCol (I : Type) [Finite I] : (onesCol I).cov.tr = Nat.card I := by
  let := Fintype.ofFinite I
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

theorem trace_cov_smul (s : ℝ) (x : QCol I) : (s • x).cov.tr = s ^ 2 * x.cov.tr := by
  let := Fintype.ofFinite I
  simp [finsum_eq_sum_of_fintype, norm_smul, mul_pow, Finset.mul_sum]

theorem trace_one (I : Type) [Finite I] : (1 : HMat I).tr = Nat.card I := by
  let := Fintype.ofFinite I
  simp [HMat.tr, QMat.tr_fintype, Nat.card_eq_fintype_card, QMat.one_apply]

theorem trace_diag [Fintype I] (k : I → ℝ) : (HMat.diag k).tr = ∑ i, k i := by
  simp [HMat.tr, QMat.tr_fintype, QMat.diag_apply]

theorem trace_mono {D E : HMat I} (h : D ≤ E) : D.tr ≤ E.tr := by
  have h' := trace_nonneg (sub_nonneg.mpr h)
  simpa [HMat.tr] using h'

theorem diag_positive [Fintype I] {v : I → ℝ} (h : ∀ i, 0 ≤ v i) :
    0 ≤ HMat.diag v := by
  have h1 : 0 ≤ (1 : HMat I) := by
    apply HMat.nonneg_iff.mpr
    intro x
    rw [HMat.quad, HMat.mat_one, QMat.mul_one, QMat.tr_mul_comm]
    exact trace_nonneg (col_positive x)
  let d := fun i => Real.sqrt (v i)
  have he : (1 : HMat I).push (HMat.diag d).mat = HMat.diag v := by
    apply HMat.ext_apply
    intro i j
    rw [Raw.Sky.push_diag]
    by_cases hij : i = j
    · subst j
      simp [QMat.one_apply, QMat.diag_apply, d, Real.mul_self_sqrt (h i),
        ← Quaternion.coe_mul_eq_smul]
    · simp [QMat.one_apply, QMat.diag_apply, hij]
  rw [← he]
  apply HMat.nonneg_iff.mpr
  intro x
  simpa [HMat.quad, QMat.mul_assoc] using HMat.quad_nonneg h1 ((HMat.diag d).mat.adj * x)

end

namespace Foam
variable [Finite I]
theorem cap_mono (a : ℕ) {D E : HMat I} (h : D ≤ E) : cap a D ≤ cap a E := by
  unfold cap
  exact sub_le_sub (mul_le_mul_of_nonneg_left (trace_mono h) (by positivity)) le_rfl

theorem cap_block [Finite J] (D : HMat I) (P : QMat I J) (C : HMat J) :
    cap a (hmatBlock D P C) = cap a D + cap a C := by
  rw [cap, trace_block, Nat.card_sum, Nat.cast_add, cap, cap]; ring

theorem budget_cap (a : ℕ) (D : HMat I) :
    budget (widths a D) = Real.exp (cap a D) := by
  let := Fintype.ofFinite I
  simp only [budget, cap, widths_apply, HMat.diagonal, HMat.tr, QMat.tr_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Finset.mul_sum]

theorem budget_le {D : HMat I} {M : ℝ} (h : cap a D ≤ M) :
    budget (widths a D) ≤ Real.exp M := by
  rw [budget_cap]
  exact Real.exp_le_exp.mpr h

end Foam
end Conjectures.Bsd.SpineP677.C09
end

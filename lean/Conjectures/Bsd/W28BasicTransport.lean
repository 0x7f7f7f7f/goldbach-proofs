import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.W28ActionsTransport

import Conjectures.Bsd.ClosureVmarkAxesClosed

/-
SPDX-License-Identifier: Apache-2.0
Proof over the Goldbach RADCOM interfaces. The transport argument follows
OpenAI, openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/BSD/RADCOM/C04/Packet/MapTransport.lean (Apache 2.0).
The tape evaluation proof adapts the length argument in the verified
Goldbach module Conjectures.Bsd.W28ActionsTransport.
-/

noncomputable section
namespace Conjectures.Bsd.BasicAcross

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt

section Fans

variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
variable {X : C.Ob} {U V : C.Cut} {Λ ι : Type*} {a : ℝ} {P : Λ → ℝ → C.Cut}

omit [F.Total] in
lemma fbot : F.cut ⊥ = ⊥ := pp_cut_bot F

lemma ffull (X : C.Ob) : F.cut X.full = (F.ob X).full := pp_cut_full F X

omit [F.Total] in
lemma fsup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := pp_cut_sup F U V

lemma finf (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := pp_cut_inf F hu hv

lemma fim (g : C.Arr) : F.cut g.im = (F.arr g).im := pp_cut_im F g

lemma fmap (g : C.Arr) (hu : U ≤ g.src.full) :
    F.cut (g.map U) = (F.arr g).map (F.cut U) := pp_cut_map F g hu

omit [F.Total] in
lemma map_le (h : U ≤ V) : F.cut U ≤ F.cut V := pp_cut_mono F h

lemma push_le (hu : U ≤ X.full) : F.cut U ≤ (F.ob X).full :=
  (map_le F hu).trans_eq (ffull F X)

lemma map_disjoint (hu : U ≤ X.full) (hv : V ≤ X.full) (h : U ⊓ V = ⊥) :
    F.cut U ⊓ F.cut V = ⊥ := by
  rw [← finf F hu hv, h, fbot]

lemma meet_push (h : ∀ i t, P i t ≤ X.full) (s : Finset Λ) (r : Λ → ℝ) :
    packetMeet X.full P s r ≤ X.full ∧
    packetMeet (F.ob X).full (fun i t => F.cut (P i t)) s r =
      F.cut (packetMeet X.full P s r) := by
  classical
  unfold packetMeet fmeet
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.fold_empty]
    exact ⟨le_rfl, (ffull F _).symm⟩
  | @insert i s hi ih =>
    rw [Finset.fold_insert hi, Finset.fold_insert hi]
    refine ⟨inf_le_of_right_le ih.1, ?_⟩
    rw [ih.2, finf F (h _ _) ih.1]

lemma pull_pair (h : ∀ i t, P i t ≤ X.full) {x y : D.Cut}
    (hp : FanPair (F.ob X).full a (fun i t => F.cut (P i t)) x y) :
    ∃ u v, u ≤ X.full ∧ v ≤ X.full ∧ FanPair X.full a P u v ∧
      F.cut u = x ∧ F.cut v = y := by
  obtain ⟨s, t, d, e, hd, h1, h2, h3, hx, hy⟩ := hp
  obtain ⟨l, el⟩ := meet_push F h s d
  obtain ⟨r, er⟩ := meet_push F h t e
  exact ⟨_, _, l, r, ⟨s,t,d,e,hd,h1,h2,h3,rfl,rfl⟩, el.symm.trans hx, er.symm.trans hy⟩

lemma fan_push (h : IsFan ⊥ X.full a P) :
    IsFan ⊥ (F.ob X).full a (fun i t => F.cut (P i t)) where
  le := bot_le
  pos := h.pos
  mem g t := ⟨bot_le, push_le F (h.mem g t).2⟩
  anti g _ _ ht := map_le F (h.anti g ht)
  zero g := by rw [h.zero, ffull]
  full g := by rw [h.full, fbot]
  compl hp := by
    obtain ⟨u,v,hu,hv,p,rfl,rfl⟩ := pull_pair F (fun i t => (h.mem i t).2) hp
    have q := h.compl p
    refine ⟨map_disjoint F hu hv q.inf, ?_⟩
    rw [← fsup, q.sup, ffull]

lemma stable_push (h : IsFan ⊥ X.full a P) (hs : FanStable ⊥ X.full a P U) :
    FanStable ⊥ (F.ob X).full a (fun i t => F.cut (P i t)) (F.cut U) where
  mem := ⟨bot_le, push_le F hs.mem.2⟩
  splits hp := by
    obtain ⟨u,v,hu,hv,p,rfl,rfl⟩ := pull_pair F (fun i t => (h.mem i t).2) hp
    have q := hs.splits p
    refine ⟨?_, ?_, ?_⟩
    · rw [← finf F hu hv]
      exact map_le F q.lower
    · rw [← fsup]
      exact map_le F q.upper
    · rw [← finf F hs.mem.2 hu, ← finf F hs.mem.2 hv, ← fsup, q.sup]

lemma fam_push {s : Set ι} {r : ι → ℝ} {Q : ι → Λ → ℝ → C.Cut}
    (h : IsFanFam ⊥ X.full s r Q) :
    IsFanFam ⊥ (F.ob X).full s r (fun i g t => F.cut (Q i g t)) where
  le := bot_le
  fan hi := fan_push F (h.fan hi)
  stable hi hj hij g t := stable_push F (h.fan hi) (h.stable hi hj hij g t)

end Fans

section Maps

variable {C D : Sheet} (F : C.Map D)

lemma arr_on {X Y : C.Ob} {f : C.Arr} (h : f.On X Y) :
    (F.arr f).On (F.ob X) (F.ob Y) :=
  ⟨(F.src_arr f).trans (congrArg F.ob h.src), (F.tgt_arr f).trans (congrArg F.ob h.tgt)⟩

lemma f_id [F.Total] (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X (Map.Total.all _)

lemma f_comp [F.Total] {f g : C.Arr} (h : f.tgt = g.src) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) :=
  F.arr_comp' g f h (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

lemma f_unit [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul] : F.ob 1 = 1 := by
  have hu := (F.splits.unit_on).src
  have e : F.splits.unit = 1 := Map.StrictMul.unit_one
  rw [e, ← Tensor.id_one, Ob.src_id] at hu
  exact hu.symm

lemma f_mul [C.Tensor] [D.Tensor] [F.Total] [F.Sym] [F.StrictMul] (X Y : C.Ob) :
    F.ob (X * Y) = F.ob X * F.ob Y := by
  have hs := (F.splits.split_on X Y).src
  have e : F.splits.split X Y = (F.ob X * F.ob Y).id :=
    Map.StrictMul.split_id X Y (Map.Total.all _) (Map.Total.all _)
  rw [e, Ob.src_id] at hs
  exact hs.symm

lemma f_tensor [C.Tensor] [D.Tensor] [F.Total] [F.Sym] [F.StrictMul] (f g : C.Arr) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have hn := Map.Sym.natural (F := F) f g (Map.Total.all _) (Map.Total.all _)
      (Map.Total.all _) (Map.Total.all _)
  change (F.arr f * F.arr g).comp (F.split f.src g.src) =
      (F.split f.tgt g.tgt).comp (F.arr (f * g)) at hn
  rw [Map.StrictMul.split_id _ _ (Map.Total.all _) (Map.Total.all _),
      Map.StrictMul.split_id _ _ (Map.Total.all _) (Map.Total.all _)] at hn
  have hs : (F.arr f * F.arr g).src = F.ob f.src * F.ob g.src := by
    rw [Tensor.src_mul, F.src_arr, F.src_arr]
  have ht : (F.arr (f * g)).tgt = F.ob f.tgt * F.ob g.tgt := by
    rw [F.tgt_arr, Tensor.tgt_mul, f_mul]
  rw [Arr.comp_id hs, Arr.id_comp ht] at hn
  exact hn.symm

lemma f_quot [C.Coker] [D.Coker] [F.Total] [F.PP] [F.StrictQuot]
    {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  have e := Map.StrictQuot.proj (F := F) X U (Map.Total.all _) (Map.Total.all _) h
  have ht := congrArg Arr.tgt e
  rwa [F.tgt_arr, Ob.tgt_proj, Ob.tgt_proj] at ht

end Maps

section Bundles

variable {W V : Coh} [W.Strict] [V.Strict] (f : W.Strong V)

omit [W.Strict] in
lemma inj_eta {A B : W.C.Ob} {p q : W.C.Arr} (hB : W.Bundle B)
    (hp : p.On A B) (hq : q.On A B) (e : W.η.arr p = W.η.arr q) : p = q := by
  have h : p.Par q := ⟨hp.src.trans hq.src.symm, hp.tgt.trans hq.tgt.symm⟩
  have hsum : W.η.arr (p + -q) = W.η.arr (q + -q) := by
    rw [W.η.arr_add' p (-q) ⟨h.src,h.tgt⟩ (Map.Total.all _) (Map.Total.all _),
      W.η.arr_add' q (-q) ⟨rfl,rfl⟩ (Map.Total.all _) (Map.Total.all _), e]
  have him : W.η.cut (p + -q).im = ⊥ := by
    rw [fim, hsum, ← fim, Arr.add_neg_arr, Ob.im_zero, fbot]
  have hz : (p + -q).im = ⊥ :=
    (W.over.bundle_iff B).mp hB (by rw [← hp.tgt]; exact Arr.im_le_full _) him
  apply Arr.extA _ _ h.src h.tgt
  intro x
  have hx : (p + -q) x = 0 := by
    have hh := (p + -q).apply_mem_im x
    rw [hz] at hh
    exact hh
  rw [Arr.add_apply (f := p) (g := -q) ⟨h.src,h.tgt⟩, Arr.neg_apply] at hx
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

omit [W.Strict] in
lemma below_data {A B : W.C.Ob} (h : W.Below A B) :
    (W.incl A B).On A B ∧ W.η.arr (W.incl A B) = (W.η.ob A).id := by
  unfold Coh.incl Coh.lift
  rw [dite_eq_left h.toIntegral]
  exact h.lift.choose_spec

lemma f_incl {A B : W.C.Ob} (h : W.Below A B) :
    f.c.arr (W.incl A B) = V.incl (f.c.ob A) (f.c.ob B) := by
  obtain ⟨ht, he⟩ := below_data h
  have ht' := arr_on f.c ht
  have he' : V.η.arr (f.c.arr (W.incl A B)) = (V.η.ob (f.c.ob A)).id := by
    rw [f.toMap.eta_arr, he, f_id, f.toMap.eta_ob]
  have h' : V.Below (f.c.ob A) (f.c.ob B) :=
    ⟨⟨f.toMap.bundle h.left, f.toMap.bundle h.right, he' ▸ arr_on V.η ht',
      ⟨_, ht', he'⟩⟩⟩
  obtain ⟨ht'', he''⟩ := below_data h'
  exact inj_eta h'.right ht' ht'' (he'.trans he''.symm)

lemma f_band {A B : W.C.Ob} (h : W.Below A B) :
    f.c.ob (W.band A B) = V.band (f.c.ob A) (f.c.ob B) := by
  have hu : (W.incl A B).im ≤ B.full := by
    simpa only [(below_data h).1.tgt] using (W.incl A B).im_le_full
  unfold Coh.band
  rw [f_quot f.c hu, fim, f_incl f h]

lemma eta_push {A : W.C.Ob} {U : W.C.Cut} (h : U ≤ A.full) :
    V.η.cut (f.c.cut U) = f.g.cut (W.η.cut U) := by
  have hi : (A.incl U).im = U := Ob.im_incl h
  calc
    _ = V.η.cut (f.c.cut (A.incl U).im) := by rw [hi]
    _ = _ := by rw [fim, fim, f.toMap.eta_arr, ← fim, ← fim, hi]

lemma reg_push {A : W.C.Ob} {U : W.G.Cut} (h : W.Reg A U) :
    V.Reg (f.c.ob A) (f.g.cut U) := by
  obtain ⟨X,hx,rfl⟩ := h.lift
  refine ⟨⟨f.toMap.bundle h.bundle, ?_⟩, ⟨_, push_le f.c hx, eta_push f hx⟩⟩
  rw [f.toMap.eta_ob]
  exact push_le f.g h.le

end Bundles

section Places

variable {W V : Coh} [W.Here] [V.Here] (f : W.Strong V) [f.toMap.Here]
variable (p : Nat.Primes) {t : ℝ}

lemma tape_push (ht : 0 ≤ t) :
    f.c.ob ((W.place (some p)).tape t) = (V.place (some p)).tape t := by
  have hb := (W.place (some p)).mono (neg_nonpos.mpr ht)
  rw [(W.place (some p)).zero] at hb
  unfold Coh.Place.tape
  rw [f_band f hb, (f.toMap.place (some p)).line, f_unit]

lemma red_push (ht : 0 ≤ t) (A : W.C.Ob) :
    f.c.ob ((W.place (some p)).red t A) = (V.place (some p)).red t (f.c.ob A) := by
  unfold Coh.Place.red
  rw [f_mul, tape_push f p ht]

lemma red_arr_push (ht : 0 ≤ t) (z : W.C.Arr) :
    f.c.arr ((W.place (some p)).redArr t z) = (V.place (some p)).redArr t (f.c.arr z) := by
  unfold Coh.Place.redArr
  rw [f_tensor, f_id, tape_push f p ht]

end Places

section Packet

lemma row_step {ys : Finset ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ} (hv : PacketRow ys v)
    {t : ℝ} (ht : Conjectures.Bsd.RadcomMegaC07C08.RatReal t) (ht' : 0 ≤ t) :
    (WallDom.rat ys).Step (⟨v,0,t⟩ : Wall ℤ) := by
  refine ⟨?_, ht, ht'⟩
  change v.Cols ys ∧ v.EntriesIn qRat ∧ v ≠ 0
  have mem (i : ℕ) : (QMat.unitRow i).EntriesIn qRat := by
    intro x y
    rw [QMat.unitRow, QMat.single_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  cases hv with
  | @axis i hi =>
    refine ⟨?_, mem i, ?_⟩
    · intro x y h
      by_contra hy
      exact h (by simp [QMat.unitRow, QMat.single_apply, show y ≠ i from ne_of_mem_of_not_mem hi hy |>.symm])
    · intro he
      have e := congrArg (fun u : Conjectures.Bsd.SeedC03.QRow ℕ => u () i) he
      simp [QMat.unitRow, QMat.single_apply] at e
  | @pair i j hi hj hij z _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro x y h
      by_contra hy
      have ei : y ≠ i := (ne_of_mem_of_not_mem hi hy).symm
      have ej : y ≠ j := (ne_of_mem_of_not_mem hj hy).symm
      exact h (by simp [QMat.unitRow, QMat.single_apply, ei, ej])
    · intro x y
      rw [QMat.add_apply, QMat.zsmul_apply]
      exact add_mem (mem i x y) (zsmul_mem (mem j x y) _)
    · intro he
      have e := congrArg (fun u : Conjectures.Bsd.SeedC03.QRow ℕ => u () i) he
      simp [QMat.unitRow, QMat.single_apply, hij] at e


variable {W V : Coh} [Coords W] [Coords V] {P : GoodSet} [RRegular W P] [RRegular V P]
variable (f : W.Strong V) [f.toMap.Here]

variable {E : Conjectures.Bsd.SeedEcTower.Curve}

lemma is_rf (X : (R W P).Ob) : (rf W X).IsRF P :=
  ((rack W P).range _).mp ⟨X,rfl⟩

lemma spec_push {p : Nat.Primes} {d : ℝ} (hd : 0 ≤ d)
    {A : W.C.Ob} {U : W.G.Cut} (hA : W.Bundle A) (hU : U ≤ (W.η.ob A).full) :
    (V.place (some p)).spec d (f.c.ob A) (f.g.cut U) =
      f.c.cut ((W.place (some p)).spec d A U) :=
  ((f.toMap.place (some p)).spec hd ⟨hA,hU⟩).symm

omit [RRegular W P] [RRegular V P] in
lemma packet_push {X : W.C.RF} {a : ℝ} {σ : RFPacket W E} (hx : X.IsRF P)
    (hl : ∀ B w g b, σ B w g b ≤ (W.η.ob (X.S B w)).full)
    (h : IsRFPacket X P a σ) :
    IsRFPacket (f.c.table X) P a (fun B w g b => f.g.cut (σ B w g b)) := by
  constructor
  · intro B w
    change IsFan ⊥ (V.η.ob (f.c.ob (X.S B w))).full _ _
    rw [f.toMap.eta_ob]
    exact fan_push f.g (h.fan B w)
  · intro p hp d hd B w
    change IsFan ⊥ ((V.place (some p)).red d (f.c.ob (X.S B w))).full a
      (fun g b => (V.place (some p)).spec d (f.c.ob (X.S B w)) (f.g.cut (σ B w g b)))
    have he (g b) := spec_push f (p := p) hd (hx.bundle_S B w) (hl B w g b)
    rw [← red_push f p hd]
    simp_rw [he]
    exact fan_push f.c (h.spec_fan hp hd B w)
  · intro B p u v g b
    change (V.η.arr (f.c.arr ((X.slot B).rad p u v))).map (f.g.cut (σ B u g b)) ≤ _
    have ht := arr_on W.η ((hx.toRFLaws.valid.slot B).rad p u v)
    have hu : σ B u g b ≤ (W.η.arr ((X.slot B).rad p u v)).src.full := by
      rw [ht.src]
      exact hl B u g b
    rw [f.toMap.eta_arr, ← fmap f.g _ hu]
    exact map_le f.g (h.map_rad B p u v g b)
  · intro B C w g b
    change (V.η.arr (f.c.arr (X.res B C w))).map (f.g.cut (σ B w g b)) ≤ _
    have ht := arr_on W.η (hx.toRFLaws.valid.res B C w)
    have hu : σ B w g b ≤ (W.η.arr (X.res B C w)).src.full := by
      rw [ht.src]
      exact hl B w g b
    rw [f.toMap.eta_arr, ← fmap f.g _ hu]
    exact map_le f.g (h.map_res B C w g b)

end Packet

section Vertex


variable {W V : Coh} [Coords W] [Coords V] {P : GoodSet} [RRegular W P] [RRegular V P]
variable (f : W.Strong V)

variable (Φ : (R W P).Map (R V P))
variable (hv : ∀ z i, (rVertexStrict V P i).arr (Φ.arr z) =
      f.c.arr ((rVertexStrict W P i).arr z))
include hv

lemma vertex_ob (X : (R W P).Ob) (i : SlotV) :
    (rVertexStrict V P i).ob (Φ.ob X) = f.c.ob ((rVertexStrict W P i).ob X) := by
  have he := congrArg Arr.src (hv X.id i)
  rwa [(rVertexStrict V P i).src_arr, Φ.src_arr, f.c.src_arr,
    (rVertexStrict W P i).src_arr, Ob.src_id] at he

lemma vertex_id (X : (R W P).Ob) : Φ.arr X.id = (Φ.ob X).id := by
  apply (rack V P).faithful
  · rw [Φ.src_arr, Ob.src_id, Ob.src_id]
  · rw [Φ.tgt_arr, Ob.tgt_id, Ob.tgt_id]
  · intro i
    change (rVertexStrict V P i).arr _ = (rVertexStrict V P i).arr _
    rw [hv, f_id, f_id, f_id, vertex_ob f Φ hv]

lemma vertex_comp {x y : (R W P).Arr} (he : x.tgt = y.src) :
    Φ.arr (y.comp x) = (Φ.arr y).comp (Φ.arr x) := by
  apply (rack V P).faithful
  · rw [Φ.src_arr, Arr.src_comp, Arr.src_comp, Φ.src_arr]
  · rw [Φ.tgt_arr, Arr.tgt_comp, Arr.tgt_comp, Φ.tgt_arr]
  · intro i
    change (rVertexStrict V P i).arr _ = (rVertexStrict V P i).arr _
    have he₁ : (Φ.arr x).tgt = (Φ.arr y).src := by rw [Φ.tgt_arr, Φ.src_arr, he]
    have he₂ : ((rVertexStrict W P i).arr x).tgt = ((rVertexStrict W P i).arr y).src := by
      rw [(rVertexStrict W P i).tgt_arr, (rVertexStrict W P i).src_arr, he]
    rw [hv, f_comp _ he, f_comp _ he₂, f_comp _ he₁, hv, hv]

lemma vertex_rank (X : (R W P).Ob) :
    @Sheet.Ob.rk (R V P) (rpack V P).length (Φ.ob X) =
    @Sheet.Ob.rk (R W P) (rpack W P).length X := by
  refine ((rpack V P).rho (Φ.ob X)).trans (Eq.trans ?_ ((rpack W P).rho X).symm)
  change (V.η.ob ((rVertexStrict V P (.tape 1)).ob (Φ.ob X))).rk =
    (W.η.ob ((rVertexStrict W P (.tape 1)).ob X)).rk
  rw [vertex_ob f Φ hv, f.toMap.eta_ob, f.toMap.rk]

end Vertex

section Tape

variable {V : Coh} [Coords V] {P : GoodSet} [RRegular V P]

/-- Equality with the whole object can be tested after evaluation at tape 1.
Rank is detected there and is strictly monotone on the interval of subobjects. -/
lemma full_test {X : (R V P).Ob} {U : (R V P).Cut} (h : U ≤ X.full)
    (he : (rVertexStrict V P (.tape 1)).cut U =
      (rVertexStrict V P (.tape 1)).cut X.full) : U = X.full := by
  let : (R V P).Length := (rpack V P).length
  let : (R V P).Ranked := (rpack V P).ranked
  have he' : (rVertexStrict V P (.tape 1)).ob (X.sub U) =
      (rVertexStrict V P (.tape 1)).ob (X.sub X.full) := by
    have key (D : (R V P).Cut) (hd : D ≤ X.full) :
        (rVertexStrict V P (.tape 1)).ob (X.sub D) =
          ((rVertexStrict V P (.tape 1)).ob X).sub
            ((rVertexStrict V P (.tape 1)).cut D) := by
      have hincl := @Map.StrictSub.incl _ _ _ _ _ _
        ((rack V P).sub (.tape 1)) X D
        (Map.Total.all (F := rVertexStrict V P (.tape 1)) _)
        (Map.Total.all (F := rVertexStrict V P (.tape 1)) _) hd
      have e := congrArg Arr.src hincl
      rwa [((rack V P).pt (.tape 1)).src_arr, Ob.src_incl, Ob.src_incl] at e
    rw [key U h, key X.full le_rfl, he]
  have hl : (rpack V P).length.toCharge.eval U =
      (rpack V P).length.toCharge.eval X.full := by
    have aux (D : (R V P).Cut) (hd : D ≤ X.full) :
        (rpack V P).length.toCharge.eval D =
          V.r ((rVertexStrict V P (.tape 1)).ob (X.sub D)) :=
      (Ob.rk_sub X D hd).symm.trans ((rpack V P).rho (X.sub D))
    exact (aux U h).trans ((congrArg V.r he').trans (aux X.full le_rfl).symm)
  by_contra hn
  exact (Sheet.Ranked.strict (lt_of_le_of_ne h hn)).ne hl

end Tape

section WallPush


variable {W V : Coh} [Coords W] [Coords V] {P : GoodSet} [RRegular W P] [RRegular V P]
variable (f : W.Strong V)

variable (Φ : (R W P).Map (R V P))
variable (hv : ∀ z i, (rVertexStrict V P i).arr (Φ.arr z) =
      f.c.arr ((rVertexStrict W P i).arr z))
include hv


lemma nonzero_src {X : (R W P).Ob} (hz : (Φ.ob X).full ≠ ⊥) : X.full ≠ ⊥ := by
  intro he
  apply hz
  symm
  apply full_test bot_le
  rw [fbot, ffull, vertex_ob f Φ hv, ← ffull, ← ffull, he, fbot, fbot]

lemma cover_push {X : (R W P).Ob} {u v : (R W P).Arr}
    (hu : u.tgt = X) (hv' : v.tgt = X) (h : u.im ⊔ v.im = X.full) :
    (Φ.arr u).im ⊔ (Φ.arr v).im = (Φ.ob X).full := by
  apply full_test
  · apply sup_le
    · simpa only [Φ.tgt_arr, hu] using (Φ.arr u).im_le_full
    · simpa only [Φ.tgt_arr, hv'] using (Φ.arr v).im_le_full
  · rw [fsup, fim, fim, ffull, hv, hv, vertex_ob f Φ hv,
      ← fim f.c, ← fim f.c, ← ffull f.c, ← fsup f.c, ← fim, ← fim, ← fsup, h, ffull]


variable {E : Conjectures.Bsd.SeedEcTower.Curve} {ys : Finset ℕ} {c : ℝ}
variable (q : PacketRF W P E) (r : PacketRF V P E)
variable (hX : ∀ A, r.X A = Φ.ob (q.X A)) (hd : ∀ p A, r.d p A = Φ.arr (q.d p A))
include hX hd

open PacketRFExt

lemma wall_push (h : wallIsRat q ys c) : wallIsRat r ys c := by
  have dc := Conjectures.Bsd.ClosureVmarkAxesClosed ys false
  obtain ⟨l, hcov, hr⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A p ha hp
    rw [hd, hX, hX]
    exact arr_on Φ (l.on ha hp)
  · intro A p ha hp hz
    rw [hd, hX, l.zero ha hp hz, vertex_id f Φ hv]
  · intro A p p' ha hp hp' hs
    have e := (l.on ha hp).tgt.trans (l.on (dc.step ha hp) hp').src.symm
    rw [hd, hd, hd, l.add ha hp hp' hs, vertex_comp f Φ hv e]
  · intro A p p' ha hp hp'
    have e := (l.on ha hp).tgt.trans (l.on (dc.step ha hp) hp').src.symm
    have e' := (l.on ha hp').tgt.trans (l.on (dc.step ha hp') hp).src.symm
    rw [hd, hd, hd, hd, ← vertex_comp f Φ hv e, ← vertex_comp f Φ hv e', l.comm ha hp hp']
  · intro A p p' ha hp hp' halt hn
    rw [hX] at hn
    rw [hd, hd, hX]
    apply cover_push f Φ hv (l.on (dc.step ha hp) hp').tgt
    · rw [add_right_comm A p.wt p'.wt]
      exact (l.on (dc.step ha hp') hp).tgt
    · exact hcov ha hp hp' halt (nonzero_src f Φ hv hn)
  · intro A ha
    rw [hX]
    exact (vertex_rank f Φ hv _).trans (hr ha)

end WallPush

section Basic


variable {W V : Coh} [Coords W] [Coords V] {P : GoodSet} [RRegular W P] [RRegular V P]
variable (f : W.Strong V) [f.toMap.Here]

variable (Φ : (R W P).Map (R V P))
variable (hv : ∀ z i, (rVertexStrict V P i).arr (Φ.arr z) =
      f.c.arr ((rVertexStrict W P i).arr z))
include hv

variable {E : Conjectures.Bsd.SeedEcTower.Curve} {ys : Finset ℕ} {c : ℝ}
variable (q : PacketRF W P E) (r : PacketRF V P E)
variable (hX : ∀ A, r.X A = Φ.ob (q.X A)) (hd : ∀ p A, r.d p A = Φ.arr (q.d p A))
include hX hd

lemma push_basic
    (hrf : ∀ X, rf V (Φ.ob X) = f.c.table (rf W X))
    (hc : ∀ A B w v g b, r.cut A B w v g b = f.g.cut (q.cut A B w v g b))
    (h : PacketRFExt.Basic q ys c) : PacketRFExt.Basic r ys c := by
  have hr A : PacketRFExt.rf r A = f.c.table (PacketRFExt.rf q A) := by
    unfold PacketRFExt.rf
    rw [hX, hrf]
  have hs A B w : PacketRFExt.S r A B w = f.c.ob (PacketRFExt.S q A B w) := by
    unfold PacketRFExt.S
    rw [hr]
    rfl
  have hg A B w : PacketRFExt.gS r A B w = f.g.ob (PacketRFExt.gS q A B w) := by
    unfold PacketRFExt.gS
    rw [hs, f.toMap.eta_ob]
  have hp A v : PacketRFExt.packet r A v =
      fun B w g b => f.g.cut (PacketRFExt.packet q A v B w g b) := by
    funext B w g b
    exact hc A B w v g b
  have eg i z : (rGv V P i).arr (Φ.arr z) = f.g.arr ((rGv W P i).arr z) := by
    change V.η.arr ((rVertexStrict V P i).arr (Φ.arr z)) =
      f.g.arr (W.η.arr ((rVertexStrict W P i).arr z))
    rw [hv, f.toMap.eta_arr]
  have ei p A : r.into p A = Φ.arr (q.into p A) := hd p _
  have dc := Conjectures.Bsd.ClosureVmarkAxesClosed ys false
  have hw : q.toWallRep.Typed (WallDom.rat ys) := ⟨h.wall.1.on⟩
  refine ⟨⟨⟨wall_push f Φ hv q r hX hd h.wall, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro A v ha hv' B w g b
    rw [hc, hg]
    exact push_le f.g (h.le ha hv' B w g b)
  · intro A v ha hpos hv'
    rw [hr, hp]
    exact packet_push f (is_rf (q.X A)) (h.le ha hv') (h.packet_ok ha hpos hv')
  · intro A v p ha hp' hv' B w g b
    have hon := arr_on (rGv W P (.slot B w)) (hw.on ha hp')
    have hu : q.cut A B w v g b ≤ ((rGv W P (.slot B w)).arr (q.d p A)).src.full := by
      rw [hon.src]
      exact h.le ha hv' B w g b
    rw [hd, eg, hc, hc, ← fmap f.g _ hu]
    exact map_le f.g (h.map_wall ha hp' hv' B w g b)
  · intro A v t ha hpos hv' rt ht ht' B w g
    have hon := arr_on (rGv W P (.slot B w)) (hw.into dc ha (row_step hv' rt ht))
    have hu := ((rGv W P (.slot B w)).arr (q.into ⟨v,0,t⟩ A)).im_le_full
    rw [hon.tgt] at hu
    rw [hc, ei, eg, ← fim f.g]
    exact map_disjoint f.g (h.le ha hv' B w g _) hu (h.inf ha hpos hv' rt ht ht' B w g)
  · intro A v t ha hpos hv' rt ht ht' p d hp' hd' B w g
    have hon := arr_on (rVertexStrict W P (.slot B w)) (hw.into dc ha (row_step hv' rt ht))
    have hb : W.Bundle (PacketRFExt.S q A B w) := (is_rf (q.X A)).bundle_S B w
    have hl := h.le ha hv' B w g (hmatSpan A ys v - t)
    have hu : ((W.place (some p)).redArr d
          ((rVertexStrict W P (.slot B w)).arr (q.into ⟨v,0,t⟩ A))).im ≤
        ((W.place (some p)).red d (PacketRFExt.S q A B w)).full := by
      have he := ((W.place (some p)).redArr d
          ((rVertexStrict W P (.slot B w)).arr (q.into ⟨v,0,t⟩ A))).im_le_full
      unfold Coh.Place.redArr at he
      rw [Tensor.tgt_mul, Ob.tgt_id, hon.tgt] at he
      exact he
    unfold PacketRFExt.spec
    rw [hs, hc, spec_push f hd' hb hl, ei, hv, ← red_arr_push f p hd', ← fim f.c]
    exact map_disjoint f.c ((W.extended (some p)).spec_le hd' ⟨hb,hl⟩) hu
      (h.inf_spec ha hpos hv' rt ht ht' hp' hd' B w g)
  · intro A ha hpos hdiag B w
    rw [hg]
    have hax (i : ℕ) : PacketRFExt.axes r A i B w =
        fun g b => f.g.cut (PacketRFExt.axes q A i B w g b) := by
      funext g b
      exact hc A B w _ g b
    simp_rw [hax]
    exact fam_push f.g (h.fam ha hpos hdiag B w)
  · intro A i j z ha hpos hdiag hi hj hij hz B w g g' b b' hb hb'
    rw [hc, hc, hc, ← fsup]
    exact map_le f.g (h.pair ha hpos hdiag hi hj hij hz B w g g' hb hb')
  · intro A v ha hv' B w g b rb
    change V.Reg (PacketRFExt.S r A B w) (r.cut A B w v g b)
    rw [hs, hc]
    exact reg_push f (h.reg ha hv' B w g rb)

end Basic

end Conjectures.Bsd.BasicAcross
end

theorem Conjectures.Bsd.W28BasicTransport : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} {c : ℝ} (f : W.Strong V) [f.toMap.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), (v.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v.q ys c) → ((∀ A, Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ B w g b, v.yKer B w i g b A ≤ (((v.vertical B w).push W.η).obj A).full) ∧ (∀ A, Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ r : ℚ, 0 < r → ∀ B w g b, v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full)) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ X, Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ A, v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ p A, v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ A B w x g b, v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v'.q ys c) := by
  intro T _ h W V _ _ P _ _ ys c f _ _ v H hcut
  obtain ⟨Φ, v', hrf, hvert, hV, hqX, hqd, hqcut, hAct⟩ :=
    Conjectures.Bsd.W28ActionsTransport (P := P) f v H.1 hcut
  exact ⟨Φ, v', hrf, hvert, hV, hqX, hqd, hqcut, hAct,
    Conjectures.Bsd.BasicAcross.push_basic f Φ hvert v.q v'.q hqX hqd hrf hqcut H.2⟩

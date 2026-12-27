import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Draft

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Strict/Sub
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

structure Incl (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop where
  tgt : f.tgt = X
  mono : f.Mono
  im : f.im = U
  eta : R.eta.arr f = (R.eta.ob X).incl (R.eta.cut U)
  full : U = X.full → f = X.id

variable {X : D.Ob} {U : D.Cut}

theorem exists_incl (hu : U ≤ X.full) : ∃ f, R.Incl X U f := by
  by_cases h : U = X.full
  · subst U
    refine ⟨X.id, rfl, mono_id _, im_id _, ?_, fun _ => rfl⟩
    rw [Map.arr_idT, Map.cut_fullT, StrictZero.incl_full]
  obtain ⟨d,_⟩ := R.J.exists_normal_subData
  obtain ⟨f,t,_,m,e⟩ := d.exists_incl hu
  let j := (R.eta.ob X).incl (R.eta.cut U)
  have tj : j.tgt = R.eta.ob X := tgt_incl ..
  have mj : j.Mono := mono_incl ..

  have a : (R.eta.arr f).im = j.im := by
    rw [← Map.cut_imT, e]
    exact (im_incl (R.eta.cut_le_fullT hu)).symm
  obtain ⟨k,s,i,g⟩ := R.rename_iso (X := f.src) (by rw [src_into,Map.src_arr])
    (iso_into (R.eta.mono_arrT m) mj (by rw [Map.tgt_arr,t.tgt,tj]) a)
  refine ⟨Arr.comp (f) (k.inv), t.tgt, m.comp i.inv.mono ((tgt_inv _).trans s), ?_, ?_, fun h' => (h h').elim⟩
  · rw [i.inv.epi.im_comp ((tgt_inv _).trans s), e]
  · change _ = j
    have b : Arr.comp (j) (R.eta.arr k) = R.eta.arr f := by rw [g, comp_into mj (by rw [Map.tgt_arr,t.tgt,tj]) a.le]
    have : (R.eta.arr k).tgt = j.src := by rw [g,tgt_into]
    rw [Map.arr_compT _ ((tgt_inv _).trans s), Map.arr_invT _ i, ← b, comp_assoc, (R.eta.iso_arrT i).comp_inv, comp_id this.symm]

def baseIncl (X : D.Ob) (U : D.Cut) : D.Arr :=
  (R.exists_incl (show U ⊓ X.full ≤ X.full from inf_le_right)).choose

theorem incl_base (hu : U ≤ X.full) : R.Incl X U (R.baseIncl X U) := by
  have h : R.Incl X (U ⊓ X.full) (R.baseIncl X U) := (R.exists_incl inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h

structure FinalIncl (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop
    extends R.Incl X U f where
  basic : R.Good X → f = R.baseIncl X U
  roof_eq : ¬R.Good f.src → Arr.comp (f) (R.roof f.src) =
    Arr.comp (R.roof X) (R.baseIncl (R.roof X).src ((R.roof X).comap U))

theorem exists_finalIncl [Std W] (hu : U ≤ X.full) : ∃ f, R.FinalIncl X U f := by
  let f := R.baseIncl X U
  have hf : R.Incl X U f := R.incl_base hu
  have t := hf.tgt
  have m := hf.mono
  by_cases b : R.Good f.src
  · exact ⟨f,hf,fun _ => rfl,fun nb => (nb b).elim⟩
  by_cases h : U = X.full
  · refine ⟨f,hf,fun _ => rfl,fun _ => ?_⟩
    rw [hf.full h, src_id, id_comp (R.roof_tgt X), h, comap_full (R.roof_tgt X),
      (R.incl_base le_rfl).full rfl, comp_id rfl]
  let n := R.baseIncl (R.roof X).src ((R.roof X).comap U)
  have hn : R.Incl (R.roof X).src ((R.roof X).comap U) n := R.incl_base (comap_le_full ..)
  have tn := hn.tgt
  have q : (Arr.comp (R.roof X) (n)).im = f.im := by
    rw [im_comp, hn.im, (R.roof_epi X).map_comap (by rw [R.roof_tgt]; exact hu), hf.im]

  obtain ⟨k,s,i,g,r⟩ := R.rename (i := (R.eta.ob f.src).id)
    (epi_into m (by rw [tgt_comp,R.roof_tgt,t]) q) (by
      rw [src_into,src_comp]
      exact R.sub_good (⟨rfl,tn⟩) hn.mono (R.roof_good X))
    (iso_id _) (by rw [tgt_into,src_id])
  rw [tgt_into] at s r
  refine ⟨Arr.comp (f) (k.inv), ⟨t, m.comp i.inv.mono ((tgt_inv _).trans s), ?_, ?_, fun h' => (h h').elim⟩,
    fun gx => (b (R.sub_good (⟨rfl,t⟩) m gx)).elim, fun _ => ?_⟩
  · rw [i.inv.epi.im_comp ((tgt_inv _).trans s),hf.im]
  · have hi : (R.eta.arr k).inv = (R.eta.ob f.src).id := by
      rw [g]
      exact Iso.inv_eq_of_right (iso_id _) rfl (id_comp rfl)
    rw [Map.arr_compT _ ((tgt_inv _).trans s), Map.arr_invT _ i, hi, comp_id (R.eta.src_arr _), hf.eta]
  · rw [src_comp,src_inv,← r b,comp_assoc,← comp_assoc k.inv,
      i.inv_comp,id_comp (by rw [tgt_into,s]),comp_into m (by rw [tgt_comp,R.roof_tgt,t]) q.le]

abbrev reg [Std W] : D.Reg where
  incl _ _ hu := (R.exists_finalIncl hu).choose
  incl_tgt _ _ hu := (R.exists_finalIncl hu).choose_spec.tgt
  incl_mono _ _ hu := (R.exists_finalIncl hu).choose_spec.mono
  incl_im _ _ hu := (R.exists_finalIncl hu).choose_spec.im

structure Proj (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop where
  src : f.src = X
  epi : f.Epi
  ker : f.ker = U
  eta : R.eta.arr f = (R.eta.ob X).proj (R.eta.cut U)
  bot : U = ⊥ → f = X.id
  roof_eq : ¬R.Good f.tgt → R.roof f.tgt = Arr.comp (f) (R.roof X)

theorem exists_proj [Std W] (hu : U ≤ X.full) : ∃ f, R.Proj X U f := by
  by_cases h : U = ⊥
  · subst U
    refine ⟨X.id, rfl, epi_id _, ker_id _, ?_, fun _ => rfl, fun _ => ?_⟩
    · rw [Map.arr_idT,Map.cut_bot,StrictZero.proj_bot]
    · rw [tgt_id,id_comp (R.roof_tgt X)]
  obtain ⟨d,_⟩ := R.J.exists_normal_quotData
  obtain ⟨f,t,_,e,g⟩ := d.exists_proj hu
  let p := (R.eta.ob X).proj (R.eta.cut U)
  have tp : p.src = R.eta.ob X := Ob.src_proj ..
  have a : p.ker = (R.eta.arr f).ker := by
    rw [← Map.cut_kerT,g]
    exact ker_proj (R.eta.cut_le_fullT hu)
  have ep : p.Epi := Ob.epi_proj ..

  obtain ⟨k,s,i,v,r⟩ := R.rename (p := Arr.comp (f) (R.roof X)) (e.comp (R.roof_epi X) ((R.roof_tgt X).trans t.src.symm))
    (by rw [src_comp]; exact R.roof_src X)
    (iso_outOf ep (R.eta.epi_arrT e) (by rw [tp,Map.src_arr,t.src]) a) (by rw [src_outOf,tgt_comp,Map.tgt_arr])
  rw [tgt_comp] at s r
  refine ⟨Arr.comp (k) (f), t.src, i.epi.comp e s.symm, ?_, ?_, fun h' => (h h').elim, ?_⟩
  · rw [i.mono.ker_comp s.symm,g]
  · rw [Map.arr_compT _ s.symm,v,outOf_comp (R.eta.epi_arrT e) (by rw [tp,Map.src_arr,t.src]) a.ge]
  · rw [tgt_comp, comp_assoc]
    exact fun nb => (r ((R.good_iso (⟨s,rfl⟩) i).not.mpr nb)).symm

abbrev ab [Std W] : D.Ab where
  toReg := R.reg
  proj _ _ hu := (R.exists_proj hu).choose
  proj_src _ _ hu := (R.exists_proj hu).choose_spec.src
  proj_epi _ _ hu := (R.exists_proj hu).choose_spec.epi
  proj_ker _ _ hu := (R.exists_proj hu).choose_spec.ker

variable [Std W]

theorem incl (hu : U ≤ X.full) : let := R.ab; R.FinalIncl X U (X.incl U) := by
  let := R.ab
  have h : R.FinalIncl X (U ⊓ X.full) (X.incl U) :=
    (R.exists_finalIncl inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h

theorem proj (hu : U ≤ X.full) : let := R.ab; R.Proj X U (X.proj U) := by
  let := R.ab
  have h : R.Proj X (U ⊓ X.full) (X.proj U) :=
    (R.exists_proj inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h

theorem strictZero : let := R.ab; D.StrictZero := by
  let := R.ab
  exact ⟨fun _ => R.eq_zero, fun _ => (R.incl le_rfl).full rfl,
    fun _ => (R.proj bot_le).bot rfl⟩

theorem strictSub : let := R.ab; R.eta.StrictSub := by
  let := R.ab
  exact ⟨fun _ _ _ _ hu => (R.incl hu).eta⟩

theorem strictQuot : let := R.ab; R.eta.StrictQuot := by
  let := R.ab
  exact ⟨fun _ _ _ _ hu => (R.proj hu).eta⟩

theorem roof_sub (hu : U ≤ X.full) :
    letI := R.ab
    ¬R.Good (X.sub U) →
    Arr.comp (X.incl U) (R.roof (X.sub U)) = Arr.comp (R.roof X) ((R.roof X).src.incl ((R.roof X).comap U)) := by
  let := R.ab
  intro h
  rw [(R.incl (comap_le_full ..)).basic (R.roof_good X)]
  exact (R.incl hu).roof_eq h

theorem roof_quot (hu : U ≤ X.full) :
    letI := R.ab
    ¬R.Good (X.quot U) → R.roof (X.quot U) = Arr.comp (X.proj U) (R.roof X) :=
  (R.proj hu).roof_eq

end Draft
end Conjectures.Bsd.SeedC03.Coh.SF
end

-- C03/Strict/Tag
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

variable [Std W]

theorem exists_entry (X : D.Ob) (r : ℝ) :
    ∃ f : D.Arr, f.src = X ∧ f.Iso ∧
      R.eta.arr f = (R.eta.ob X).enter r ∧
      ∀ g : D.Arr, g.src = (R.roof X).src → g.Iso →
        R.eta.arr g = (R.eta.ob (R.roof X).src).enter r →
        (R.roof f.tgt).src = g.tgt ∧ Arr.comp (R.roof f.tgt) (g) = Arr.comp (f) (R.roof X) := by
  obtain ⟨k,t,i,e⟩ := R.rename_iso (X := (R.roof X).src) (src_enter ..)
    (iso_enter (R.eta.ob (R.roof X).src) r)
  obtain ⟨f,s,j,v,q⟩ := R.rename (p := Arr.comp (R.roof X) (k.inv)) ((R.roof_epi X).comp i.inv.epi ((tgt_inv _).trans t))
    (by
      rw [src_comp, src_inv]
      exact (R.good_iso (⟨t,rfl⟩) i).mp (R.roof_good X))
    (iso_enter (R.eta.ob X) r) (by rw [src_enter,tgt_comp,R.roof_tgt])
  rw [tgt_comp,R.roof_tgt] at s q
  refine ⟨f,s,j,v, fun g sg ig vg => ?_⟩

  by_cases b : R.Good X
  · rw [R.roof_id b,src_id] at sg vg
    have : f = g := R.good_unique (s.trans sg.symm) j ig (v.trans vg.symm) (by rwa [s])
    subst g
    rw [R.roof_id b,R.roof_id ((R.good_iso (⟨s,rfl⟩) j).mp b),src_id,id_comp rfl,comp_id s]
    exact ⟨rfl,rfl⟩
  · have : g = k := R.good_unique (sg.trans t.symm) ig i (vg.trans e.symm)
      (by rw [sg]; exact R.roof_good X)
    rw [this,← q b,src_comp,src_comp,src_inv,comp_assoc,comp_assoc,i.inv_comp,comp_id t.symm]
    exact ⟨rfl,rfl⟩

def entry (X : D.Ob) (r : ℝ) : D.Arr := (R.exists_entry X r).choose

variable (X Y : D.Ob)

theorem eta_entry (r : ℝ) :
    R.eta.arr (R.entry X r) = (R.eta.ob X).enter r :=
  (R.exists_entry X r).choose_spec.2.2.1

theorem eta_tgt_entry (r : ℝ) :
    R.eta.ob (R.entry X r).tgt = (R.eta.ob X).tag r := by
  rw [← Map.tgt_arr,R.eta_entry,tgt_enter]

theorem roof_entry (r : ℝ) :
    (R.roof (R.entry X r).tgt).src = (R.entry (R.roof X).src r).tgt ∧
    Arr.comp (R.roof (R.entry X r).tgt) (R.entry (R.roof X).src r) = Arr.comp (R.entry X r) (R.roof X) := by
  have h := (R.exists_entry (R.roof X).src r).choose_spec
  exact (R.exists_entry X r).choose_spec.2.2.2 _ h.1 h.2.1 h.2.2.1

omit [Std W] in
theorem apart_aux (h : (R.eta.ob X).Apart (R.eta.ob Y))
    (q : ¬R.Good (X * Y) → Arr.comp (X.swap Y) (R.roof (X * Y)) = R.roof (Y * X)) :
    X.Apart Y := by
  rw [Apart, ← src_swap]
  apply R.compare (iso_swap ..)
  · rw [Map.arr_swapT,h.swap,src_swap,Map.ob_mulT]
  · rw [src_swap,tgt_swap]
    exact q

theorem apart (h : (R.eta.ob X).Apart (R.eta.ob Y))
    (k : (R.eta.ob (R.roof X).src).Apart (R.eta.ob (R.roof Y).src)) :
    X.Apart Y := by
  apply R.apart_aux X Y h
  intro nb
  have nb' := (R.good_iso (swap_on ..) (iso_swap ..)).not.mp nb
  have a := R.apart_aux _ _ k (fun n =>
    (n (R.good_mul (R.roof_good X) (R.roof_good Y))).elim)
  rw [R.roof_mul nb,R.roof_mul nb', swap_nat_of_tgt (R.roof_tgt _) (R.roof_tgt _),a.swap,a.eq,comp_id (by rw [src_mul])]

abbrev tag : D.Tag where
  tagged X r := (R.entry X r).tgt
  enter := R.entry
  enter_on X r := ⟨(R.exists_entry X r).choose_spec.1,rfl⟩
  enter_iso X r := (R.exists_entry X r).choose_spec.2.1
  apart X Y r s h := by
    apply R.apart
    · rw [eta_tgt_entry,eta_tgt_entry]
      exact tag_apart _ _ h
    · rw [(R.roof_entry ..).1,(R.roof_entry ..).1,eta_tgt_entry,eta_tgt_entry]
      exact tag_apart _ _ h

theorem strictTag : let := R.tag; R.eta.StrictTag := by
  let := R.tag
  exact ⟨fun X r _ => R.eta_entry X r⟩

end Draft
end Conjectures.Bsd.SeedC03.Coh.SF
end

end

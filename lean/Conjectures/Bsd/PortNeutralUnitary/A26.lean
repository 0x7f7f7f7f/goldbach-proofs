import Conjectures.Bsd.PortNeutralUnitary.A25

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Strict.Sub.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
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
    refine ⟨X.id, by exact tgt_id X, by exact Iso.mono (iso_id X), im_id _, ?_, fun _ => rfl⟩
    (focus (rewrite [Map.arr_id, Map.cut_full, StrictZero.incl_full]; rotate_left; exact Map.dom_all R.eta X; exact Map.dom_all R.eta X; try with_reducible rfl))
  obtain ⟨d,_⟩ := R.J.exists_normal_subData
  obtain ⟨f,t,_,m,e⟩ := d.exists_incl hu
  let j := (R.eta.ob X).incl (R.eta.cut U)
  have tj : j.tgt = R.eta.ob X := tgt_incl ..
  have mj : j.Mono := mono_incl ..
  have a : (R.eta.arr f).im = j.im := by
    (focus (rewrite [← Map.cut_im, e]; rotate_left; exact Map.dom_all R.eta f.src; exact Map.dom_all R.eta f.tgt; try with_reducible rfl))
    exact (im_incl (by exact Map.cut_le_full R.eta (Map.dom_all R.eta X) hu)).symm
  obtain ⟨k,s,i,g⟩ := R.rename_iso (X := f.src) (by exact Eq.trans (Eq.trans (src_into (R.eta.arr f) j) (Eq.trans (R.eta.src_arr f) (congrArg (fun x => R.eta.5 x) (on_iff.mp t).left))) (Eq.symm (congrArg (fun x => R.eta.5 x) (on_iff.mp t).left)))
    (iso_into (by exact Map.mono_arr R.eta m (Map.dom_all R.eta f.src) (Map.dom_all R.eta f.tgt)) mj (by exact Eq.trans (Eq.trans (R.eta.tgt_arr f) (congrArg (fun x => R.eta.5 x) (on_iff.mp t).right)) (Eq.symm (tgt_incl (R.eta.ob X) (R.eta.cut U)))) a)
  refine ⟨(Sheet.Arr.comp f k.inv), by exact Eq.trans (tgt_comp f k.inv) (on_iff.mp t).right, by exact Mono.comp m (Iso.mono (Iso.inv i)) (Eq.trans (Eq.trans (tgt_inv k) (Eq.trans s (on_iff.mp t).left)) (Eq.symm (on_iff.mp t).left)), ?_, ?_, fun h' => (h h').elim⟩
  · (focus (rewrite [i.inv.epi.im_comp, e]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv k) (Eq.trans s (on_iff.mp t).left)) (Eq.symm (on_iff.mp t).left); try with_reducible rfl))
  · change _ = j
    have b : (Sheet.Arr.comp j (R.eta.arr k)) = R.eta.arr f := by (focus (rewrite [g, comp_into mj _ a.le]; rotate_left; exact Eq.trans (Eq.trans (R.eta.tgt_arr f) (congrArg (fun x => R.eta.5 x) (on_iff.mp t).right)) (Eq.symm (tgt_incl (R.eta.ob X) (R.eta.cut U))); try with_reducible rfl))
    have : (R.eta.arr k).tgt = j.src := by rw [g,tgt_into]
    (focus (rewrite [Map.arr_comp, Map.arr_inv, ← b, comp_assoc, Iso.comp_inv, comp_id]; rotate_left; exact Eq.trans (src_incl (R.eta.ob X) (R.eta.cut U)) (Eq.symm (Eq.trans this (src_incl (R.eta.ob X) (R.eta.cut U)))); exact Map.iso_arr R.eta i (Map.dom_all R.eta k.src); exact i; exact Map.dom_all R.eta k.src; exact Eq.trans (Eq.trans (tgt_inv k) (Eq.trans s (on_iff.mp t).left)) (Eq.symm (on_iff.mp t).left); exact Map.dom_all R.eta k.inv.src; exact Map.dom_all R.eta k.inv.tgt; exact Map.dom_all R.eta f.tgt; try with_reducible rfl))

def baseIncl (X : D.Ob) (U : D.Cut) : D.Arr :=
  (R.exists_incl (show U ⊓ X.full ≤ X.full from inf_le_right)).choose

theorem incl_base (hu : U ≤ X.full) : R.Incl X U (R.baseIncl X U) := by
  have h : R.Incl X (U ⊓ X.full) (R.baseIncl X U) := (R.exists_incl inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h

structure FinalIncl (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop
    extends R.Incl X U f where
  basic : R.Good X → f = R.baseIncl X U
  roof_eq : ¬R.Good f.src → (Sheet.Arr.comp f (R.roof f.src)) =
    (Sheet.Arr.comp (R.roof X) (R.baseIncl (R.roof X).src ((R.roof X).comap U)))

theorem exists_finalIncl [Std W] (hu : U ≤ X.full) : ∃ f, R.FinalIncl X U f := by
  let f := R.baseIncl X U
  have hf : R.Incl X U f := R.incl_base hu
  have t := hf.tgt
  have m := hf.mono
  by_cases b : R.Good f.src
  · exact ⟨f,hf,fun _ => rfl,fun nb => (nb b).elim⟩
  by_cases h : U = X.full
  · refine ⟨f,hf,fun _ => rfl,fun _ => ?_⟩
    (focus (rewrite [hf.full h, src_id, id_comp, h, comap_full,
      (R.incl_base le_rfl).full rfl, comp_id]; rotate_left; exact Eq.refl (R.roof X).src; exact R.roof_tgt X; exact R.roof_tgt X; try with_reducible rfl))
  let n := R.baseIncl (R.roof X).src ((R.roof X).comap U)
  have hn : R.Incl (R.roof X).src ((R.roof X).comap U) n := R.incl_base (by exact comap_le_full (R.roof X) U)
  have tn := hn.tgt
  have q : ((Sheet.Arr.comp (R.roof X) n)).im = f.im := by
    (focus (rewrite [im_comp, hn.im, (R.roof_epi X).map_comap, hf.im]; rotate_left; exact le_trans hu (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (R.roof_tgt X)) (le_refl X.full)); try with_reducible rfl))
  obtain ⟨k,s,i,g,r⟩ := R.rename (i := (R.eta.ob f.src).id)
    (epi_into m (by exact Eq.trans (Eq.trans (tgt_comp (R.roof X) n) (R.roof_tgt X)) (Eq.symm t)) q) (by
      rw [src_into,src_comp]
      exact R.sub_good (by exact on_iff.mpr ⟨Eq.refl n.src, tn⟩) hn.mono (R.roof_good X))
    (by exact iso_id (R.eta.ob f.src)) (by exact Eq.trans (src_id (R.eta.ob f.src)) (Eq.symm (congrArg (fun x => R.eta.5 x) (tgt_into ((R.roof X).comp n) f))))
  rw [tgt_into] at s r
  refine ⟨(Sheet.Arr.comp f k.inv), ⟨by exact Eq.trans (tgt_comp f k.inv) t, by exact Mono.comp m (Iso.mono (Iso.inv i)) (Eq.trans (tgt_inv k) s), ?_, ?_, fun h' => (h h').elim⟩,
    fun gx => (b (R.sub_good (by exact on_iff.mpr ⟨Eq.refl f.src, t⟩) m gx)).elim, fun _ => ?_⟩
  · (focus (rewrite [i.inv.epi.im_comp,hf.im]; rotate_left; exact Eq.trans (tgt_inv k) s; try with_reducible rfl))
  · have hi : (R.eta.arr k).inv = (R.eta.ob f.src).id := by
      rw [g]
      exact Iso.inv_eq_of_right (by exact iso_id (R.eta.ob f.src)) (by exact Eq.trans (tgt_id (R.eta.ob f.src)) (Eq.symm (src_id (R.eta.ob f.src)))) (by simp)
    (focus (rewrite [Map.arr_comp, Map.arr_inv, hi, comp_id, hf.eta]; rotate_left; exact R.eta.src_arr f; exact i; exact Map.dom_all R.eta k.src; exact Eq.trans (tgt_inv k) s; exact Map.dom_all R.eta k.inv.src; exact Map.dom_all R.eta k.inv.tgt; exact Map.dom_all R.eta f.tgt; try with_reducible rfl))
  · (focus (rewrite [src_comp,src_inv,← r b,comp_assoc,← comp_assoc k.inv,
      i.inv_comp,id_comp,comp_into m _ q.le]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp (R.roof X) n) (R.roof_tgt X)) (Eq.symm t); exact Eq.trans (tgt_into ((R.roof X).comp n) f) (Eq.symm s); try with_reducible rfl))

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
  roof_eq : ¬R.Good f.tgt → R.roof f.tgt = (Sheet.Arr.comp f (R.roof X))

theorem exists_proj [Std W] (hu : U ≤ X.full) : ∃ f, R.Proj X U f := by
  by_cases h : U = ⊥
  · subst U
    refine ⟨X.id, by exact src_id X, by exact Iso.epi (iso_id X), ker_id _, ?_, fun _ => rfl, fun _ => ?_⟩
    · (focus (rewrite [Map.arr_id,Map.cut_bot,StrictZero.proj_bot]; rotate_left; exact Map.dom_all R.eta X; try with_reducible rfl))
    · (focus (rewrite [tgt_id,id_comp]; rotate_left; exact R.roof_tgt X; try with_reducible rfl))
  obtain ⟨d,_⟩ := R.J.exists_normal_quotData
  obtain ⟨f,t,_,e,g⟩ := d.exists_proj hu
  let p := (R.eta.ob X).proj (R.eta.cut U)
  have tp : p.src = R.eta.ob X := Ob.src_proj ..
  have a : p.ker = (R.eta.arr f).ker := by
    (focus (rewrite [← Map.cut_ker,g]; rotate_left; exact Map.dom_all R.eta f.src; exact Map.dom_all R.eta f.tgt; try with_reducible rfl))
    exact ker_proj (by exact Map.cut_le_full R.eta (Map.dom_all R.eta X) hu)
  have ep : p.Epi := Ob.epi_proj ..
  obtain ⟨k,s,i,v,r⟩ := R.rename (p := (Sheet.Arr.comp f (R.roof X))) (by exact Epi.comp e (R.roof_epi X) (Eq.trans (R.roof_tgt X) (Eq.symm (on_iff.mp t).left)))
    (by rw [src_comp]; exact R.roof_src X)
    (iso_outOf ep (by exact Map.epi_arr R.eta e (Map.dom_all R.eta f.src) (Map.dom_all R.eta f.tgt)) (by exact Eq.trans (Ob.src_proj (R.eta.ob X) (R.eta.cut U)) (Eq.symm (Eq.trans (R.eta.src_arr f) (congrArg (fun x => R.eta.5 x) (on_iff.mp t).left)))) a) (by exact Eq.trans (Eq.trans (src_outOf p (R.eta.arr f)) (Eq.trans (R.eta.tgt_arr f) (congrArg (fun x => R.eta.5 x) (on_iff.mp t).right))) (Eq.symm (congrArg (fun x => R.eta.5 x) (Eq.trans (tgt_comp f (R.roof X)) (on_iff.mp t).right))))
  rw [tgt_comp] at s r
  refine ⟨(Sheet.Arr.comp k f), by exact Eq.trans (src_comp k f) (on_iff.mp t).left, by exact Epi.comp (Iso.epi i) e (Eq.trans (on_iff.mp t).right (Eq.symm (Eq.trans s (on_iff.mp t).right))), ?_, ?_, fun h' => (h h').elim, ?_⟩
  · (focus (rewrite [i.mono.ker_comp,g]; rotate_left; exact Eq.trans (on_iff.mp t).right (Eq.symm (Eq.trans s (on_iff.mp t).right)); try with_reducible rfl))
  · (focus (rewrite [Map.arr_comp,v,outOf_comp _ _ a.ge]; rotate_left; exact Map.epi_arr R.eta e (Map.dom_all R.eta f.src) (Map.dom_all R.eta f.tgt); exact Eq.trans (Ob.src_proj (R.eta.ob X) (R.eta.cut U)) (Eq.symm (Eq.trans (R.eta.src_arr f) (congrArg (fun x => R.eta.5 x) (on_iff.mp t).left))); exact Eq.trans (on_iff.mp t).right (Eq.symm (Eq.trans s (on_iff.mp t).right)); exact Map.dom_all R.eta f.src; exact Map.dom_all R.eta f.tgt; exact Map.dom_all R.eta k.tgt; try with_reducible rfl))
  · rw [tgt_comp, comp_assoc]
    exact fun nb => (r ((R.good_iso (by exact on_iff.mpr ⟨Eq.trans (Eq.trans s (on_iff.mp t).right) (Eq.symm (on_iff.mp t).right), Eq.refl k.tgt⟩) i).not.mpr nb)).symm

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
    (Sheet.Arr.comp (X.incl U) (R.roof (X.sub U))) = (Sheet.Arr.comp (R.roof X) ((R.roof X).src.incl ((R.roof X).comap U))) := by
  let := R.ab
  intro h
  (focus (rewrite [(R.incl _).basic (R.roof_good X)]; rotate_left; exact comap_le_full (R.roof X) U; try with_reducible rfl))
  exact (R.incl hu).roof_eq h

theorem roof_quot (hu : U ≤ X.full) :
    letI := R.ab
    ¬R.Good (X.quot U) → R.roof (X.quot U) = (Sheet.Arr.comp (X.proj U) (R.roof X)) :=
  (R.proj hu).roof_eq
end Draft
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Tag.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)
variable [Std W]

theorem exists_entry (X : D.Ob) (r : ℝ) :
    ∃ f : D.Arr, f.src = X ∧ f.Iso ∧
      R.eta.arr f = (R.eta.ob X).enter r ∧
      ∀ g : D.Arr, g.src = (R.roof X).src → g.Iso →
        R.eta.arr g = (R.eta.ob (R.roof X).src).enter r →
        (R.roof f.tgt).src = g.tgt ∧ (Sheet.Arr.comp (R.roof f.tgt) g) = (Sheet.Arr.comp f (R.roof X)) := by
  obtain ⟨k,t,i,e⟩ := R.rename_iso (X := (R.roof X).src) (by exact src_enter (R.eta.ob (R.roof X).src) r)
    (iso_enter (R.eta.ob (R.roof X).src) r)
  obtain ⟨f,s,j,v,q⟩ := R.rename (p := (Sheet.Arr.comp (R.roof X) k.inv)) (by exact Epi.comp (R.roof_epi X) (Iso.epi (Iso.inv i)) (Eq.trans (tgt_inv k) t))
    (by
      rw [src_comp, src_inv]
      exact (R.good_iso (by exact on_iff.mpr ⟨t, Eq.refl k.tgt⟩) i).mp (R.roof_good X))
    (iso_enter (R.eta.ob X) r) (by exact Eq.trans (src_enter (R.eta.ob X) r) (Eq.symm (congrArg (fun x => R.eta.5 x) (Eq.trans (tgt_comp (R.roof X) k.inv) (R.roof_tgt X)))))
  rw [tgt_comp,R.roof_tgt] at s q
  refine ⟨f,s,j,v, fun g sg ig vg => ?_⟩
  by_cases b : R.Good X
  · rw [R.roof_id b,src_id] at sg vg
    have : f = g := R.good_unique (by exact Eq.trans s (Eq.symm sg)) j ig (v.trans vg.symm) (by rwa [s])
    subst g
    (focus (rewrite [R.roof_id b,R.roof_id ((R.good_iso (by exact on_iff.mpr ⟨sg, Eq.refl f.tgt⟩) j).mp b),src_id,id_comp,comp_id]; rotate_left; exact sg; exact Eq.refl f.tgt; try with_reducible rfl))
    exact ⟨rfl,rfl⟩
  · have : g = k := R.good_unique (by exact Eq.trans sg (Eq.symm t)) ig i (vg.trans e.symm)
      (by rw [sg]; exact R.roof_good X)
    (focus (rewrite [this,← q b,src_comp,src_comp,src_inv,comp_assoc,comp_assoc,i.inv_comp,comp_id]; rotate_left; exact Eq.symm t; try with_reducible rfl))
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
    (Sheet.Arr.comp (R.roof (R.entry X r).tgt) (R.entry (R.roof X).src r)) = (Sheet.Arr.comp (R.entry X r) (R.roof X)) := by
  have h := (R.exists_entry (R.roof X).src r).choose_spec
  exact (R.exists_entry X r).choose_spec.2.2.2 _ h.1 h.2.1 h.2.2.1

omit [Std W] in
theorem apart_aux (h : (R.eta.ob X).Apart (R.eta.ob Y))
    (q : ¬R.Good (X * Y) → (Sheet.Arr.comp (X.swap Y) (R.roof (X * Y))) = R.roof (Y * X)) :
    X.Apart Y := by
  rw [Apart, ← src_swap]
  apply R.compare (by exact iso_swap X Y)
  · (focus (rewrite [Map.arr_swap,h.swap,src_swap,Map.ob_mul]; rotate_left; exact Map.dom_all R.eta X; exact Map.dom_all R.eta Y; exact Map.dom_all R.eta X; exact Map.dom_all R.eta Y; try with_reducible rfl))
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
  (focus (rewrite [R.roof_mul nb,R.roof_mul nb', swap_nat_of_tgt,a.swap,a.eq,comp_id]; rotate_left; exact src_mul (R.roof Y) (R.roof X); exact R.roof_tgt X; exact R.roof_tgt Y; try with_reducible rfl))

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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- Cat.LocLen.SES.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.LocLen
open Conjectures.Bsd.SeedC03.Sheet.Charge
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut
variable {C : Sheet} [C.Ab]

structure AdditiveOn (P : C.Ob → Prop) (d : C.Ob → ℝ) : Prop where
  zero : P 0
  plus (X Y) : P X → P Y → P ((Sheet.HasPlus.plus X Y))
  sub (f : C.Arr) : f.Mono → P f.tgt → P f.src
  quot (f : C.Arr) : f.Epi → P f.src → P f.tgt
  add (f g : C.Arr) : ShortExact f g → P g.src →
    d f.src + d g.tgt = d g.src
namespace AdditiveOn
variable {P : C.Ob → Prop} {d : C.Ob → ℝ} (h : AdditiveOn P d)
variable {X Y : C.Ob} {U V : C.Cut}

def On (P : C.Ob → Prop) (U : C.Cut) : Prop :=
  ∀ X : C.Ob, P (X.sub U)

def eval (d : C.Ob → ℝ) (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, d (X.sub U)
include h

lemma subObj {X} (U : C.Cut) (hx : P X) : P (X.sub U) := by
  simpa using h.sub _ (mono_incl X U) (by simpa)

lemma sub_le (hu : U ≤ V) (hv : P (X.sub V)) : P (X.sub U) := by
  simpa using h.sub _
    (X.mono_id.subMap (show X.id.map U ≤ V by
      rw [map_id]
      exact inf_le_left.trans hu))
    (by simpa)

lemma sub_map (f : C.Arr) (hu : P (f.src.sub U)) : P (f.tgt.sub (f.map U)) := by
  simpa using h.quot _ (epi_subMap (f := f) (U := U) rfl) (by simpa)

lemma on_bot : On P ⊥ := by
  intro X
  simpa using h.sub_map ((0 : C.Ob).zero X) (h.subObj ⊥ h.zero)

lemma on_single (hu : U ≤ X.full) : On P U ↔ P (X.sub U) := by
  refine ⟨fun h => h X, fun hx Y => ?_⟩
  by_cases he : X = Y
  · exact he ▸ hx
  rw [← Y.sub_inf, inf_full_ne hu he]
  exact h.on_bot _

lemma on_full : On P X.full ↔ P X := by
  rw [h.on_single le_rfl]
  exact ⟨fun hx => by simpa using h.quot _ X.iso_incl_full.epi hx, h.subObj _⟩

lemma on_map (f : C.Arr) (hu : On P U) : On P (f.map U) :=
  (h.on_single (map_le_full ..)).mpr (h.sub_map f (hu _))

lemma on_comap (f : C.Arr) (hf : f.Mono) (hu : On P U) : On P (f.comap U) := by
  rw [h.on_single (comap_le_full ..)]
  simpa using h.sub _
    (hf.subMap (show f.map (f.comap U) ≤ U from map_le_iff_inf_le_comap.mpr inf_le_left))
    (by simpa using hu f.tgt)

lemma sub_sup (hu : P (X.sub U)) (hv : P (X.sub V)) : P (X.sub (U ⊔ V)) := by
  let f := (X.incl U).copair (X.incl V)
  have a : On P f.src.full := h.on_full.mpr (h.plus _ _ hu hv)
  have e : f.map f.src.full = (U ⊔ V) ⊓ X.full := by
    change f.im = _
    simp [f, im_copair, im_incl_inf, sup_inf_full_distrib]
  simpa [e] using h.on_map f a X

lemma d_map (f : C.Arr) (hu : P (f.src.sub U)) :
    d (f.src.sub (U ⊓ f.ker)) + d (f.tgt.sub (f.map U)) = d (f.src.sub U) := by
  have le : f.src.id.map (U ⊓ f.ker) ≤ U := by
    rw [map_id]
    exact inf_le_left.trans inf_le_left
  have ses : ShortExact (f.src.id.subMap (U ⊓ f.ker) U) (f.subMap U (f.map U)) := by
    refine ⟨⟨by simp, ?_⟩, f.src.mono_id.subMap le, epi_subMap rfl⟩
    rw [im_subMap le, ker_subMap le_rfl, map_id]
    rw [inf_right_comm, ← im_incl_inf, comap_inf, tgt_id, comap_im]
    exact inf_of_le_right (comap_le_full ..)
  simpa using h.add _ _ ses (by simpa)

lemma d_bot (X : C.Ob) : d (X.sub ⊥) = 0 := by
  simpa using h.d_map X.id (h.on_bot _)

lemma d_proj (hu : P (X.sub U)) (V : C.Cut) :
    d (X.sub (U ⊓ V)) + d ((X.quot V).sub ((X.proj V).map U)) = d (X.sub U) := by
  simpa [ker_proj_inf, ← inf_assoc] using
    h.d_map (X.proj V) (U := U) (by simpa)

lemma d_val (hu : P (X.sub U)) (hv : P (X.sub V)) :
    d (X.sub (U ⊓ V)) + d (X.sub (U ⊔ V)) = d (X.sub U) + d (X.sub V) := by
  rw [← h.d_proj (h.sub_sup hu hv) V, ← h.d_proj hu V]
  rw [inf_of_le_right (show V ≤ U ⊔ V from le_sup_right), map_sup, map_proj_selfP, sup_bot_eq]
  rw [add_comm (d (X.sub V)), add_assoc]

lemma d_mono (hn : ∀ X, P X → 0 ≤ d X)
    (hv : P (X.sub V)) (hu : U ≤ V) : d (X.sub U) ≤ d (X.sub V) := by
  rw [← h.d_proj hv U, inf_of_le_right hu]
  refine le_add_of_nonneg_right (hn _ ?_)
  simpa using h.sub_map (X.proj U) (U := V) (by simpa)

omit [C.Ab] in
lemma d_zero : d 0 = 0 := by
  have s : ShortExact (0 : C.Ob).id (0 : C.Ob).id :=
    ⟨⟨rfl, by simp⟩, mono_id _, epi_id _⟩
  simpa using h.add _ _ s h.zero

omit [C.Ab] in
lemma d_iso (f : C.Arr) (hf : f.Iso) (hx : P f.tgt) :
    d f.src = d f.tgt := by
  have s : ShortExact f (f.tgt.zero 0) :=
    ⟨⟨rfl, by simpa using hf.epi.im⟩, hf.mono, by simp [Epi]⟩
  simpa [h.d_zero] using h.add _ _ s hx

lemma eval_eq_sum {s : Finset C.Ob} (hs : U.support ⊆ s) :
    eval d U = ∑ X ∈ s, d (X.sub U) :=
  Finset.sum_subset hs fun X _ hX => by
    rw [← X.sub_inf, not_mem_support.mp hX, h.d_bot]

lemma eval_single (hu : U ≤ X.full) : eval d U = d (X.sub U) := by
  rw [h.eval_eq_sum (support_singleton hu), Finset.sum_singleton]

lemma eval_full (hx : P X) : eval d X.full = d X := by
  rw [h.eval_single le_rfl]
  simpa using h.d_iso _ X.iso_incl_full (by simpa)

omit h in
lemma eval_zero : eval d ⊥ = 0 := by simp [eval]

lemma eval_mono (hn : ∀ X, P X → 0 ≤ d X) (hv : On P V) (hu : U ≤ V) :
    eval d U ≤ eval d V := by
  rw [h.eval_eq_sum (support_mono hu)]
  exact Finset.sum_le_sum fun X _ => h.d_mono hn (hv X) hu

lemma eval_val (hu : On P U) (hv : On P V) :
    eval d (U ⊓ V) + eval d (U ⊔ V) = eval d U + eval d V := by
  have hl : U ≤ U ⊔ V := le_sup_left
  have hr : V ≤ U ⊔ V := le_sup_right
  rw [h.eval_eq_sum (support_mono hl), h.eval_eq_sum (support_mono hr),
    h.eval_eq_sum (support_mono (inf_le_left.trans hl)), eval,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => h.d_val (hu X) (hv X)

lemma eval_map (f : C.Arr) (hu : On P U) (hu' : U ≤ f.src.full) :
    eval d (f.map U) + eval d (U ⊓ f.ker) = eval d U := by
  rw [h.eval_single hu', h.eval_single (inf_le_left.trans hu'),
    h.eval_single (map_le_full ..), add_comm]
  exact h.d_map f (hu _)
end AdditiveOn
namespace LocLen
variable (P : C.Ob → Prop) (d : C.Ob → ℝ)
variable (h : AdditiveOn P d) (hn : ∀ X, P X → 0 ≤ d X)

include h hn in
def ofSES : C.LocLen where
  eval := AdditiveOn.eval d
  Local := AdditiveOn.On P
  local_bot := h.on_bot
  local_mono hv hu X := h.sub_le hu (hv X)
  local_sup hu hv X := h.sub_sup (hu X) (hv X)
  local_map f _ := h.on_map f
  local_comap f _ := h.on_comap f
  zero := AdditiveOn.eval_zero
  mono := h.eval_mono hn
  val := h.eval_val
  map f _ := h.eval_map f
variable {P d} {X : C.Ob} {U : C.Cut}

lemma ofSES_local_iff :
    (ofSES P d h hn).Local U ↔ ∀ X : C.Ob, P (X.sub U) := .rfl

lemma ofSES_local (hu : U ≤ X.full) :
    (ofSES P d h hn).Local U ↔ P (X.sub U) := h.on_single hu

@[simp] lemma ofSES_local_full :
    (ofSES P d h hn).Local X.full ↔ P X := h.on_full

lemma ofSES_eval (hu : U ≤ X.full) :
    ofSES P d h hn U = d (X.sub U) := h.eval_single hu

@[simp] lemma ofSES_obj (hx : P X) :
    (ofSES P d h hn).obj X = d X := h.eval_full hx

lemma ofSES_eval_eq (U : C.Cut) :
    ofSES P d h hn U = AdditiveOn.eval d U := rfl
end LocLen
namespace Charge
variable (d : C.Ob → ℝ)
variable (h : ∀ f g : C.Arr, ShortExact f g → d f.src + d g.tgt = d g.src)

omit [C.Ab] in
include h in
lemma globalAdditiveOn : AdditiveOn (fun _ => True) d where
  zero := trivial
  plus _ _ _ _ := trivial
  sub _ _ _ := trivial
  quot _ _ _ := trivial
  add f g s _ := h f g s

def ofSES : C.Charge where
  eval := AdditiveOn.eval d
  zero := AdditiveOn.eval_zero
  val _ _ := (globalAdditiveOn d h).eval_val (fun _ => trivial) (fun _ => trivial)
  map f _ := (globalAdditiveOn d h).eval_map f (fun _ => trivial)

lemma ofSES_eval {U : C.Cut} {X : C.Ob} (hu : U ≤ X.full) :
    ofSES d h U = d (X.sub U) := (globalAdditiveOn d h).eval_single hu

@[simp] lemma ofSES_obj (X : C.Ob) : (ofSES d h).obj X = d X :=
  (globalAdditiveOn d h).eval_full trivial

lemma ofSES_mono (hn : ∀ X, 0 ≤ d X) : Monotone (ofSES d h).eval := fun _ _ =>
  (globalAdditiveOn d h).eval_mono (fun X _ => hn X) (fun _ => trivial)
end Charge
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Strict.Transport.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
variable [D.Ab]

def charge : D.Charge :=
  Charge.ofSES (W.d ∘ R.J.ob) fun f g h => by
    have e := W.d_shortExact (R.J.shortExact_arrT h)
    rw [Map.tgt_arr,Map.src_arr,Map.tgt_arr,h.mid] at e
    exact e.symm

theorem charge_obj (X) : R.charge.obj X = W.d (R.J.ob X) :=
  Charge.ofSES_obj ..

omit [D.Ab] in
theorem rank (X) : (R.eta.ob X).rk = W.r (R.J.ob X) := by
  have t := R.bridge.on X
  have h := (R.bridge_iso X (by exact (Map.comp_dom W.η R.J X).mpr ⟨Map.dom_all R.J X, Map.dom_all W.η (R.J.ob X)⟩)).rk_eq
  rw [t.src,t.tgt] at h
  exact h.symm

theorem vanishing {X : D.Ob} {U} (hu : U ≤ X.full) :
    R.eta.cut U = ⊥ ↔ W.η.cut (R.J.cut U) = ⊥ := by
  have i := X.mono_incl U
  rw [← im_incl hu, Map.cut_imT, Map.cut_imT, Map.cut_imT, ← Cut.len_eq_zero,
    ← Cut.len_eq_zero (U := (W.η.arr (R.J.arr (X.incl U))).im),
    len_im,len_im, (R.eta.mono_arrT i).len_eq, (W.η.mono_arrT (R.J.mono_arrT i)).len_eq,
    Map.src_arr,Map.src_arr,Map.src_arr,R.rank,rk_eta]

omit [D.Ab] in
theorem bot {X : D.Ob} {U} (hu : U ≤ X.full) :
    R.J.cut U = ⊥ ↔ U = ⊥ := by
  (focus (rewrite [← R.J.cut_bot,Map.cut_inj _ _ hu]; rotate_left; exact Cut.wt_bot_le X.full; exact Map.dom_all R.J X; try with_reducible rfl))

theorem bundle_iff (X : D.Ob) :
    R.Good X ↔ ∀ ⦃U⦄, U ≤ X.full → R.eta.cut U = ⊥ → U = ⊥ := by
  rw [Good,W.bundle_iff]
  refine ⟨fun h _ hu e => (R.bot hu).mp (h (by exact Map.cut_le_full R.J (Map.dom_all R.J X) hu) ((R.vanishing hu).mp e)), ?_⟩
  intro h V v e
  obtain ⟨U,u,rfl⟩ := R.J.cut_surj (by exact Map.dom_all R.J X) v
  exact (R.bot u).mpr (h u ((R.vanishing u).mpr e))

theorem pos (X : D.Ob) (h : (R.eta.ob X).rk = 0)
    (ne : X.full ≠ ⊥) : 0 < R.charge.obj X := by
  rw [charge_obj]
  rw [R.rank] at h
  apply W.tor_pos h
  rw [← R.J.cut_fullT]
  exact (R.bot le_rfl).not.mpr ne

theorem torsion (X : D.Ob) :
    ∃ U, U ≤ X.full ∧ R.eta.cut U = ⊥ ∧ R.Good (X.quot U) := by
  obtain ⟨V,v,e,b⟩ := W.exists_torsion (R.J.ob X)
  obtain ⟨U,u,rfl⟩ := R.J.cut_surj (by exact Map.dom_all R.J X) v
  refine ⟨U,u,(R.vanishing u).mpr e,?_⟩
  have h := W.bundle_iso ((R.J.link X).quot U).iso_on
    ((R.J.link X).quot U).isIso
  (focus (rewrite [Map.Link.src_quot,Map.Link.tgt_quot,Map.src_link,Map.tgt_link,
    Map.link_cut] at h; rotate_left; exact Map.dom_all R.J X; exact u; exact Map.dom_all R.J X; exact Map.dom_all R.J X; exact Map.dom_quot R.J (Map.link R.J X).dom U; exact Map.dom_quot R.J (Map.link R.J X).dom U; try with_reducible rfl))
  exact h.mpr b

omit [D.Ab] in
theorem cover (X : D.Ob) : ∃ p : D.Arr, p.tgt = X ∧ R.Good p.src ∧ p.Epi := by
  obtain ⟨p,t,b,e⟩ := W.exists_cover (R.J.ob X)
  obtain ⟨l,h⟩ := Map.EssSurj.ess_surj (F := R.J) p.src
  obtain ⟨q,v,k⟩ := R.J.arr_surj (X := l.src) (Y := X) (by exact l.dom) (by exact Map.dom_all R.J X)
    (g := (Sheet.Arr.comp p l.iso)) (by exact on_iff.mpr ⟨Eq.trans (src_comp p l.iso) (Map.Link.src_iso l), Eq.trans (tgt_comp p l.iso) t⟩)
  refine ⟨q,v.tgt,?_,?_⟩
  · rw [Good,v.src,W.bundle_iso l.iso_on l.isIso,h]
    exact b
  · (focus (rewrite [← R.J.epi_arr_iff,k]; rotate_left; exact Map.dom_all R.J q.src; exact Map.dom_all R.J q.tgt; try with_reducible rfl))
    exact Epi.comp e (Iso.epi l.isIso) (Eq.trans (Map.Link.tgt_iso l) h)

omit [D.Ab] in
theorem flat {X : D.Ob} (b : R.Good X) : X.Flat := by
  intro f g h
  have t := h.mid
  (focus (rewrite [← Map.Link.exact_arr_iff (R.J.link f.src * R.J.link X)
    (R.J.link f.tgt * R.J.link X) (R.J.link g.tgt * R.J.link X),
    Map.Link.arr_mul, Map.Link.arr_mul, Map.link_arr, Map.link_arr,
    Map.link_arr, R.J.arr_id]; rotate_left; exact Map.dom_all R.J X; exact on_iff.mpr ⟨Eq.symm t, Eq.refl g.tgt⟩; exact Map.dom_all R.J f.tgt; exact Map.dom_all R.J g.tgt; exact on_iff.mpr ⟨src_id X, tgt_id X⟩; exact Map.dom_all R.J X; exact Map.dom_all R.J X; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact Map.dom_all R.J f.src; exact Map.dom_all R.J f.tgt; exact on_iff.mpr ⟨Eq.symm (Eq.trans (Map.src_link R.J (Map.dom_all R.J f.tgt)) t), Eq.symm (Map.src_link R.J (Map.dom_all R.J g.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (Map.src_link R.J (Map.dom_all R.J X))), Eq.trans (tgt_id X) (Eq.symm (Map.src_link R.J (Map.dom_all R.J X)))⟩; exact on_iff.mpr ⟨Eq.symm (Map.src_link R.J (Map.dom_all R.J f.src)), Eq.trans t (Eq.symm (Eq.trans (Map.src_link R.J (Map.dom_all R.J f.tgt)) t))⟩; exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (Map.src_link R.J (Map.dom_all R.J X))), Eq.trans (tgt_id X) (Eq.symm (Map.src_link R.J (Map.dom_all R.J X)))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul f X.id) (congrArg (fun x => f.src * x) (src_id X))) (Eq.symm (Eq.trans (Map.Link.src_mul (Map.link R.J f.src) (Map.link R.J X)) (Eq.trans (congrArg (fun x => x * (Map.link R.J X).src) (Map.src_link R.J (Map.dom_all R.J f.src))) (congrArg (fun x => f.src * x) (Map.src_link R.J (Map.dom_all R.J X)))))), Eq.trans (Eq.trans (tgt_mul f X.id) (Eq.trans (congrArg (fun x => x * X.id.tgt) t) (congrArg (fun x => g.src * x) (tgt_id X)))) (Eq.symm (Eq.trans (Map.Link.src_mul (Map.link R.J f.tgt) (Map.link R.J X)) (Eq.trans (congrArg (fun x => x * (Map.link R.J X).src) (Eq.trans (Map.src_link R.J (Map.dom_all R.J f.tgt)) t)) (congrArg (fun x => g.src * x) (Map.src_link R.J (Map.dom_all R.J X))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul g X.id) (congrArg (fun x => g.src * x) (src_id X))) (Eq.symm (Eq.trans (Map.Link.src_mul (Map.link R.J f.tgt) (Map.link R.J X)) (Eq.trans (congrArg (fun x => x * (Map.link R.J X).src) (Eq.trans (Map.src_link R.J (Map.dom_all R.J f.tgt)) t)) (congrArg (fun x => g.src * x) (Map.src_link R.J (Map.dom_all R.J X)))))), Eq.trans (Eq.trans (tgt_mul g X.id) (congrArg (fun x => g.tgt * x) (tgt_id X))) (Eq.symm (Eq.trans (Map.Link.src_mul (Map.link R.J g.tgt) (Map.link R.J X)) (Eq.trans (congrArg (fun x => x * (Map.link R.J X).src) (Map.src_link R.J (Map.dom_all R.J g.tgt))) (congrArg (fun x => g.tgt * x) (Map.src_link R.J (Map.dom_all R.J X))))))⟩; try with_reducible rfl))
  exact (Bundle.flat b) (R.J.exact_arrT h)

def overOfAb [Std W] [D.RightExact] [D.Rectangle] : Over W.G where
  C := D
  η := R.eta
  charge := R.charge
  Bundle := R.Good
  bundle_iff := R.bundle_iff
  pos := R.pos
  torsion := R.torsion
  cover := R.cover
  one := (W.bundle_iso R.J.unit_on R.J.iso_unit).mpr W.bundle_one
  mul := R.good_mul
  flat := R.flat
  d_mul {A} h B := by
    rw [charge_obj,charge_obj,charge_obj,R.rank,R.rank]
    (focus (rewrite [W.d_iso (R.J.split_on ..), W.d_mul h]; rotate_left; exact Map.iso_split R.J (Map.dom_all R.J A) (Map.dom_all R.J B); try with_reducible rfl))
end
variable [Std W] [D.RightExact] [D.Rectangle]

def passesOver : Over W.G :=
  let := R.ab
  R.overOfAb

omit [D.RightExact] [D.Rectangle] in
theorem strict_eta :
    letI := R.ab
    let := R.tag
    R.eta.Strict := by
  let := R.ab
  let := R.tag
  exact { toStrictSub := R.strictSub, toStrictQuot := R.strictQuot,
          toStrictTag := R.strictTag }

abbrev strict : R.passesOver.coh.Strict where
  tag := R.tag
  zero := R.strictZero
  strict := R.strict_eta
  roof := R.roof
  roof_tgt := R.roof_tgt
  roof_src := R.roof_src
  roof_epi := R.roof_epi
  roof_id := R.roof_id
  rename := R.rename
  compare := R.compare
  roof_mul := R.roof_mul
  roof_plus := R.roof_plus
  roof_tag := R.roof_entry
  roof_quot := R.roof_quot
  roof_sub := R.roof_sub
end Draft
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Inverse.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

theorem bridge_src (X) : (R.bridge.app X).src = W.η.ob (R.J.ob X) :=
  (R.bridge.on X).src

theorem bridge_tgt (X) : (R.bridge.app X).tgt = R.eta.ob X :=
  (R.bridge.on X).tgt

theorem bridge_app_iso (X) : (R.bridge.app X).Iso := R.bridge_iso X (by exact (Map.comp_dom W.η R.J X).mpr ⟨Map.dom_all R.J X, Map.dom_all W.η (R.J.ob X)⟩)

theorem natural (f) :
    (Sheet.Arr.comp (R.eta.arr f) (R.bridge.app f.src)) =
      (Sheet.Arr.comp (R.bridge.app f.tgt) (W.η.arr (R.J.arr f))) :=
  R.bridge.natural' f (by exact (Map.comp_dom W.η R.J f.src).mpr ⟨Map.dom_all R.J f.src, Map.dom_all W.η (R.J.ob f.src)⟩) (by exact (Map.comp_dom W.η R.J f.tgt).mpr ⟨Map.dom_all R.J f.tgt, Map.dom_all W.η (R.J.ob f.tgt)⟩)

theorem exists_inverseLink (A) :
    ∃ l : R.J.Link, l.tgt = A ∧ W.η.arr l.iso = R.bridge.app l.src := by
  obtain ⟨l,t⟩ := Map.EssSurj.ess_surj (F := R.J) A
  obtain ⟨f,s,i,e⟩ := R.rename_iso (X := l.src)
    (i := (Sheet.Arr.comp (W.η.arr l.iso) ((R.bridge.app l.src).inv))) (by exact Eq.trans (src_comp (W.η.arr l.iso) (R.bridge.app l.src).inv) (Eq.trans (src_inv (R.bridge.app l.src)) (Map.Trans.tgt_app R.bridge l.src))) (by exact Iso.comp (Map.iso_arr W.η l.isIso (Map.dom_all W.η l.iso.src)) (Iso.inv (bridge_app_iso R l.src)) (Eq.trans (Eq.trans (tgt_inv (R.bridge.app l.src)) (Eq.trans (Map.Trans.src_app R.bridge l.src) (Map.comp_ob W.η R.J l.src))) (Eq.symm (Eq.trans (W.η.src_arr l.iso) (congrArg (fun x => W.η.5 x) (Map.Link.src_iso l))))))
  refine ⟨⟨f.tgt,A,by exact Map.dom_all R.J f.tgt,(Sheet.Arr.comp l.iso ((R.J.arr f).inv)),by exact on_iff.mpr ⟨Eq.trans (src_comp l.iso (R.J.arr f).inv) (Eq.trans (src_inv (R.J.arr f)) (R.J.tgt_arr f)), Eq.trans (tgt_comp l.iso (R.J.arr f).inv) (Eq.trans (Map.Link.tgt_iso l) t)⟩,by exact Iso.comp l.isIso (Iso.inv (Map.iso_arr R.J i (Map.dom_all R.J f.src))) (Eq.trans (Eq.trans (tgt_inv (R.J.arr f)) (Eq.trans (R.J.src_arr f) (congrArg (fun x => R.J.5 x) s))) (Eq.symm (Map.Link.src_iso l)))⟩,rfl,?_⟩
  change W.η.arr ((Sheet.Arr.comp l.iso _)) = R.bridge.app f.tgt
  have h := R.natural f
  (focus (rewrite [s,e,comp_assoc,(R.bridge_app_iso _).inv_comp,comp_id] at h; rotate_left; exact Eq.trans (Eq.trans (W.η.src_arr l.iso) (congrArg (fun x => W.η.5 x) (Map.Link.src_iso l))) (Eq.symm (Eq.trans (Map.Trans.src_app R.bridge l.src) (Map.comp_ob W.η R.J l.src))); try with_reducible rfl))
  (focus (rewrite [Map.arr_comp,Map.arr_inv,h,comp_assoc,Iso.comp_inv,comp_id]; rotate_left; exact Eq.trans (Eq.trans (Map.Trans.src_app R.bridge f.tgt) (Map.comp_ob W.η R.J f.tgt)) (Eq.symm (Eq.trans (W.η.tgt_arr (R.J.arr f)) (congrArg (fun x => W.η.5 x) (R.J.tgt_arr f)))); exact Map.iso_arr W.η (Map.iso_arr R.J i (Map.dom_all R.J f.src)) (Map.dom_all W.η (R.J.arr f).src); exact Map.iso_arr R.J i (Map.dom_all R.J f.src); exact Map.dom_all W.η (R.J.arr f).src; exact Eq.trans (Eq.trans (tgt_inv (R.J.arr f)) (Eq.trans (R.J.src_arr f) (congrArg (fun x => R.J.5 x) s))) (Eq.symm (Map.Link.src_iso l)); exact Map.dom_all W.η (R.J.arr f).inv.src; exact Map.dom_all W.η (R.J.arr f).inv.tgt; exact Map.dom_all W.η l.iso.tgt; try with_reducible rfl))
variable {c : W.C.Map D} [c.Sym] [c.Total]

structure GoodCounit (ε : (R.J.comp c).Trans W.C.idMap) : Prop where
  iso : ε.IsIso
  monoidal : ε.Monoidal
  aligned (A) : W.η.arr (ε.app A) = R.bridge.app (c.ob A)
namespace GoodCounit
variable {R}
variable {ε : (R.J.comp c).Trans W.C.idMap} (h : R.GoodCounit ε)
include h

omit [c.Total] in
theorem eta_ob (A) : R.eta.ob (c.ob A) = W.η.ob A := by
  have q := congrArg Arr.tgt (h.aligned A).symm
  rwa [bridge_tgt,Map.tgt_arr,(ε.on A).tgt,Map.inclusion_ob] at q

theorem eta_arr (f) : R.eta.arr (c.arr f) = W.η.arr f := by
  have t := h.eta_ob f.src
  have x := ε.on f.src
  have y := ε.on f.tgt
  apply (R.bridge_app_iso (c.arr f).src).epi.cancel (by exact Eq.trans (Eq.trans (Map.Trans.tgt_app R.bridge (c.arr f).src) (Eq.trans (congrArg (fun x => R.eta.5 x) (c.src_arr f)) t)) (Eq.symm (Eq.trans (R.eta.src_arr (c.arr f)) (Eq.trans (congrArg (fun x => R.eta.5 x) (c.src_arr f)) t)))) (by exact Eq.trans (Eq.trans (Map.Trans.tgt_app R.bridge (c.arr f).src) (Eq.trans (congrArg (fun x => R.eta.5 x) (c.src_arr f)) t)) (Eq.symm (W.η.src_arr f)))
  (focus (rewrite [R.natural,Map.tgt_arr,Map.src_arr,← h.aligned,← h.aligned,
    ← Map.arr_comp,← Map.arr_comp]; rotate_left; exact Eq.trans (Map.Trans.tgt_app ε f.src) (Map.inclusion_ob (fun x => True) f.src); exact Map.dom_all W.η (ε.app f.src).src; exact Map.dom_all W.η (ε.app f.src).tgt; exact Map.dom_all W.η f.tgt; exact Eq.trans (Eq.trans (R.J.tgt_arr (c.arr f)) (congrArg (fun x => R.J.5 x) (c.tgt_arr f))) (Eq.symm (Eq.trans (Map.Trans.src_app ε f.tgt) (Map.comp_ob R.J c f.tgt))); exact Map.dom_all W.η (R.J.arr (c.arr f)).src; exact Map.dom_all W.η (R.J.arr (c.arr f)).tgt; exact Map.dom_all W.η (ε.app f.tgt).tgt; try with_reducible rfl))
  exact congrArg W.η.arr (ε.natural' f (by exact (Map.comp_dom R.J c f.src).mpr ⟨Map.dom_all c f.src, Map.dom_all R.J (c.ob f.src)⟩) (by exact (Map.comp_dom R.J c f.tgt).mpr ⟨Map.dom_all c f.tgt, Map.dom_all R.J (c.ob f.tgt)⟩)).symm

omit [c.Total] in
theorem eta_unit (m : R.bridge.Monoidal) :
    R.eta.arr c.unit = W.η.unit := by
  have t := h.eta_ob 1
  apply (R.bridge_app_iso c.unit.src).epi.cancel (by exact Eq.trans (Eq.trans (Map.Trans.tgt_app R.bridge c.unit.src) (Eq.trans (congrArg (fun x => R.eta.5 x) (Map.src_unit c)) t)) (Eq.symm (Eq.trans (R.eta.src_arr c.unit) (Eq.trans (congrArg (fun x => R.eta.5 x) (Map.src_unit c)) t)))) (by exact Eq.trans (Eq.trans (Map.Trans.tgt_app R.bridge c.unit.src) (Eq.trans (congrArg (fun x => R.eta.5 x) (Map.src_unit c)) t)) (Eq.symm (Map.src_unit W.η)))
  have x := ε.on 1
  have a := m.unit
  have b := h.monoidal.unit
  (focus (rewrite [Map.unit_eq_one,one_comp,Map.comp_unit] at a b; rotate_left; exact Eq.trans (Map.Trans.tgt_app ε 1) (Map.inclusion_ob (fun x => True) 1); exact Eq.trans (Map.Trans.tgt_app R.bridge 1) (Map.ob_one R.eta); try with_reducible rfl))
  (focus (rewrite [R.natural,Map.src_unit,Map.tgt_unit,a,← h.aligned,b,comp_assoc,
    ← Map.arr_comp]; rotate_left; exact Eq.trans (Eq.trans (R.J.tgt_arr c.unit) (congrArg (fun x => R.J.5 x) (Map.tgt_unit c))) (Eq.symm (Map.src_unit R.J)); exact Map.dom_all W.η (R.J.arr c.unit).src; exact Map.dom_all W.η (R.J.arr c.unit).tgt; exact Map.dom_all W.η R.J.unit.tgt; try with_reducible rfl))

theorem eta_split (m : R.bridge.Monoidal) (A B) :
    R.eta.arr (c.split A B) = W.η.split A B := by
  have t := h.eta_ob (A * B)
  apply (R.bridge_app_iso (c.split A B).src).epi.cancel (by exact Eq.trans (Eq.trans (Map.Trans.tgt_app R.bridge (c.split A B).src) (Eq.trans (congrArg (fun x => R.eta.5 x) (Map.src_split c A B)) t)) (Eq.symm (Eq.trans (R.eta.src_arr (c.split A B)) (Eq.trans (congrArg (fun x => R.eta.5 x) (Map.src_split c A B)) t)))) (by exact Eq.trans (Eq.trans (Map.Trans.tgt_app R.bridge (c.split A B).src) (Eq.trans (congrArg (fun x => R.eta.5 x) (Map.src_split c A B)) t)) (Eq.symm (Map.src_split W.η A B)))
  have x := ε.on A
  have y := ε.on B
  have z := ε.on (A * B)
  have a := m.split (c.ob A) (c.ob B) (by exact (Map.comp_dom W.η R.J (c.ob A)).mpr ⟨Map.dom_all R.J (c.ob A), Map.dom_all W.η (R.J.ob (c.ob A))⟩) (by exact (Map.comp_dom W.η R.J (c.ob B)).mpr ⟨Map.dom_all R.J (c.ob B), Map.dom_all W.η (R.J.ob (c.ob B))⟩)
  have b := h.monoidal.split A B (by exact (Map.comp_dom R.J c A).mpr ⟨Map.dom_all c A, Map.dom_all R.J (c.ob A)⟩) (by exact (Map.comp_dom R.J c B).mpr ⟨Map.dom_all c B, Map.dom_all R.J (c.ob B)⟩)
  (focus (rewrite [Map.split_id,id_comp,Map.comp_split] at a b; rotate_left; exact Eq.trans (Eq.trans (Map.Trans.tgt_app ε (A * B)) (Map.inclusion_ob (fun x => True) (A * B))) (Eq.symm (Eq.trans (congrArg (fun x => x * (idMap W.C).ob B) (Map.inclusion_ob (fun x => True) A)) (congrArg (fun x => A * x) (Map.inclusion_ob (fun x => True) B)))); exact Eq.trans (Map.Trans.tgt_app R.bridge (c.ob A * c.ob B)) (Map.ob_mul R.eta (Map.dom_all R.eta (c.ob A)) (Map.dom_all R.eta (c.ob B))); exact (Map.inclusion_dom (fun x => True) A).mpr True.intro; exact (Map.inclusion_dom (fun x => True) B).mpr True.intro; exact Map.dom_all R.eta (c.ob A); exact Map.dom_all R.eta (c.ob B); try with_reducible rfl))
  rw [R.natural,Map.src_split,Map.tgt_split,a,← h.aligned,
    ← h.aligned,← h.aligned,b]
  (focus (rewrite [comp_assoc,comp_assoc,← comp_assoc,Map.split_nat_on _ _ _ (Y := A) (W := B),
    comp_assoc, ← Map.arr_comp (f := R.J.arr (c.split A B)), ← Map.arr_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp (R.J.split (c.ob A) (c.ob B)) (R.J.arr (c.split A B))) (Map.tgt_split R.J (c.ob A) (c.ob B))) (Eq.symm (Eq.trans (src_mul (ε.app A) (ε.app B)) (Eq.trans (congrArg (fun x => x * (ε.app B).src) (Eq.trans (Map.Trans.src_app ε A) (Map.comp_ob R.J c A))) (congrArg (fun x => R.J.ob (c.ob A) * x) (Eq.trans (Map.Trans.src_app ε B) (Map.comp_ob R.J c B)))))); exact Map.dom_all W.η ((R.J.split (c.ob A) (c.ob B)).comp (R.J.arr (c.split A B))).src; exact Map.dom_all W.η ((R.J.split (c.ob A) (c.ob B)).comp (R.J.arr (c.split A B))).tgt; exact Map.dom_all W.η (ε.app A * ε.app B).tgt; exact Eq.trans (Eq.trans (R.J.tgt_arr (c.split A B)) (congrArg (fun x => R.J.5 x) (Map.tgt_split c A B))) (Eq.symm (Map.src_split R.J (c.ob A) (c.ob B))); exact Map.dom_all W.η (R.J.arr (c.split A B)).src; exact Map.dom_all W.η (R.J.arr (c.split A B)).tgt; exact Map.dom_all W.η (R.J.split (c.ob A) (c.ob B)).tgt; exact Map.dom_all W.η (R.J.ob (c.ob A)); exact Map.dom_all W.η A; exact Map.dom_all W.η (R.J.ob (c.ob B)); exact Map.dom_all W.η B; exact on_iff.mpr ⟨Eq.trans (Map.Trans.src_app ε A) (Map.comp_ob R.J c A), Eq.trans (Map.Trans.tgt_app ε A) (Map.inclusion_ob (fun x => True) A)⟩; exact on_iff.mpr ⟨Eq.trans (Map.Trans.src_app ε B) (Map.comp_ob R.J c B), Eq.trans (Map.Trans.tgt_app ε B) (Map.inclusion_ob (fun x => True) B)⟩; try with_reducible rfl))
variable [Std W] [D.RightExact] [D.Rectangle] [c.PP] [c.IsEquiv]

theorem replacement (m : R.bridge.Monoidal) : Nonempty (Replacement W) := by
  refine ⟨@Replacement.mk W R.passesOver R.strict c (inferInstance : c.Total) (inferInstance : c.PP)
    (inferInstance : c.Sym) (inferInstance : c.IsEquiv) h.eta_ob h.eta_arr
    (h.eta_unit m) (h.eta_split m) ?_ ?_⟩
  · exact fun A => W.bundle_iso (ε.on A) (h.iso A (by exact (Map.comp_dom R.J c A).mpr ⟨Map.dom_all c A, Map.dom_all R.J (c.ob A)⟩))
  · let := R.ab
    intro A
    change R.charge.obj (c.ob A) = _
    rw [charge_obj]
    exact W.d_iso (ε.on A) (h.iso A (by exact (Map.comp_dom R.J c A).mpr ⟨Map.dom_all c A, Map.dom_all R.J (c.ob A)⟩))
end GoodCounit
end Draft
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Adjust.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Adjustment (W V : Coh) [W.Strict] [V.Strict] where
  c : W.C.Map V.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  g : W.G.Map V.G
  [gt : g.Total]
  [gp : g.PP]
  [gs : g.Sym]
  [gs' : g.Strict]
  i : W.C.Ob → V.G.Arr
  can : CanAdjust c g i
namespace Adjustment
instance instctPort {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.c.Total := z.ct
instance instcpPort {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.c.PP := z.cp
instance instcsPort {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.c.Sym := z.cs
instance instgtPort {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.g.Total := z.gt
instance instgpPort {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.g.PP := z.gp
instance instgsPort {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.g.Sym := z.gs
instance instgs'Port {W V : Coh} [W.Strict] [V.Strict] (z : Adjustment W V) : z.g.Strict := z.gs'
variable {W V : Coh} [W.Strict] [V.Strict]
variable (P : Adjustment W V)

theorem src_i (A) : (P.i A).src = V.η.ob (P.c.ob A) := (P.can.on A).src

theorem tgt_i (A) : (P.i A).tgt = P.g.ob (W.η.ob A) := (P.can.on A).tgt

theorem rank (A) : V.r (P.c.ob A) = W.r A := by
  have h := (P.can.iso A).rk_eq
  rwa [src_i,tgt_i,P.can.rk] at h

theorem bundle (A) : W.Bundle A ↔ V.Bundle (P.c.ob A) := by
  refine ⟨P.can.bundle,fun b => (W.bundle_iff A).mpr ?_⟩
  intro U u e
  have m := P.c.mono_arrT (A.mono_incl U)
  have t := (W.tor_sub u).mpr e
  have tv : V.Tor (P.c.ob (A.sub U)) := by rw [Tor,rank]; exact t
  have bv : V.Bundle (P.c.ob (A.sub U)) := b.of_mono (by exact on_iff.mpr ⟨Eq.trans (P.c.src_arr (A.incl U)) (congrArg (fun x => P.c.5 x) (src_incl A U)), Eq.trans (P.c.tgt_arr (A.incl U)) (congrArg (fun x => P.c.5 x) (tgt_incl A U))⟩) m
  have h : W.d (A.sub U) ≤ 0 := by rw [← P.can.d,bv.eq_zero tv,d_zero]
  by_contra ne
  exact (W.charge_pos u e ne).not_ge ((W.d_sub u).symm.trans_le h)

theorem link_bundle (l : P.c.Link) : W.Bundle l.src ↔ V.Bundle l.tgt :=
  (P.bundle _).trans (V.bundle_iso l.iso_on l.isIso)

def Aligned (l : P.c.Link) : Prop := V.η.arr l.iso = P.i l.src

theorem exists_aligned (A) : ∃ l, P.Aligned l ∧ l.src = A := by
  obtain ⟨f,s,j,e,_⟩ := Strict.rename
    (Strict.roof_epi (P.c.ob A)) (Strict.roof_src _) (P.can.iso A)
    (by rw [Strict.roof_tgt,src_i])
  rw [Strict.roof_tgt] at s
  exact ⟨⟨A,f.tgt,by exact Map.dom_all P.c A,f,⟨s,rfl⟩,j⟩,e,rfl⟩
variable {P} {l m : P.c.Link}

theorem Aligned.eqn (h : P.Aligned l) : V.η.arr l.iso = P.i l.src := h

theorem Aligned.tgt (h : P.Aligned l) :
    V.η.ob l.tgt = P.g.ob (W.η.ob l.src) := by
  simpa only [Map.tgt_arr,Map.Link.tgt_iso,tgt_i] using congrArg Arr.tgt h.eqn

theorem Aligned.arr (h : P.Aligned l) (k : P.Aligned m)
    {f : W.C.Arr} (t : (Sheet.Arr.On f l.src m.src)) :
    V.η.arr (l.arr m f) = P.g.arr (W.η.arr f) := by
  have v := h.tgt
  apply (P.can.iso l.src).epi.cancel (by exact Eq.trans (tgt_i P l.src) (Eq.symm (Eq.trans (V.η.src_arr (Map.Link.arr l m f)) (Eq.trans (congrArg (fun x => V.η.5 x) (Map.Link.src_arr l m f)) v)))) (by exact Eq.trans (tgt_i P l.src) (Eq.symm (Eq.trans (P.g.src_arr (W.η.arr f)) (congrArg (fun x => P.g.5 x) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp t).left))))))
  (focus (rewrite [← h.eqn,← Map.arr_comp,Map.Link.arr_iso,Map.arr_comp,k.eqn,
    h.eqn,← t.src,← t.tgt,P.can.natural]; rotate_left; exact Eq.trans (Eq.trans (P.c.tgt_arr f) (congrArg (fun x => P.c.5 x) (on_iff.mp t).right)) (Eq.symm (Map.Link.src_iso m)); exact Map.dom_all V.η (P.c.arr f).src; exact Map.dom_all V.η (P.c.arr f).tgt; exact Map.dom_all V.η m.iso.tgt; exact (on_iff.mp t).left; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)); exact Map.dom_all V.η l.iso.src; exact Map.dom_all V.η l.iso.tgt; exact Map.dom_all V.η (Map.Link.arr l m f).tgt; try with_reducible rfl))

theorem Aligned.cut (h : P.Aligned l) {U} (hu : U ≤ l.src.full) :
    V.η.cut (l.cut U) = P.g.cut (W.η.cut U) := by
  obtain ⟨k,e,t⟩ := P.exists_aligned (l.src.sub U)
  (focus (rewrite [← im_incl hu,Map.Link.cut_im k,Map.cut_imT,e.arr h,Map.cut_imT,Map.cut_imT]; rotate_left; exact on_iff.mpr ⟨Eq.trans (src_incl l.src U) (Eq.symm t), tgt_incl l.src U⟩; exact on_iff.mpr ⟨Eq.trans (src_incl l.src U) (Eq.symm t), tgt_incl l.src U⟩; try with_reducible rfl))

theorem Aligned.cmp (h : P.Aligned l) (k : P.Aligned m) (s : l.src = m.src) :
    V.η.arr (l.cmp m) = (V.η.ob l.tgt).id := by
  (focus (rewrite [← Map.Link.arr_id_cmp l m rfl, h.arr k,Map.arr_id,Map.arr_id,h.tgt]; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_all W.η l.src; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id l.src) s) (Eq.symm s), Eq.trans (tgt_id l.src) s⟩; try with_reducible rfl))

theorem Aligned.unique_aux (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src)
    (q : ¬W.Bundle l.src → (Sheet.Arr.comp (l.cmp m) (Strict.roof l.tgt)) = Strict.roof m.tgt) :
    l = m := by
  apply Map.Link.eq_of_cmp s
  rw [← Map.Link.src_cmp l m]
  apply Strict.compare (by exact Map.Link.iso_cmp l m s)
  · rw [h.cmp k s,Map.Link.src_cmp]
  · rw [Map.Link.src_cmp,Map.Link.tgt_cmp,← P.link_bundle]
    exact q

theorem Aligned.unique (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src) (b : W.Bundle l.src) : l = m :=
  h.unique_aux k s (fun nb => (nb b).elim)
variable (P)

structure Normal (A : W.C.Ob) (l : P.c.Link) : Prop where
  src : l.src = A
  aligned : P.Aligned l
  matches_roof : ∃ m : P.c.Link,
    m.src = (Strict.roof A).src ∧ P.Aligned m ∧
    m.arr l (Strict.roof A) = Strict.roof l.tgt
variable {P} {A : W.C.Ob}

theorem Normal.roof (h : P.Normal A l)
    (s : m.src = (Strict.roof A).src) (k : P.Aligned m) :
    m.arr l (Strict.roof A) = Strict.roof l.tgt := by
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  have := k.unique u (by exact Eq.trans s (Eq.symm t)) (by rw [s]; exact Strict.roof_src A)
  rwa [this]

theorem Normal.unique (h : P.Normal A l) (k : P.Normal A m) : l = m := by
  have s := h.src
  apply h.aligned.unique_aux k.aligned (s.trans k.src.symm)
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  intros
  (focus (rewrite [← v,Map.Link.cmp_arr, k.roof t u]; rotate_left; exact Eq.trans (Strict.roof_tgt A) (Eq.symm s); try with_reducible rfl))

theorem normal (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.Normal A l := by
  refine ⟨s,h,?_⟩
  subst A
  by_cases b : W.Bundle l.src
  · rw [Strict.roof_id b]
    exact ⟨l,by exact Eq.symm (src_id l.src),h,by rw [Map.Link.arr_id,Strict.roof_id ((P.link_bundle l).mp b)]⟩
  exact k b
variable (P)

theorem exists_normal (A) : ∃ l, P.Normal A l := by
  obtain ⟨m,h,s⟩ := P.exists_aligned (Strict.roof A).src
  have b : V.Bundle m.tgt := by
    rw [← P.link_bundle,s]
    exact Strict.roof_src A
  obtain ⟨f,t,j,e,r⟩ := Strict.rename
    (p := (Sheet.Arr.comp (P.c.arr (Strict.roof A)) m.iso.inv)) (by exact Epi.comp (Map.epi_arr P.c (Strict.roof_epi A) (Map.dom_all P.c (Strict.roof A).src) (Map.dom_all P.c (Strict.roof A).tgt)) (Iso.epi (Iso.inv m.isIso)) (Eq.trans (Eq.trans (tgt_inv m.iso) (Eq.trans (Map.Link.src_iso m) (congrArg (fun x => P.c.5 x) s))) (Eq.symm (P.c.src_arr (Strict.roof A)))))
    (by rw [src_comp,src_inv,Map.Link.tgt_iso]; exact b)
    (P.can.iso A) (by exact Eq.trans (src_i P A) (Eq.symm (congrArg (fun x => V.η.5 x) (Eq.trans (tgt_comp (P.c.arr (Strict.roof A)) m.iso.inv) (Eq.trans (P.c.tgt_arr (Strict.roof A)) (congrArg (fun x => P.c.5 x) (Strict.roof_tgt A)))))))
  rw [tgt_comp,Map.tgt_arr,Strict.roof_tgt] at t r
  let l : P.c.Link := ⟨A,f.tgt,by exact Map.dom_all P.c A,f,by exact on_iff.mpr ⟨t, Eq.refl f.tgt⟩,j⟩
  refine ⟨l, normal rfl e (fun nb => ⟨m,s,h,?_⟩)⟩
  exact r ((P.bundle _).not.mp nb)

def link (A) := (P.exists_normal A).choose

theorem normal_link (A) : P.Normal A (P.link A) := (P.exists_normal A).choose_spec

theorem src_link (A) : (P.link A).src = A := (P.normal_link A).src

theorem aligned_link (A) : P.Aligned (P.link A) := (P.normal_link A).aligned

theorem roof_link (A) :
    (P.link (Strict.roof A).src).arr (P.link A) (Strict.roof A) =
      Strict.roof (P.link A).tgt :=
  (P.normal_link A).roof (P.src_link _) (P.aligned_link _)

theorem eq_link (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ¬V.Bundle l.tgt → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.link A = l :=
  (P.normal_link A).unique <| normal s h (fun nb =>
    k nb ((P.link_bundle l).not.mp (by rwa [s])))

theorem eq_link_bundle (s : l.src = A) (h : P.Aligned l) (b : W.Bundle A) :
    P.link A = l := P.eq_link s h (fun nb => (nb b).elim)
end Adjustment
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Aligned.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}
variable {f : W.C.Arr}

theorem align_post (h : P.Aligned m) (hf : (Sheet.Arr.On f l.src m.src))
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    (Sheet.Arr.comp (P.g.arr (W.η.arr f)) (V.η.arr l.iso)) =
      (Sheet.Arr.comp (P.g.arr (W.η.arr f)) (P.i l.src)) := by
  calc
    _ = (Sheet.Arr.comp (V.η.arr m.iso) (V.η.arr (P.c.arr f))) := by
      (focus (rewrite [← e, ← Map.arr_comp, Map.Link.arr_iso, Map.arr_comp]; rotate_left; exact Eq.trans (Eq.trans (P.c.tgt_arr f) (congrArg (fun x => P.c.5 x) (on_iff.mp hf).right)) (Eq.symm (Map.Link.src_iso m)); exact Map.dom_all V.η (P.c.arr f).src; exact Map.dom_all V.η (P.c.arr f).tgt; exact Map.dom_all V.η m.iso.tgt; exact (on_iff.mp hf).left; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)); exact Map.dom_all V.η l.iso.src; exact Map.dom_all V.η l.iso.tgt; exact Map.dom_all V.η (Map.Link.arr l m f).tgt; try with_reducible rfl))
    _ = _ := by rw [h.eqn, ← hf.tgt, ← hf.src, P.can.natural]

theorem aligned_of_mono (h : P.Aligned m) (hf : (Sheet.Arr.On f l.src m.src))
    (mono : f.Mono)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned l := by
  have k := congrArg Arr.src e
  rw [Map.src_arr,Map.Link.src_arr] at k
  exact Mono.cancel (by exact Map.mono_arr P.g (Map.mono_arr W.η mono (Map.dom_all W.η f.src) (Map.dom_all W.η f.tgt)) (Map.dom_all P.g (W.η.arr f).src) (Map.dom_all P.g (W.η.arr f).tgt)) (by exact Eq.trans (Eq.trans (V.η.tgt_arr l.iso) (Eq.trans (congrArg (fun x => V.η.5 x) (Map.Link.tgt_iso l)) (Eq.trans k (Eq.trans (P.g.src_arr (W.η.arr f)) (congrArg (fun x => P.g.5 x) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left))))))) (Eq.symm (Eq.trans (P.g.src_arr (W.η.arr f)) (congrArg (fun x => P.g.5 x) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left)))))) (by exact Eq.trans (tgt_i P l.src) (Eq.symm (Eq.trans (P.g.src_arr (W.η.arr f)) (congrArg (fun x => P.g.5 x) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left)))))) (align_post h hf e)

theorem aligned_of_epi (h : P.Aligned l) (hf : (Sheet.Arr.On f l.src m.src))
    (epi : f.Epi)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned m := by
  have u : (V.η.arr (P.c.arr f)).Epi := by exact Map.epi_arr V.η (Map.epi_arr P.c epi (Map.dom_all P.c f.src) (Map.dom_all P.c f.tgt)) (Map.dom_all V.η (P.c.arr f).src) (Map.dom_all V.η (P.c.arr f).tgt)
  apply u.cancel (by exact Eq.trans (Eq.trans (V.η.tgt_arr (P.c.arr f)) (congrArg (fun x => V.η.5 x) (Eq.trans (P.c.tgt_arr f) (congrArg (fun x => P.c.5 x) (on_iff.mp hf).right)))) (Eq.symm (Eq.trans (V.η.src_arr m.iso) (congrArg (fun x => V.η.5 x) (Map.Link.src_iso m))))) (by exact Eq.trans (Eq.trans (V.η.tgt_arr (P.c.arr f)) (congrArg (fun x => V.η.5 x) (Eq.trans (P.c.tgt_arr f) (congrArg (fun x => P.c.5 x) (on_iff.mp hf).right)))) (Eq.symm (src_i P m.src)))
  (focus (rewrite [← Map.arr_comp, ← Map.Link.arr_iso, Map.arr_comp, e, h.eqn,
    ← hf.src, ← hf.tgt, P.can.natural]; rotate_left; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)); exact Map.dom_all V.η l.iso.src; exact Map.dom_all V.η l.iso.tgt; exact Map.dom_all V.η (Map.Link.arr l m f).tgt; exact (on_iff.mp hf).left; exact Eq.trans (Eq.trans (P.c.tgt_arr f) (congrArg (fun x => P.c.5 x) (on_iff.mp hf).right)) (Eq.symm (Map.Link.src_iso m)); exact Map.dom_all V.η (P.c.arr f).src; exact Map.dom_all V.η (P.c.arr f).tgt; exact Map.dom_all V.η m.iso.tgt; try with_reducible rfl))

theorem Aligned.tag (h : P.Aligned l) (r : ℝ) : P.Aligned (l.tag r) := by
  apply aligned_of_epi h (by exact on_iff.mpr ⟨src_enter l.src r, Eq.trans (tgt_enter l.src r) (Eq.symm (Map.Link.src_tag l r))⟩) (epi_enter l.src r)
  (focus (rewrite [Map.Link.arr_enter,Map.arr_enter,h.tgt,Map.arr_enter,Map.arr_enter]; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_all W.η l.src; exact Map.dom_all V.η l.tgt; try with_reducible rfl))

theorem Aligned.sub (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.sub U) := by
  apply aligned_of_mono h (by exact on_iff.mpr ⟨Eq.trans (src_incl l.src U) (Eq.symm (Map.Link.src_sub l (Map.dom_sub P.c l.dom U))), tgt_incl l.src U⟩) (mono_incl l.src U)
  (focus (rewrite [Map.Link.arr_incl,Sheet.Map.arr_incl,h.tgt,h.cut u,Sheet.Map.arr_incl,Sheet.Map.arr_incl]; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_sub P.g (Map.dom_all P.g (W.η.ob l.src)) (W.η.cut U); exact Map.cut_le_full W.η (Map.dom_all W.η l.src) u; exact Map.dom_all W.η l.src; exact Map.dom_sub W.η (Map.dom_all W.η l.src) U; exact u; exact Map.dom_all V.η l.tgt; exact Map.dom_sub V.η (Map.dom_all V.η l.tgt) (l.cut U); exact Map.Link.cut_le_full l U; exact Map.dom_sub P.c l.dom U; try with_reducible rfl))

theorem Aligned.quot (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.quot U) := by
  apply aligned_of_epi h (by exact on_iff.mpr ⟨Ob.src_proj l.src U, Eq.trans (Ob.tgt_proj l.src U) (Eq.symm (Map.Link.src_quot l (Map.dom_quot P.c l.dom U)))⟩) (Ob.epi_proj l.src U)
  (focus (rewrite [Map.Link.arr_proj,Sheet.Map.arr_proj,h.tgt,h.cut u,Sheet.Map.arr_proj,Sheet.Map.arr_proj]; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_quot P.g (Map.dom_all P.g (W.η.ob l.src)) (W.η.cut U); exact Map.cut_le_full W.η (Map.dom_all W.η l.src) u; exact Map.dom_all W.η l.src; exact Map.dom_quot W.η (Map.dom_all W.η l.src) U; exact u; exact Map.dom_all V.η l.tgt; exact Map.dom_quot V.η (Map.dom_all V.η l.tgt) (l.cut U); exact Map.Link.cut_le_full l U; exact Map.dom_quot P.c l.dom U; try with_reducible rfl))

theorem Aligned.plus (h : P.Aligned l) (k : P.Aligned m) : P.Aligned ((Sheet.HasPlus.plus l m)) := by
  have u := h.tgt
  have v := k.tgt
  have a := align_post h (l := (Sheet.HasPlus.plus l m)) (f := l.src.fst m.src) (by exact on_iff.mpr ⟨Eq.trans (src_fstP l.src m.src) (Eq.symm (Map.Link.src_plusP l m)), tgt_fst l.src m.src⟩) (by
    (focus (rewrite [Map.Link.arr_fst, Map.arr_fst,u,v,Map.arr_fst,Map.arr_fst]; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_all P.g (W.η.ob m.src); exact Map.dom_all W.η l.src; exact Map.dom_all W.η m.src; exact Map.dom_all V.η l.tgt; exact Map.dom_all V.η m.tgt; try with_reducible rfl)))
  have b := align_post k (l := (Sheet.HasPlus.plus l m)) (f := l.src.snd m.src) (by exact on_iff.mpr ⟨Eq.trans (src_sndP l.src m.src) (Eq.symm (Map.Link.src_plusP l m)), tgt_snd l.src m.src⟩) (by
    (focus (rewrite [Map.Link.arr_snd, Map.arr_snd,u,v,Map.arr_snd,Map.arr_snd]; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_all P.g (W.η.ob m.src); exact Map.dom_all W.η l.src; exact Map.dom_all W.η m.src; exact Map.dom_all V.η l.tgt; exact Map.dom_all V.η m.tgt; try with_reducible rfl)))
  (focus (rewrite [Map.arr_fst,Map.arr_fst] at a; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_all P.g (W.η.ob m.src); exact Map.dom_all W.η l.src; exact Map.dom_all W.η m.src; try with_reducible rfl))
  (focus (rewrite [Map.arr_snd,Map.arr_snd] at b; rotate_left; exact Map.dom_all P.g (W.η.ob l.src); exact Map.dom_all P.g (W.η.ob m.src); exact Map.dom_all W.η l.src; exact Map.dom_all W.η m.src; try with_reducible rfl))
  exact tgt_plus_ext (by exact Eq.trans (V.η.tgt_arr (HasPlus.plus l m).iso) (Eq.trans (congrArg (fun x => V.η.5 x) (Eq.trans (Map.Link.tgt_iso (HasPlus.plus l m)) (Map.Link.tgt_plusP l m))) (Eq.trans (Map.ob_plus V.η (Map.dom_all V.η l.tgt) (Map.dom_all V.η m.tgt)) (Eq.trans (congrArg (fun x => HasPlus.plus x (V.η.ob m.tgt)) u) (congrArg (fun x => HasPlus.plus (P.g.ob (W.η.ob l.src)) x) v))))) (by exact Eq.trans (tgt_i P (HasPlus.plus l m).src) (Eq.trans (congrArg (fun x => P.g.5 x) (Eq.trans (congrArg (fun x => W.η.5 x) (Map.Link.src_plusP l m)) (Map.ob_plus W.η (Map.dom_all W.η l.src) (Map.dom_all W.η m.src)))) (Map.ob_plus P.g (Map.dom_all P.g (W.η.ob l.src)) (Map.dom_all P.g (W.η.ob m.src))))) a b

theorem Aligned.mul (h : P.Aligned l) (k : P.Aligned m) : P.Aligned (l * m) := by
  (focus (rewrite [Aligned,Map.Link.iso_mul,Map.arr_comp,Map.arr_mul,h.eqn,k.eqn,
    Map.Link.src_mul,P.can.split]; rotate_left; exact Map.dom_all V.η l.iso.src; exact Map.dom_all V.η l.iso.tgt; exact Map.dom_all V.η m.iso.src; exact Map.dom_all V.η m.iso.tgt; exact Eq.trans (Map.tgt_split P.c l.src m.src) (Eq.symm (Eq.trans (src_mul l.iso m.iso) (Eq.trans (congrArg (fun x => x * m.iso.src) (Map.Link.src_iso l)) (congrArg (fun x => P.c.ob l.src * x) (Map.Link.src_iso m))))); exact Map.dom_all V.η (P.c.split l.src m.src).src; exact Map.dom_all V.η (P.c.split l.src m.src).tgt; exact Map.dom_all V.η (l.iso * m.iso).tgt; try with_reducible rfl))

theorem aligned_one (P : Adjustment W V) : P.Aligned 1 := by
  rw [Aligned,Map.Link.iso_one,Map.Link.src_one,P.can.unit]

theorem aligned_zero (P : Adjustment W V) : P.Aligned 0 := by
  have z {a : V.G.Arr} (t : a.tgt = 0) (x : V.G.El) : a x = 0 := by
    have h : a x ∈ (0 : V.G.Ob).full := by exact Cut.wt_mem (apply_mem a x) (Eq.mpr (congrArg (fun x => x.full ≤ full 0) t) (le_refl (full 0)))
    simpa using h
  refine Arr.ext (by exact Eq.trans (Eq.trans (V.η.src_arr (Map.Link.iso 0)) (congrArg (fun x => V.η.5 x) (Eq.trans (Map.Link.src_iso 0) (congrArg (fun x => P.c.5 x) (Map.Link.src_zero P.c))))) (Eq.symm (Eq.trans (src_i P (Map.Link.src 0)) (congrArg (fun x => V.η.5 (P.c.5 x)) (Map.Link.src_zero P.c))))) (by exact Eq.trans (Eq.trans (V.η.tgt_arr (Map.Link.iso 0)) (Eq.trans (congrArg (fun x => V.η.5 x) (Eq.trans (Map.Link.tgt_iso 0) (Map.Link.tgt_zero P.c))) (Map.ob_zero V.η))) (Eq.symm (Eq.trans (tgt_i P (Map.Link.src 0)) (Eq.trans (congrArg (fun x => P.g.5 x) (Eq.trans (congrArg (fun x => W.η.5 x) (Map.Link.src_zero P.c)) (Map.ob_zero W.η))) (Map.ob_zero P.g))))) (fun x => ?_)
  exact (z (by exact Eq.trans (V.η.tgt_arr (Map.Link.iso 0)) (Eq.trans (congrArg (fun x => V.η.5 x) (Eq.trans (Map.Link.tgt_iso 0) (Map.Link.tgt_zero P.c))) (Map.ob_zero V.η))) x).trans (z (by exact Eq.trans (tgt_i P (Map.Link.src 0)) (Eq.trans (congrArg (fun x => P.g.5 x) (Eq.trans (congrArg (fun x => W.η.5 x) (Map.Link.src_zero P.c)) (Map.ob_zero W.η))) (Map.ob_zero P.g))) x).symm
end Adjustment
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Normal.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Coh.Strict
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}
open Strict

theorem Normal.mul_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal (l.src * m.src) (l * m) := by
  apply normal (by exact Map.Link.src_mul l m) (h.aligned.mul k.aligned)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt * m.tgt) := by
    rw [← Map.Link.tgt_mul,← P.link_bundle,Map.Link.src_mul]
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [Strict.roof_mul nb]
  refine ⟨n * n',by exact Eq.trans (Eq.trans (Map.Link.src_mul n n') (Eq.trans (congrArg (fun x => x * n'.src) s) (congrArg (fun x => (Strict.roof l.src).src * x) s'))) (Eq.symm (src_mul (Strict.roof l.src) (Strict.roof m.src))),a.mul a',?_⟩
  (focus (rewrite [Map.Link.arr_mul,e,e', Map.Link.tgt_mul,Strict.roof_mul nb']; rotate_left; exact on_iff.mpr ⟨Eq.symm s, Strict.roof_tgt l.src⟩; exact on_iff.mpr ⟨Eq.symm s', Strict.roof_tgt m.src⟩; try with_reducible rfl))

theorem Normal.plus_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal ((Sheet.HasPlus.plus l.src m.src)) ((Sheet.HasPlus.plus l m)) := by
  apply normal (by exact Eq.refl (HasPlus.plus l m).src) (h.aligned.plus k.aligned)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [Strict.roof_plus]
  refine ⟨(Sheet.HasPlus.plus n n'),by exact Eq.trans (Eq.trans (Map.Link.src_plusP n n') (Eq.trans (congrArg (fun x => HasPlus.plus x n'.src) s) (congrArg (fun x => HasPlus.plus (Strict.roof l.src).src x) s'))) (Eq.symm (src_plusP (Strict.roof l.src) (Strict.roof m.src))),a.plus a',?_⟩
  (focus (rewrite [Map.Link.arr_plusP,e,e', Map.Link.tgt_plusP,Strict.roof_plus]; rotate_left; exact on_iff.mpr ⟨Eq.symm s, Strict.roof_tgt l.src⟩; exact on_iff.mpr ⟨Eq.symm s', Strict.roof_tgt m.src⟩; try with_reducible rfl))

theorem Normal.tag_src (h : P.Normal l.src l) (r : ℝ) :
    P.Normal (l.src.tag r) (l.tag r) := by
  apply normal (by exact Map.Link.src_tag l r) (h.aligned.tag r)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (Strict.roof l.tgt).src := by simpa using congrArg Arr.src e
  have u := (Strict.roof_tag l.src r).1
  have v := (Strict.roof_tag l.tgt r).1
  refine ⟨n.tag r,by exact Eq.trans (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => x.tag r) s)) (Eq.symm u),a.tag r,?_⟩
  rw [Map.Link.tgt_tag]
  have g := congrArg (n.arr (l.tag r)) (Strict.roof_tag l.src r).2
  (focus (rewrite [Map.Link.arr_comp _ (n.tag r),Map.Link.arr_enter_of,
    Map.Link.arr_comp _ l,e,Map.Link.arr_enter,
    ← (Strict.roof_tag l.tgt r).2,t] at g; rotate_left; exact on_iff.mpr ⟨Eq.symm s, Strict.roof_tgt l.src⟩; exact on_iff.mpr ⟨src_enter l.src r, Eq.trans (tgt_enter l.src r) (Eq.symm (Map.Link.src_tag l r))⟩; exact Eq.symm s; exact on_iff.mpr ⟨Eq.trans (src_enter (Strict.roof l.src).src r) (Eq.symm s), Eq.trans (tgt_enter (Strict.roof l.src).src r) (Eq.symm (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => x.tag r) s)))⟩; exact on_iff.mpr ⟨Eq.trans u (Eq.symm (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => x.tag r) s))), Eq.trans (Strict.roof_tgt (l.src.tag r)) (Eq.symm (Map.Link.src_tag l r))⟩; try with_reducible rfl))
  exact (epi_enter ..).cancel (by exact Eq.trans (tgt_enter (Strict.roof l.tgt).src r) (Eq.symm (Eq.trans (Map.Link.src_arr (Map.Link.tag n r) (Map.Link.tag l r) (Strict.roof (l.src.tag r))) (Eq.trans (Map.Link.tgt_tag n r) (congrArg (fun x => x.tag r) t))))) (by exact Eq.trans (tgt_enter (Strict.roof l.tgt).src r) (Eq.symm v)) g

theorem Normal.quot_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.quot U) (l.quot U) := by
  apply normal (by exact Map.Link.src_quot l (Map.dom_quot P.c l.dom U)) (h.aligned.quot u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.quot (l.cut U)) := by
    (focus (rewrite [← Map.Link.tgt_quot,← P.link_bundle,Map.Link.src_quot]; rotate_left; exact Map.dom_quot P.c l.dom U; exact Map.dom_quot P.c l.dom U; try with_reducible rfl))
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  rw [Strict.roof_quot u nb]
  refine ⟨n,by exact Eq.trans s (Eq.symm (src_comp (l.src.proj U) (Strict.roof l.src))),a,?_⟩
  (focus (rewrite [Map.Link.arr_comp _ l,e,Map.Link.arr_proj,Map.Link.tgt_quot,Strict.roof_quot _ nb']; rotate_left; exact Map.Link.cut_le_full l U; exact Map.dom_quot P.c l.dom U; exact Map.dom_quot P.c l.dom U; exact on_iff.mpr ⟨Eq.symm s, Strict.roof_tgt l.src⟩; exact on_iff.mpr ⟨Ob.src_proj l.src U, Eq.trans (Ob.tgt_proj l.src U) (Eq.symm (Map.Link.src_quot l (Map.dom_quot P.c l.dom U)))⟩; try with_reducible rfl))

theorem Normal.sub_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.sub U) (l.sub U) := by
  apply normal (by exact Map.Link.src_sub l (Map.dom_sub P.c l.dom U)) (h.aligned.sub u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.sub (l.cut U)) := by
    (focus (rewrite [← Map.Link.tgt_sub,← P.link_bundle,Map.Link.src_sub]; rotate_left; exact Map.dom_sub P.c l.dom U; exact Map.dom_sub P.c l.dom U; try with_reducible rfl))
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (Strict.roof l.tgt).src := by simpa using congrArg Arr.src e
  have z := congrArg Arr.src (Strict.roof_sub u nb)
  rw [src_comp,src_comp,src_incl] at z
  refine ⟨n.sub ((Strict.roof l.src).comap U),by exact Eq.trans (Eq.trans (Map.Link.src_sub n (Map.dom_sub P.c n.dom ((Strict.roof l.src).comap U))) (congrArg (fun x => x.sub ((Strict.roof l.src).comap U)) s)) (Eq.symm z),a.sub (by exact le_trans (comap_le_full (Strict.roof l.src) U) (Eq.mpr (congrArg (fun x => (Strict.roof l.src).src.full ≤ x.full) s) (le_refl (Strict.roof l.src).src.full))),?_⟩
  (focus (rewrite [Map.Link.tgt_sub]; rotate_left; exact Map.dom_sub P.c l.dom U; try with_reducible rfl))
  have g := congrArg ((n.sub ((Strict.roof l.src).comap U)).arr l) (Strict.roof_sub u nb)
  (focus (rewrite [Map.Link.arr_comp _ (l.sub U),Map.Link.arr_incl,
    Map.Link.arr_comp _ n,Map.Link.arr_incl_of,Map.Link.cut_comap _ l,e,t,
    ← Strict.roof_sub _ nb'] at g; rotate_left; exact Map.Link.cut_le_full l U; exact on_iff.mpr ⟨Eq.symm s, Strict.roof_tgt l.src⟩; exact Eq.symm s; exact Map.dom_sub P.c (Map.dom_all P.c (Strict.roof l.src).src) ((Strict.roof l.src).comap U); exact on_iff.mpr ⟨Eq.trans (src_incl (Strict.roof l.src).src ((Strict.roof l.src).comap U)) (Eq.symm (Eq.trans (Map.Link.src_sub n (Map.dom_sub P.c n.dom ((Strict.roof l.src).comap U))) (congrArg (fun x => x.sub ((Strict.roof l.src).comap U)) s))), Eq.trans (tgt_incl (Strict.roof l.src).src ((Strict.roof l.src).comap U)) (Eq.symm s)⟩; exact on_iff.mpr ⟨Eq.symm s, Strict.roof_tgt l.src⟩; exact Map.dom_sub P.c l.dom U; exact on_iff.mpr ⟨Eq.trans z (Eq.symm (Eq.trans (Map.Link.src_sub n (Map.dom_sub P.c n.dom ((Strict.roof l.src).comap U))) (congrArg (fun x => x.sub ((Strict.roof l.src).comap U)) s))), Eq.trans (Strict.roof_tgt (l.src.sub U)) (Eq.symm (Map.Link.src_sub l (Map.dom_sub P.c l.dom U)))⟩; exact on_iff.mpr ⟨Eq.trans (src_incl l.src U) (Eq.symm (Map.Link.src_sub l (Map.dom_sub P.c l.dom U))), tgt_incl l.src U⟩; try with_reducible rfl))
  exact (mono_incl ..).cancel (by exact Eq.trans (Eq.trans (Map.Link.tgt_arr (Map.Link.sub n ((Strict.roof l.src).comap U)) (Map.Link.sub l U) (Strict.roof (l.src.sub U))) (Map.Link.tgt_sub l (Map.dom_sub P.c l.dom U))) (Eq.symm (src_incl l.tgt (l.cut U)))) (by exact Eq.trans (Strict.roof_tgt (l.tgt.sub (l.cut U))) (Eq.symm (src_incl l.tgt (l.cut U)))) g
variable (P) (A B : W.C.Ob)

theorem normal_src : P.Normal (P.link A).src (P.link A) := by
  rw [src_link]
  exact P.normal_link A

theorem link_zero : P.link 0 = 0 :=
  P.eq_link_bundle (by exact Eq.refl (Map.Link.src 0)) P.aligned_zero W.bundle_zero

theorem link_one : P.link 1 = 1 :=
  P.eq_link_bundle (by exact Map.Link.src_one P.c) P.aligned_one W.bundle_one

theorem link_mul : P.link (A * B) = P.link A * P.link B := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).mul_src (P.normal_src B)

theorem link_plus : P.link ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (P.link A) (P.link B)) := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).plus_src (P.normal_src B)

theorem link_tag (r) : P.link (A.tag r) = (P.link A).tag r := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).tag_src r

theorem link_sub {U} (u : U ≤ A.full) : P.link (A.sub U) = (P.link A).sub U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).sub_src (U := U) (by exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (src_link P A)) (le_refl A.full)))

theorem link_quot {U} (u : U ≤ A.full) : P.link (A.quot U) = (P.link A).quot U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).quot_src (U := U) (by exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (src_link P A)) (le_refl A.full)))
end Adjustment
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Add.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace Label
variable {W : Coh} [Std W]

theorem solve (m n : W.η.Link) (p : W.C.Arr)
    (t : (Sheet.Arr.On p n.src m.src)) (e : p.Epi) (b : W.Bundle n.src) :
    ∃ x : Label W, ∃ f, Comp x.l m f ∧
      (¬ W.Bundle x.l.src → ∀ (z : Label W) g, Comp z.l n g →
        x.top = z ∧ (Sheet.Arr.comp f x.p) = (Sheet.Arr.comp p g)) := by
  obtain ⟨z,g,h⟩ := exists_bundle n b
  have tg := h.on
  have ig := h.iso
  obtain ⟨x,f,hf,s⟩ := rename m z ((Sheet.Arr.comp p g)) (by exact on_iff.mpr ⟨Eq.trans (src_comp p g) (on_iff.mp tg).left, Eq.trans (tgt_comp p g) (on_iff.mp t).right⟩) (h.bundle.mpr b) (by exact Epi.comp e (Iso.epi ig) (Eq.trans (on_iff.mp tg).right (Eq.symm (on_iff.mp t).left)))
  refine ⟨x, f, hf, fun nb z' g' h' => ?_⟩
  obtain ⟨rfl,rfl⟩ := comp_unique h h' (fun nh => (nh b).elim)
  exact s (hf.bundle.not.mp nb)

instance : Zero (Label W) := ⟨(exists_label (W := W) 0).choose⟩

theorem cmp_zero : ∃ f, Comp (0 : Label W).l 0 f :=
  (exists_label _).choose_spec

structure Solution (m n : W.η.Link) (p : W.C.Arr) where
  x : Label W
  f : W.C.Arr
  cmp : Comp x.l m f
  roof : ¬ W.Bundle x.l.src → ∀ (z : Label W) g, Comp z.l n g →
      x.top = z ∧ (Sheet.Arr.comp f x.p) = (Sheet.Arr.comp p g)

def solution (m n : W.η.Link) (p : W.C.Arr)
    (t : (Sheet.Arr.On p n.src m.src)) (e : p.Epi) (b : W.Bundle n.src) :
    Solution m n p where
  x := (solve m n p t e b).choose
  f := (solve m n p t e b).choose_spec.choose
  cmp := (solve m n p t e b).choose_spec.choose_spec.1
  roof := (solve m n p t e b).choose_spec.choose_spec.2
variable (x y : Label W)

def addSolution :
    Solution ((Sheet.HasPlus.plus x.l y.l)) ((Sheet.HasPlus.plus x.top.l y.top.l)) ((Sheet.HasPlus.plus x.p y.p)) :=
  solution _ _ _ (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_plusP x.p y.p) (Eq.trans (congrArg (fun x => HasPlus.plus x y.p.src) (src_p x)) (congrArg (fun x_1 => HasPlus.plus x.top.l.src x_1) (src_p y)))) (Eq.symm (Map.Link.src_plusP x.top.l y.top.l)), Eq.trans (Eq.trans (tgt_plusP x.p y.p) (Eq.trans (congrArg (fun x => HasPlus.plus x y.p.tgt) (tgt_p x)) (congrArg (fun x_1 => HasPlus.plus x.l.src x_1) (tgt_p y)))) (Eq.symm (Map.Link.src_plusP x.l y.l))⟩) (x.epi.plus y.epi) <| by
    rw [Map.Link.src_plusP, Std.plus]
    exact ⟨x.bundle_top,y.bundle_top⟩

instance : HasPlus (Label W) := ⟨fun x y => (addSolution x y).x⟩

def addator := (addSolution x y).f

theorem cmp_addator : Comp ((Sheet.HasPlus.plus x y)).l ((Sheet.HasPlus.plus x.l y.l)) (addator x y) :=
  (addSolution x y).cmp

theorem src_addator : (addator x y).src = ((Sheet.HasPlus.plus x y)).l.src :=
  (cmp_addator x y).on.src

theorem tgt_addator : (addator x y).tgt = (Sheet.HasPlus.plus x.l.src y.l.src) :=
  ((cmp_addator x y).on.tgt).trans (Map.Link.src_plusP ..)

theorem iso_addator : (addator x y).Iso := (cmp_addator x y).iso

theorem roof_add :
    ((Sheet.HasPlus.plus x y)).top = (Sheet.HasPlus.plus x.top y.top) ∧
    (Sheet.Arr.comp (addator x y) (((Sheet.HasPlus.plus x y)).p)) = (Sheet.Arr.comp (((Sheet.HasPlus.plus x.p y.p))) (addator x.top y.top)) := by
  by_cases b : W.Bundle ((Sheet.HasPlus.plus x y)).l.src
  · have h := (cmp_addator x y).bundle.mp b
    rw [Map.Link.src_plusP, Std.plus] at h
    (focus (rewrite [top_eq b, top_eq h.1, top_eq h.2, p_eq b, p_eq h.1, p_eq h.2,
      comp_id, id_plus_id, id_comp]; rotate_left; exact tgt_addator x y; exact src_addator x y; try with_reducible rfl))
    exact ⟨rfl,rfl⟩
  exact (addSolution x y).roof b _ _ (cmp_addator ..)
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- Cat.ElCopy.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob

structure ElCopy (C D : Sheet) where
  ob : C.Ob → D.Ob
  el : C.Ob → C.El →+ D.El
  split : C.Ob → C.Ob → D.Arr
  el_mem {X x} : x ∈ Ob.full X → el X x ∈ (ob X).full
  inj {X x y} : x ∈ Ob.full X → y ∈ X.full → el X x = el X y → x = y
  surj {X y} : y ∈ (ob X).full → ∃ x ∈ X.full, el X x = y
  adm {X U} : U ≤ Ob.full X → D.adm (U.sg.map (el X))
  on_split (X Y) : (Sheet.Arr.On (split X Y) (ob ((Sheet.HasPlus.plus X Y))) ((Sheet.HasPlus.plus (ob X) (ob Y))))
  iso_split (X Y) : (split X Y).Iso
  zip {X Y x y} : x ∈ Ob.full X → y ∈ Ob.full Y →
    split X Y (el ((Sheet.HasPlus.plus X Y)) (X.zip Y x y)) = (ob X).zip (ob Y) (el X x) (el Y y)
namespace ElCopy
variable {C D : Sheet} (r : ElCopy C D)
  {X Y : C.Ob} {U V : C.Cut} {x : C.El} {y : D.El}

def piece (X : C.Ob) (U : C.Cut) : D.Cut :=
  ⟨_, r.adm (inf_le_right (a := U) (b := X.full))⟩

theorem sg_piece (hu : U ≤ X.full) :
    (r.piece X U).sg = U.sg.map (r.el X) :=
  (congrArg (fun V => (Cut.sg V).map (r.el X)) (inf_of_le_left hu))

theorem mem_piece (hu : U ≤ X.full) :
    y ∈ r.piece X U ↔ ∃ x ∈ U, r.el X x = y := by
  change y ∈ (r.piece X U).sg ↔ _
  rw [r.sg_piece hu]
  rfl

theorem el_mem_piece (hx : x ∈ X.full) :
    r.el X x ∈ r.piece X U ↔ x ∈ U := by
  refine ⟨?_, fun h => ⟨x,⟨h,hx⟩,rfl⟩⟩
  rintro ⟨x', ⟨h₁,h₂⟩, e⟩
  exact r.inj h₂ hx e ▸ h₁

theorem piece_le (X U) : r.piece X U ≤ (r.ob X).full := by
  rintro _ ⟨x,hx,rfl⟩
  exact r.el_mem hx.2

theorem piece_bot (X) : r.piece X ⊥ = ⊥ :=
  Cut.sg_injective ((r.sg_piece (X := X) bot_le).trans (AddSubgroup.map_bot _))

def cut : C.Cut → D.Cut := Cut.extend r.piece

theorem cut_piece (hu : U ≤ X.full) :
    r.cut U = r.piece X U :=
  Cut.extend_single _ r.piece_bot _ hu

theorem cut_le (hu : U ≤ X.full) : r.cut U ≤ (r.ob X).full := by
  rw [r.cut_piece hu]; exact r.piece_le ..

theorem mem_cut (hu : U ≤ X.full) :
    y ∈ r.cut U ↔ ∃ x ∈ U, r.el X x = y := by
  rw [r.cut_piece hu, r.mem_piece hu]

theorem el_mem_cut (hu : U ≤ X.full) (hx : x ∈ X.full) :
    r.el X x ∈ r.cut U ↔ x ∈ U := by rw [r.cut_piece hu, r.el_mem_piece hx]

theorem cut_ext {P Q : D.Cut} (hp : P ≤ (r.ob X).full) (hq : Q ≤ (r.ob X).full)
    (h : ∀ x ∈ X.full, r.el X x ∈ P ↔ r.el X x ∈ Q) : P = Q := by
  refine Sheet.Cut.ext fun y => ?_
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := r.surj (hp hy)
    exact (h x hx).mp hy
  · intro hy
    obtain ⟨x,hx,rfl⟩ := r.surj (hq hy)
    exact (h x hx).mpr hy

theorem exists_arr {f : C.Arr} (hf : (Sheet.Arr.On f X Y)) :
    ∃ g, ((Sheet.Arr.On g (r.ob X) (r.ob Y))) ∧ ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x) := by
  let P := (r.split X Y).map (r.cut f.graph)
  have hP {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) ∈ P ↔ f x = y := by
    have hz : r.el ((Sheet.HasPlus.plus X Y)) (X.zip Y x y) ∈ (r.split X Y).src.full := by
      rw [(r.on_split X Y).src]; exact r.el_mem (zip_memP ..)
    rw [← r.zip hx hy, (r.iso_split X Y).mono.apply_mem_map_iff hz,
        r.el_mem_cut (X := (Sheet.HasPlus.plus X Y)) hf.graph_le_full (zip_memP ..), hf.zip_mem_graph hy]
  have hle : P ≤ ((Sheet.HasPlus.plus (r.ob X) (r.ob Y))).full := by
    rw [← (r.on_split X Y).tgt]
    exact map_le_full ..
  obtain ⟨g,hg,eg⟩ := Ob.exists_arr _ _ hle (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := r.surj hz
    have hfx := hf.apply_mem x
    refine ⟨r.el Y (f x), ⟨r.el_mem hfx, (hP hx hfx).mpr rfl⟩, ?_⟩
    rintro z ⟨hz,he⟩
    obtain ⟨y,hy,rfl⟩ := r.surj hz
    rw [(hP hx hy).mp he])
  refine ⟨g,hg, fun x hx => ?_⟩
  have hfx := hf.apply_mem x
  rw [← hg.zip_mem_graph (r.el_mem hfx), eg, hP hx hfx]

def arr (f : C.Arr) : D.Arr := (r.exists_arr f.on_self).choose

theorem arr_on {f : C.Arr} (hf : (Sheet.Arr.On f X Y)) :
    (Sheet.Arr.On (r.arr f) (r.ob X) (r.ob Y)) := by
  rw [← hf.src, ← hf.tgt]
  exact (r.exists_arr f.on_self).choose_spec.1

theorem src_arr (f) : (r.arr f).src = r.ob f.src := (r.arr_on f.on_self).src

theorem tgt_arr (f) : (r.arr f).tgt = r.ob f.tgt := (r.arr_on f.on_self).tgt

theorem arr_el {f : C.Arr} (hf : (Sheet.Arr.On f X Y)) (hx : x ∈ X.full) :
    r.arr f (r.el X x) = r.el Y (f x) := by
  rcases hf with ⟨rfl,rfl⟩
  exact (r.exists_arr f.on_self).choose_spec.2 _ hx

theorem arr_eq {f : C.Arr} (hf : (Sheet.Arr.On f X Y)) {g : D.Arr}
    (hg : (Sheet.Arr.On g (r.ob X) (r.ob Y)))
    (h : ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x)) : r.arr f = g := by
  refine (r.arr_on hf).ext hg fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := r.surj hy
  rw [r.arr_el hf hx, h x hx]

def F : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := r.ob
  arr := r.arr
  src_arr := r.src_arr
  tgt_arr := r.tgt_arr
  arr_id' X _ := by
    refine r.arr_eq (X := X) (Y := X) (by exact on_iff.mpr ⟨src_id X, tgt_id X⟩) (by exact on_iff.mpr ⟨src_id (r.ob X), tgt_id (r.ob X)⟩) fun x hx => ?_
    rw [id_apply hx, id_apply (r.el_mem hx)]
  arr_add' f g hp _ _ := by
    refine r.arr_eq (X := g.src) (Y := g.tgt) (by exact on_iff.mpr ⟨Eq.trans (src_add f g) (par_iff.mp hp).left, Eq.trans (tgt_add f g) (par_iff.mp hp).right⟩) (by exact on_iff.mpr ⟨Eq.trans (src_add (r.arr f) (r.arr g)) (Eq.trans (src_arr r f) (congrArg (fun x => r.1 x) (par_iff.mp hp).left)), Eq.trans (tgt_add (r.arr f) (r.arr g)) (Eq.trans (tgt_arr r f) (congrArg (fun x => r.1 x) (par_iff.mp hp).right))⟩) fun x hx => ?_
    (focus (rewrite [add_apply, r.arr_el hp hx, r.arr_el g.on_self hx, add_apply, map_add]; rotate_left; exact par_iff.mpr ⟨(par_iff.mp hp).left, (par_iff.mp hp).right⟩; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_arr r f) (congrArg (fun x => r.1 x) (par_iff.mp hp).left)) (Eq.symm (src_arr r g)), Eq.trans (Eq.trans (tgt_arr r f) (congrArg (fun x => r.1 x) (par_iff.mp hp).right)) (Eq.symm (tgt_arr r g))⟩; try with_reducible rfl))
  arr_comp' g f mid _ _ _ := by
    have hf : (Sheet.Arr.On f f.src g.src) := by exact on_iff.mpr ⟨Eq.refl f.src, mid⟩
    refine r.arr_eq (X := f.src) (Y := g.tgt) (by exact on_iff.mpr ⟨src_comp g f, tgt_comp g f⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp (r.arr g) (r.arr f)) (src_arr r f), Eq.trans (tgt_comp (r.arr g) (r.arr f)) (tgt_arr r g)⟩) fun x hx => ?_
    rw [comp_apply, r.arr_el hf hx, r.arr_el g.on_self (hf.apply_mem _), comp_apply]

instance : r.F.Total where all _ := trivial

theorem cut_sup (U V) : r.cut (U ⊔ V) = r.cut U ⊔ r.cut V := by
  refine Cut.extend_sup _ r.piece_bot (fun X U V hu hv => Cut.sg_injective ?_) _ _
  rw [r.sg_piece (sup_le hu hv)]
  change (U.sg ⊔ V.sg).map (r.el X) = (r.piece X U).sg ⊔ (r.piece X V).sg
  rw [r.sg_piece hu, r.sg_piece hv, AddSubgroup.map_sup]

theorem cut_inf (hu : U ≤ X.full) (hv : V ≤ X.full) :
    r.cut (U ⊓ V) = r.cut U ⊓ r.cut V := by
  have h := (inf_le_left (b := V)).trans hu
  refine r.cut_ext (r.cut_le h) (inf_le_left.trans (r.cut_le hu)) fun x hx => ?_
  rw [r.el_mem_cut h hx, Cut.mem_inf, Cut.mem_inf,
      r.el_mem_cut hu hx, r.el_mem_cut hv hx]

theorem cut_map (f : C.Arr) (hu : U ≤ f.src.full) :
    r.cut (f.map U) = (r.arr f).map (r.cut U) := by
  refine Sheet.Cut.ext fun y => ?_
  rw [r.mem_cut (map_le_full f U)]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_, (r.el_mem_cut hu (hu hx)).mpr hx, r.arr_el f.on_self (hu hx)⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (r.mem_cut hu).mp hz
    exact ⟨_, f.mem_map_of_mem hx, (r.arr_el f.on_self (hu hx)).symm⟩

theorem cut_comap (f : C.Arr) (hu : U ≤ f.tgt.full) :
    r.cut (f.comap U) = (r.arr f).comap (r.cut U) := by
  refine r.cut_ext (r.cut_le (comap_le_full f U)) (by exact le_trans (comap_le_full (r.arr f) (r.cut U)) (Eq.mpr (congrArg (fun x => x.full ≤ (r.ob f.src).full) (src_arr r f)) (le_refl (r.ob f.src).full))) fun x hx => ?_
  rw [r.el_mem_cut (comap_le_full f U) hx, mem_comap, mem_comap, r.src_arr,
      r.arr_el f.on_self hx, r.el_mem_cut hu (apply_mem ..),
      and_iff_right hx, and_iff_right (r.el_mem hx)]

instance : r.F.PP where
  cut := r.cut
  bot := Cut.extend_bot _
  sup := r.cut_sup
  full _ _ := le_antisymm (r.cut_le le_rfl)
    (fun _ hy => (r.mem_cut le_rfl).mpr (r.surj hy))
  inf _ _ _ _ := r.cut_inf
  map f _ _ _ := r.cut_map f
  comap f _ _ _ := r.cut_comap f

instance : r.F.Reflects where
  le_of := by
    intro X d U V hu hv h x hx
    exact
      (r.el_mem_cut hv (hu hx)).mp (h ((r.el_mem_cut hu (hu hx)).mpr hx))

theorem embeds (h : ∀ X V, V ≤ (r.ob X).full →
    ∃ U, U ≤ X.full ∧ ∀ x ∈ X.full, x ∈ U ↔ r.el X x ∈ V) :
    r.F.Embeds where
  cut_surj X _ V hv := by
    obtain ⟨U,hu,e⟩ := h X V hv
    exact ⟨U,hu, r.cut_ext (r.cut_le hu) hv fun x hx =>
      (r.el_mem_cut hu hx).trans (e x hx)⟩

theorem F_fst (X Y) :
    r.F.arr (X.fst Y) = (Sheet.Arr.comp ((r.ob X).fst (r.ob Y)) (r.split X Y)) := by
  have := r.on_split X Y
  refine r.arr_eq (X := (Sheet.HasPlus.plus X Y)) (Y := X) (by exact on_iff.mpr ⟨src_fstP X Y, tgt_fst X Y⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp ((r.ob X).fst (r.ob Y)) (r.split X Y)) (on_iff.mp this).left, Eq.trans (tgt_comp ((r.ob X).fst (r.ob Y)) (r.split X Y)) (tgt_fst (r.ob X) (r.ob Y))⟩) fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, fst_zip, fst_zip, id_apply hx, id_apply (r.el_mem hx)]

theorem F_snd (X Y) :
    r.F.arr (X.snd Y) = (Sheet.Arr.comp ((r.ob X).snd (r.ob Y)) (r.split X Y)) := by
  have := r.on_split X Y
  refine r.arr_eq (X := (Sheet.HasPlus.plus X Y)) (Y := Y) (by exact on_iff.mpr ⟨src_sndP X Y, tgt_snd X Y⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp ((r.ob X).snd (r.ob Y)) (r.split X Y)) (on_iff.mp this).left, Eq.trans (tgt_comp ((r.ob X).snd (r.ob Y)) (r.split X Y)) (tgt_snd (r.ob X) (r.ob Y))⟩) fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, snd_zip, snd_zip, id_apply hy, id_apply (r.el_mem hy)]

theorem strictAdd (h₀ : r.ob 0 = 0)
    (hs : ∀ X Y, r.split X Y = ((Sheet.HasPlus.plus (r.ob X) (r.ob Y))).id) :
    r.F.StrictAdd where
  zero := h₀
  fst X Y _ _ := by rw [F_fst, hs, comp_id (by exact src_fstP (r.ob X) (r.ob Y))]; rfl
  snd X Y _ _ := by rw [F_snd, hs, comp_id (by exact src_sndP (r.ob X) (r.ob Y))]; rfl

theorem F_arr_el {f : C.Arr} (hf : (Sheet.Arr.On f X Y)) (hx : x ∈ X.full) :
    r.F.arr f (r.el X x) = r.el Y (f x) := r.arr_el hf hx

theorem F_mem_cut (hu : U ≤ X.full) :
    y ∈ r.F.cut U ↔ ∃ x ∈ U, r.el X x = y := r.mem_cut hu
end ElCopy
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Labels

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Strict/Alias
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

theorem bot_of_mono {C : Sheet} {X Y} {f : C.Arr}
    (t : Arr.On f X Y) (m : f.Mono) (h : Y.full = ⊥) : X.full = ⊥ := by
  have z : f.map X.full ≤ Y.full := by rw [← t.tgt]; exact map_le_full ..
  rw [h, le_bot_iff, ← f.map_bot] at z
  exact (m.map_inj (by rw [t.src]) bot_le).mp z

namespace New
open Label

variable (W : Coh) [Std W]

def relabel : W.C.Relabel (Label W) where
  ob x := x.l.src
  zero := 0
  plus x y := HasPlus.plus x y
  split := Label.addator
  full_zero := by
    obtain ⟨f,h⟩ := cmp_zero (W := W)
    exact bot_of_mono h.on h.iso.mono (by simp)
  on_split _ _ := ⟨Label.src_addator ..,Label.tgt_addator ..⟩
  iso_split _ _ := Label.iso_addator ..

def D : Sheet := (relabel W).sheet
def J : (D W).Map W.C := (relabel W).F

instance : (J W).Total := inferInstanceAs (relabel W).F.Total
instance : (J W).PP := inferInstanceAs (relabel W).F.PP

instance : (J W).IsEquiv := by
  apply (relabel W).isEquiv
  intro Y
  obtain ⟨x,f,h⟩ := exists_label (W.η.link Y)
  exact ⟨x,f,⟨h.on.src, by rw [h.on.tgt,Map.src_link _ (W.η.dom_all _)]⟩,h.iso⟩

variable {W}

def lab (X : (D W).Ob) : Label W := X
def obj (x : Label W) : (D W).Ob := x

theorem lab_obj (x : Label W) : lab (obj x) = x := rfl
theorem obj_lab (X : (D W).Ob) : obj (lab X) = X := rfl

variable (X Y : (D W).Ob)

theorem lab_add : lab (HasPlus.plus X Y) = HasPlus.plus (lab X) (lab Y) := rfl
theorem J_ob : (J W).ob X = (lab X).l.src := rfl

theorem J_fst :
    (J W).arr (X.fst Y) =
    Arr.comp ((lab X).l.src.fst (lab Y).l.src) (Label.addator (lab X) (lab Y)) :=
  (relabel W).F_fst X Y

theorem J_snd :
    (J W).arr (X.snd Y) =
    Arr.comp ((lab X).l.src.snd (lab Y).l.src) (Label.addator (lab X) (lab Y)) :=
  (relabel W).F_snd X Y

theorem J_addator : (J W).addator X Y = Label.addator (lab X) (lab Y) := by
  apply tgt_plus_ext (X := (J W).ob X) (Y := (J W).ob Y) ((J W).tgt_addator ..) (Label.tgt_addator ..)
  · rw [(J W).fst_addator, J_fst, J_ob, J_ob]; rfl
  · rw [(J W).snd_addator, J_snd, J_ob, J_ob]; rfl

def roof : (D W).Arr := (J W).liftArr (obj (lab X).top) X (lab X).p

theorem src_roof : (roof X).src = obj (lab X).top := Map.src_liftArr ..
theorem tgt_roof : (roof X).tgt = X := Map.tgt_liftArr ..

theorem J_roof : (J W).arr (roof X) = (lab X).p :=
  (J W).arr_liftArrT (lab X).on

theorem roof_src : W.Bundle ((J W).ob (roof X).src) := by
  rw [src_roof, J_ob, lab_obj]
  exact (lab X).bundle_top

theorem roof_epi : (roof X).Epi := by
  rw [← (J W).epi_arr_iffT, J_roof]
  exact (lab X).epi

theorem roof_id (b : W.Bundle ((J W).ob X)) : roof X = X.id := by
  rw [J_ob] at b
  have : obj (lab X).top = X := by rw [top_eq b, obj_lab]
  apply ((J W).arr_injT ⟨(src_roof X).trans this,tgt_roof X⟩).mp
  rw [J_roof,p_eq b,Map.arr_idT,J_ob]

theorem roof_add : roof (HasPlus.plus X Y) = HasPlus.plus (roof X) (roof Y) := by
  obtain ⟨e,s⟩ := Label.roof_add (lab X) (lab Y)
  have : obj (lab (HasPlus.plus X Y)).top = HasPlus.plus (obj (lab X).top) (obj (lab Y).top) := congrArg obj e
  apply ((J W).arr_injT ⟨(src_roof _).trans (this.trans (congrArg₂ HasPlus.plus (src_roof X) (src_roof Y)).symm),by rw [tgt_roof]; exact (congrArg₂ HasPlus.plus (tgt_roof X) (tgt_roof Y)).symm⟩).mp
  have h := (J W).addator_plusT (roof X) (roof Y)
  rw [tgt_roof, tgt_roof] at h
  apply ((J W).iso_addatorT X Y).mono.cancel
    (by rw [Map.tgt_arr,tgt_roof,Map.src_addator]) (by rw [Map.tgt_arr,Map.src_addator]; exact congrArg (J W).ob (congrArg₂ HasPlus.plus (tgt_roof X) (tgt_roof Y)))
  rw [h, J_roof, J_roof, J_roof, J_addator, J_addator, src_roof, src_roof, lab_add,
    lab_obj, lab_obj, s]

def generic (f : (D W).Arr) : W.G.Arr :=
  (lab f.src).l.arr (lab f.tgt).l ((J W).arr f)

theorem generic_fst :
    generic (X.fst Y) = (lab X).l.tgt.fst (lab Y).l.tgt := by
  have c := cmp_addator (lab X) (lab Y)
  rw [generic, J_fst, src_fst, tgt_fst, show lab (Ob.plus X Y) = HasPlus.plus (lab X) (lab Y) from rfl,
    Map.Link.arr_comp _ _ _ c.on ⟨src_fst ..,tgt_fst ..⟩, Map.Link.arr_fst, c.eq, c.tgt]; exact comp_id rfl

theorem generic_snd :
    generic (X.snd Y) = (lab X).l.tgt.snd (lab Y).l.tgt := by
  have c := cmp_addator (lab X) (lab Y)
  rw [generic, J_snd, src_snd, tgt_snd, show lab (Ob.plus X Y) = HasPlus.plus (lab X) (lab Y) from rfl,
    Map.Link.arr_comp _ _ _ c.on ⟨src_snd ..,tgt_snd ..⟩, Map.Link.arr_snd, c.eq, c.tgt]; exact comp_id rfl

theorem generic_zero : (lab (0 : (D W).Ob)).l.tgt = 0 := by
  obtain ⟨f,h⟩ := cmp_zero (W := W)
  exact h.tgt.trans (Map.Link.tgt_zero _)

theorem compare {f : (D W).Arr} (i : f.Iso)
    (g : generic f = (lab f.src).l.tgt.id)
    (q : ¬W.Bundle ((J W).ob f.src) → Arr.comp f (roof f.src) = roof f.tgt) :
    f = f.src.id := by
  have c : Comp (lab f.src).l (lab f.tgt).l ((J W).arr f) := ⟨⟨(J W).src_arr _,(J W).tgt_arr _⟩, (J W).iso_arrT i, g⟩
  obtain ⟨e,s⟩ := Label.compare c (fun nb => by
    have h := q nb
    constructor
    · simpa only [src_comp, src_roof, lab_obj] using
        congrArg (fun a => lab a.src) h
    · rw [← J_roof, ← Map.arr_compT _ (tgt_roof _), h, J_roof])
  have : f.src = f.tgt := congrArg obj e
  apply ((J W).arr_injT (f := f) (g := f.src.id) ⟨rfl,this.symm⟩).mp
  rw [s, Map.arr_idT,J_ob]

theorem rename {p : (D W).Arr} {i : W.G.Arr}
    (e : p.Epi) (b : W.Bundle ((J W).ob p.src))
    (hi : i.Iso) (s : i.src = (lab p.tgt).l.tgt) :
    ∃ f : (D W).Arr, f.src = p.tgt ∧ f.Iso ∧ generic f = i ∧
      (¬W.Bundle ((J W).ob p.tgt) → Arr.comp f p = roof f.tgt) := by
  let m : W.η.Link := ⟨(lab p.tgt).l.src, i.tgt, W.η.dom_all _,
    Arr.comp i (lab p.tgt).l.iso, ⟨Map.Link.src_iso _, rfl⟩, hi.comp (lab p.tgt).l.isIso ((Map.Link.tgt_iso _).trans s.symm)⟩
  have ms : m.src = (lab p.tgt).l.src := rfl
  obtain ⟨x,k,c,r⟩ := Label.rename m (lab p.src) ((J W).arr p)
    ⟨(J W).src_arr _, (J W).tgt_arr _⟩ b ((J W).epi_arrT e)
  have t := c.inv.on
  obtain ⟨f,u,h⟩ := (J W).arr_surjT (X := p.tgt) (Y := obj x)
    (g := k.inv) (by rw [J_ob,J_ob,lab_obj,← ms]; exact t)
  refine ⟨f,u.src,?_,?_,?_⟩
  · rw [← (J W).iso_arr_iffT, h]
    exact c.inv.iso
  · rw [generic, h, u.src, u.tgt, lab_obj]
    exact Map.Link.arr_eq _ _ (t.src.trans ms) s c.inv.iso_sq.symm

  · intro nb
    obtain ⟨a,q⟩ := r nb
    have : obj (lab f.tgt).top = p.src := by rw [u.tgt,lab_obj,a,obj_lab]
    apply ((J W).arr_injT ⟨(src_comp ..).trans ((this.symm.trans (src_roof _).symm)), (tgt_comp ..).trans (tgt_roof _).symm⟩).mp
    have tk := c.on
    rw [Map.arr_compT _ u.src.symm,h,← q,← comp_assoc,c.iso.inv_comp,id_comp (x.on.tgt.trans c.on.src.symm),J_roof,u.tgt,lab_obj]

end New
end Conjectures.Bsd.SeedC03.Coh.SF
end

end

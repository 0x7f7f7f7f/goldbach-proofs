import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Replacement

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Strict/Labels
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

variable (W : Coh)

class Std : Prop where
  sub {X Y} {f : W.C.Arr} (h : Arr.On f X Y) : f.Mono → W.Bundle Y → W.Bundle X
  faithful {f g : W.C.Arr} :
    f.Par g → W.Bundle f.tgt → W.η.arr f = W.η.arr g → f = g
  plus (X Y) : W.Bundle (HasPlus.plus X Y) ↔ W.Bundle X ∧ W.Bundle Y
  of_zero {X : W.C.Ob} : X.full = ⊥ → W.Bundle X
  of_mul {X Y} : W.Bundle (X * Y) → (X * Y).full ≠ ⊥ → W.Bundle X ∧ W.Bundle Y

variable {W}

theorem bundle_iso [Std W] {X Y} {f : W.C.Arr}
    (h : Arr.On f X Y) (i : f.Iso) : W.Bundle X ↔ W.Bundle Y :=
  ⟨Std.sub ⟨(src_inv _).trans h.tgt,(tgt_inv _).trans h.src⟩ i.inv.mono, Std.sub h i.mono⟩

structure Comp (l m : W.η.Link) (f : W.C.Arr) : Prop where
  on : Arr.On f l.src m.src
  iso : f.Iso
  eq : l.arr m f = l.tgt.id

namespace Comp

variable {l m n : W.η.Link} {f g : W.C.Arr}

theorem refl (l : W.η.Link) : Comp l l l.src.id :=
  ⟨⟨rfl,rfl⟩, iso_id _, Map.Link.arr_id _⟩

theorem tgt (h : Comp l m f) : l.tgt = m.tgt := by
  simpa using congrArg Arr.tgt h.eq.symm

theorem inv (h : Comp l m f) : Comp m l f.inv := by
  have t := h.on
  refine ⟨⟨(src_inv _).trans t.tgt,(tgt_inv _).trans t.src⟩, h.iso.inv, ?_⟩
  rw [Map.Link.arr_inv _ _ t h.iso, h.eq, h.tgt]
  exact Iso.inv_eq_of_right (iso_id _) rfl (id_comp rfl)

theorem trans (h : Comp l m f) (k : Comp m n g) : Comp l n (Arr.comp g f) := by
  have t := h.on
  have s := k.on
  have i := h.iso
  have j := k.iso
  exact ⟨s.comp t, j.comp i (t.tgt.trans s.src.symm), by rw [Map.Link.arr_comp _ _ _ t s, k.eq, h.eq, h.tgt, id_comp (tgt_id _)]⟩

theorem bundle [Std W] (h : Comp l m f) : W.Bundle l.src ↔ W.Bundle m.src :=
  bundle_iso h.on h.iso

theorem iso_sq (h : Comp l m f) : Arr.comp m.iso (W.η.arr f) = l.iso := by
  rw [← l.arr_iso m h.on.src, h.eq, id_comp l.iso_on.tgt]

theorem unique [Std W] (h : Comp l m f) (k : Comp l m g)
    (b : W.Bundle m.src) : f = g := by
  have t := h.on
  have s := k.on
  refine Std.faithful (t.par s) (by rw [t.tgt]; exact b) ?_
  exact m.isIso.mono.cancel (by rw [Map.tgt_arr,t.tgt,m.iso_on.src]) (by rw [Map.tgt_arr,s.tgt,m.iso_on.src]) (h.iso_sq.trans k.iso_sq.symm)

end Comp

section Normal

variable {α : Type*} {r : α → α → Prop}

def Normal (r : α → α → Prop) (a : α) : Prop :=
  have : Nonempty α := ⟨a⟩
  a = Classical.epsilon (r a)

theorem exists_normal (hr : Equivalence r) (a : α) :
    ∃ b, Normal r b ∧ r b a := by
  let : Nonempty α := ⟨a⟩
  let b := Classical.epsilon (r a)
  have h : r a b := Classical.epsilon_spec ⟨a, hr.refl a⟩
  refine ⟨b, ?_, hr.symm h⟩
  unfold Normal
  have : r b = r a := funext fun _ => propext ⟨hr.trans h, hr.trans (hr.symm h)⟩
  rw [this]

theorem normal_unique (hr : Equivalence r) {a b : α}
    (ha : Normal r a) (hb : Normal r b) (h : r a b) : a = b := by
  let : Nonempty α := ⟨a⟩
  change a = Classical.epsilon (r a) at ha
  change b = Classical.epsilon (r b) at hb
  have : r b = r a := funext fun _ => propext ⟨hr.trans h, hr.trans (hr.symm h)⟩
  rw [this] at hb
  exact ha.trans hb.symm

end Normal

def Alias (l m : W.η.Link) : Prop := ∃ f, Comp l m f

theorem alias_equiv : Equivalence (Alias (W := W)) where
  refl l := ⟨_, Comp.refl l⟩
  symm := by rintro _ _ ⟨_,h⟩; exact ⟨_, h.inv⟩
  trans := by rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.trans k⟩

variable (W)

structure Req where
  l : W.η.Link
  P : W.η.Link
  p : W.C.Arr
  on : Arr.On p P.src l.src
  epi : p.Epi
  bundle : W.Bundle P.src
  normalP : Normal Alias P
  trivial : W.Bundle l.src → P = l ∧ p = l.src.id

variable {W}

def Req.rel (x y : Req W) : Prop :=
  x.P = y.P ∧ ∃ f, Comp x.l y.l f ∧ Arr.comp f x.p = y.p

theorem Req.equiv : Equivalence (Req.rel (W := W)) where
  refl x := ⟨rfl, _, Comp.refl x.l, id_comp x.on.tgt⟩
  symm := by
    rintro x y ⟨e,f,h,g⟩
    refine ⟨e.symm, _, h.inv, ?_⟩
    rw [← g, ← comp_assoc, h.iso.inv_comp, h.on.src, id_comp x.on.tgt]
  trans := by
    rintro x y z ⟨e,f,h,g⟩ ⟨e',f',h',g'⟩
    exact ⟨e.trans e', _, h.trans h', by rw [comp_assoc, g, g']⟩

variable (W)

structure Label extends Req W where
  normal : ¬W.Bundle l.src → Normal Req.rel toReq

namespace Label
variable {W}

def base (m : W.η.Link) (b : W.Bundle m.src) (h : Normal Alias m) : Label W where
  l := m
  P := m
  p := m.src.id
  on := ⟨rfl,rfl⟩
  epi := epi_id _
  bundle := b
  normalP := h
  trivial := fun _ => ⟨rfl,rfl⟩
  normal nb := (nb b).elim

variable {x y : Label W} {f : W.C.Arr}

def top (x : Label W) : Label W := base x.P x.bundle x.normalP

theorem src_p (x : Label W) : x.p.src = x.top.l.src := x.on.src
theorem tgt_p (x : Label W) : x.p.tgt = x.l.src := x.on.tgt
theorem bundle_top (x : Label W) : W.Bundle x.top.l.src := x.bundle

theorem ext (hl : x.l = y.l) (hP : x.P = y.P) (hp : x.p = y.p) : x = y := by
  rcases x with ⟨⟨⟩,_⟩
  rcases y with ⟨⟨⟩,_⟩
  cases hl; cases hP; cases hp
  rfl

theorem ext_bundle (bx : W.Bundle x.l.src) (hl : x.l = y.l) : x = y := by
  have hx := x.trivial bx
  have hy := y.trivial (by rwa [← hl])
  exact ext hl (by rw [hx.1, hy.1, hl]) (by rw [hx.2, hy.2, hl])

theorem top_eq (bx : W.Bundle x.l.src) : x.top = x :=
  ext_bundle x.bundle_top (x.trivial bx).1

theorem p_eq (bx : W.Bundle x.l.src) : x.p = x.l.src.id := (x.trivial bx).2

theorem normal_bundle (bx : W.Bundle x.l.src) : Normal Alias x.l := by
  rw [← (x.trivial bx).1]
  exact x.normalP

variable [Std W]

theorem compare_bundle (bx : W.Bundle x.l.src) (h : Comp x.l y.l f) :
    x = y ∧ f = x.l.src.id := by
  have : x = y := ext_bundle bx <| normal_unique alias_equiv
    (normal_bundle bx) (normal_bundle (h.bundle.mp bx)) ⟨_,h⟩
  subst y
  exact ⟨rfl, h.unique (Comp.refl _) bx⟩

theorem compare (h : Comp x.l y.l f)
    (s : ¬W.Bundle x.l.src → x.top = y.top ∧ Arr.comp f x.p = y.p) :
    x = y ∧ f = x.l.src.id := by
  by_cases b : W.Bundle x.l.src
  · exact compare_bundle b h
  obtain ⟨e,g⟩ := s b
  have he : x.toReq = y.toReq :=
    normal_unique Req.equiv (x.normal b) (y.normal (h.bundle.not.mp b))
      ⟨congrArg (fun z => z.l) e, _, h, g⟩
  have : x = y := by cases x; cases y; cases he; rfl
  subst y
  have t := h.on
  exact ⟨rfl, x.epi.cancel (x.on.tgt.trans t.src.symm) x.on.tgt (g.trans (id_comp x.on.tgt).symm)⟩

theorem exists_bundle (m : W.η.Link) (b : W.Bundle m.src) :
    ∃ (x : Label W), ∃ f, Comp x.l m f := by
  obtain ⟨n,h,_,g⟩ := exists_normal alias_equiv m
  exact ⟨base n (g.bundle.mpr b) h, _, g⟩

theorem rename (m : W.η.Link) (z : Label W) (p : W.C.Arr)
    (t : Arr.On p z.l.src m.src) (b : W.Bundle z.l.src) (e : p.Epi) :
    ∃ x : Label W, ∃ f, Comp x.l m f ∧
      (¬W.Bundle m.src → x.top = z ∧ Arr.comp f x.p = p) := by
  by_cases h : W.Bundle m.src
  · obtain ⟨x,_,g⟩ := exists_bundle m h
    exact ⟨x,_,g,fun nb => (nb h).elim⟩
  let r : Req W := ⟨m,z.l,p,t,e,b,normal_bundle b,fun hm => (h hm).elim⟩
  obtain ⟨r',n,u,f,g,s⟩ := exists_normal Req.equiv r
  exact ⟨⟨r',fun _ => n⟩,f,g,fun _ => ⟨ext_bundle r'.bundle u,s⟩⟩

theorem exists_label (m : W.η.Link) : ∃ x : Label W, ∃ f, Comp x.l m f := by
  obtain ⟨p,t,b,e⟩ := W.exists_cover m.src
  obtain ⟨z,f,h⟩ := exists_bundle (W.η.link p.src) (by rw [Map.src_link _ (W.η.dom_all _)]; exact b)
  have s := h.on
  have i := h.iso
  obtain ⟨x,_,g,_⟩ := rename m z (Arr.comp p f) ⟨s.src,t⟩
    (h.bundle.mpr (by rw [Map.src_link _ (W.η.dom_all _)]; exact b)) (e.comp i.epi (s.tgt.trans (W.η.src_link (W.η.dom_all _))))
  exact ⟨x,_,g⟩

theorem comp_unique {m : W.η.Link} {g : W.C.Arr}
    (h : Comp x.l m f) (k : Comp y.l m g)
    (s : ¬W.Bundle m.src → x.top = y.top ∧ Arr.comp f x.p = Arr.comp g y.p) :
    x = y ∧ f = g := by
  have hf := h.on
  have hg := k.on
  obtain ⟨e,q⟩ := compare (x := x) (y := y) (h.trans k.inv) (by
    intro nb
    obtain ⟨u,v⟩ := s (h.bundle.not.mp nb)
    exact ⟨u, by rw [comp_assoc, v, ← comp_assoc, k.iso.inv_comp, id_comp (y.on.tgt.trans hg.src.symm)]⟩)
  refine ⟨e, ?_⟩
  calc
    f = Arr.comp g (Arr.comp g.inv f) := by rw [← comp_assoc, k.iso.comp_inv, id_comp (hf.tgt.trans hg.tgt.symm)]
    _ = g := by rw [q, e, comp_id hg.src]

end Label

end Conjectures.Bsd.SeedC03.Coh.SF
end

-- C03/Strict/Add
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Label
variable {W : Coh} [Std W]

theorem solve (m n : W.η.Link) (p : W.C.Arr)
    (t : Arr.On p n.src m.src) (e : p.Epi) (b : W.Bundle n.src) :
    ∃ x : Label W, ∃ f, Comp x.l m f ∧
      (¬ W.Bundle x.l.src → ∀ (z : Label W) g, Comp z.l n g →
        x.top = z ∧ Arr.comp f x.p = Arr.comp p g) := by
  obtain ⟨z,g,h⟩ := exists_bundle n b
  have tg := h.on
  have ig := h.iso
  obtain ⟨x,f,hf,s⟩ := rename m z (Arr.comp p g) (t.comp tg) (h.bundle.mpr b) (e.comp ig.epi (tg.tgt.trans t.src.symm))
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
      x.top = z ∧ Arr.comp f x.p = Arr.comp p g

def solution (m n : W.η.Link) (p : W.C.Arr)
    (t : Arr.On p n.src m.src) (e : p.Epi) (b : W.Bundle n.src) :
    Solution m n p where
  x := (solve m n p t e b).choose
  f := (solve m n p t e b).choose_spec.choose
  cmp := (solve m n p t e b).choose_spec.choose_spec.1
  roof := (solve m n p t e b).choose_spec.choose_spec.2

variable (x y : Label W)

def addSolution :
    Solution (HasPlus.plus x.l y.l) (HasPlus.plus x.top.l y.top.l) (HasPlus.plus x.p y.p) :=
  solution _ _ _ ⟨congrArg₂ HasPlus.plus x.on.src y.on.src, congrArg₂ HasPlus.plus x.on.tgt y.on.tgt⟩ (x.epi.plus y.epi) <| by
    rw [Map.Link.src_plus, Std.plus]
    exact ⟨x.bundle_top,y.bundle_top⟩

instance : HasPlus (Label W) := ⟨fun x y => (addSolution x y).x⟩

def addator := (addSolution x y).f

theorem cmp_addator : Comp (HasPlus.plus x y).l (HasPlus.plus x.l y.l) (addator x y) :=
  (addSolution x y).cmp

theorem src_addator : (addator x y).src = (HasPlus.plus x y).l.src :=
  (cmp_addator x y).on.src
theorem tgt_addator : (addator x y).tgt = HasPlus.plus x.l.src y.l.src :=
  ((cmp_addator x y).on.tgt).trans (Map.Link.src_plus ..)
theorem iso_addator : (addator x y).Iso := (cmp_addator x y).iso

theorem roof_add :
    (HasPlus.plus x y).top = HasPlus.plus x.top y.top ∧
    Arr.comp (addator x y) (HasPlus.plus x y).p = Arr.comp (HasPlus.plus x.p y.p) (addator x.top y.top) := by
  by_cases b : W.Bundle (HasPlus.plus x y).l.src
  · have h := (cmp_addator x y).bundle.mp b
    rw [Map.Link.src_plus, Std.plus] at h
    rw [top_eq b, top_eq h.1, top_eq h.2, p_eq b, p_eq h.1, p_eq h.2,
      comp_id (src_addator ..), id_plus_id, id_comp (tgt_addator ..)]
    exact ⟨rfl,rfl⟩
  exact (addSolution x y).roof b _ _ (cmp_addator ..)

end Label
end Conjectures.Bsd.SeedC03.Coh.SF
end

end

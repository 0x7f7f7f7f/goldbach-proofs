import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Graph

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/HX/{Zone,Descends,Prod}.lean.
   A wire with numerator and denominator inclusions induces a genuine graph
   in the quotient. Products use these projections without additional hypotheses. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}

variable (C) {A B : κ.Wire}

def c07_test (U : C.Zone A) (V : C.Zone B) (f : κ.Arr A B) : C.Zone A :=
  C.imageZone (C.cutZone (C.prodZone U V)
    (Knobs.Arr.comp f (Knobs.fst A B) - Knobs.snd A B)) (Knobs.fst A B)

theorem c07_repr_test (U : C.Zone A) (V : C.Zone B) (f : κ.Arr A B) {s : Obs G}
    (x : C.Pin s A) :
    x ∈ C.repr s (C.c07_test U V f) ↔ x ∈ C.repr s U ∧ C.act f x ∈ C.repr s V := by
  rw [c07_test, C.repr_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [C.repr_cut,C.repr_prod,C.act_sub_map,C.act_comp,sub_eq_zero] at hz
    exact ⟨hz.1.1, hz.2.symm ▸ hz.1.2⟩
  · rintro ⟨hu,hv⟩
    refine ⟨C.pairPin x (C.act f x),?_,C.fst_pairPin ..⟩
    rw [C.repr_cut,C.repr_prod,C.act_sub_map,C.act_comp,C.fst_pairPin,C.snd_pairPin,sub_self]
    exact ⟨⟨hu,hv⟩,rfl⟩

namespace Obj.Hom
variable {C} {X Y Z : C.Obj} {s : Obs G}

def c07_wire (X Y : C.Obj) (f : κ.Arr X.wire Y.wire)
    (hn : ∀ s, ∀ x ∈ C.repr s X.num, C.act f x ∈ C.repr s Y.num)
    (hd : ∀ s, ∀ x ∈ C.repr s X.den, C.act f x ∈ C.repr s Y.den) : Hom X Y where
  fn := fun {s} => QuotientAddGroup.lift _
    { toFun := fun x => Y.view (C.act f x.1) (hn s _ x.2)
      map_zero' := by
        change Y.view (C.act f 0) _ = 0
        rw [view_eq_zero_iff,C.act_zero]
        exact (C.repr s Y.den).zero_mem
      map_add' := fun a b => by
        change Y.view (C.act f (a.1 + b.1)) _ = Y.view (C.act f a.1 + C.act f b.1) _
        rw [view_eq_iff,C.act_add,sub_self]
        exact (C.repr s Y.den).zero_mem }
    (fun x hx => by
      change Y.view (C.act f x.1) _ = 0
      exact view_eq_zero_iff.mpr (hd s x.1 hx))
  graph :=
    { zone := C.c07_test (X.prod Y).num Y.den
        (Knobs.Arr.comp f (Knobs.fst X.wire Y.wire) - Knobs.snd X.wire Y.wire)
      lo := by
        intro s z hz
        rw [C.c07_repr_test,C.act_sub_map,C.act_comp]
        have h := (C.repr_prod X.den Y.den z).mp hz
        exact ⟨(X.prod Y).le s hz, (C.repr s Y.den).sub_mem (hd s _ h.1) h.2⟩
      hi := fun _ _ h => ((C.c07_repr_test _ _ _ _).mp h).1 }
  mem_graph := fun {s} z => by
    obtain ⟨p,hp,rfl⟩ := c07_represent z
    rw [Sub.c07_view]
    change p ∈ C.repr s (C.c07_test (X.prod Y).num Y.den
      (Knobs.Arr.comp f (Knobs.fst X.wire Y.wire) - Knobs.snd X.wire Y.wire)) ↔
      Y.view (C.act f (C.act (Knobs.fst X.wire Y.wire) p)) _ =
      Y.view (C.act (Knobs.snd X.wire Y.wire) p) _
    rw [C.c07_repr_test, and_iff_right hp,C.act_sub_map,C.act_comp,view_eq_iff]

def c07_fst (X Y : C.Obj) : Hom (X.prod Y) X :=
  c07_wire _ _ (Knobs.fst X.wire Y.wire)
    (fun _ x hx => ((C.repr_prod X.num Y.num x).mp hx).1)
    (fun _ x hx => ((C.repr_prod X.den Y.den x).mp hx).1)

def c07_snd (X Y : C.Obj) : Hom (X.prod Y) Y :=
  c07_wire _ _ (Knobs.snd X.wire Y.wire)
    (fun _ x hx => ((C.repr_prod X.num Y.num x).mp hx).2)
    (fun _ x hx => ((C.repr_prod X.den Y.den x).mp hx).2)

theorem c07_fst_apply (z : (X.prod Y).El s) : c07_fst X Y z = pairFst z := by
  obtain ⟨p,hp,rfl⟩ := c07_represent z
  rfl

theorem c07_snd_apply (z : (X.prod Y).El s) : c07_snd X Y z = pairSnd z := by
  obtain ⟨p,hp,rfl⟩ := c07_represent z
  rfl

def c07_inl (X Y : C.Obj) : Hom X (X.prod Y) :=
  c07_wire _ _ (Knobs.inl X.wire Y.wire)
    (fun s x hx => by
      apply (C.repr_prod X.num Y.num _).mpr
      rw [← C.act_comp,← C.act_comp,κ.coherent.fst_inl,κ.coherent.snd_inl,C.act_id,C.act_zero_map]
      exact ⟨hx,(C.repr s Y.num).zero_mem⟩)
    (fun s x hx => by
      apply (C.repr_prod X.den Y.den _).mpr
      rw [← C.act_comp,← C.act_comp,κ.coherent.fst_inl,κ.coherent.snd_inl,C.act_id,C.act_zero_map]
      exact ⟨hx,(C.repr s Y.den).zero_mem⟩)

def c07_inr (X Y : C.Obj) : Hom Y (X.prod Y) :=
  c07_wire _ _ (Knobs.inr X.wire Y.wire)
    (fun s x hx => by
      apply (C.repr_prod X.num Y.num _).mpr
      rw [← C.act_comp,← C.act_comp,κ.coherent.fst_inr,κ.coherent.snd_inr,C.act_id,C.act_zero_map]
      exact ⟨(C.repr s X.num).zero_mem,hx⟩)
    (fun s x hx => by
      apply (C.repr_prod X.den Y.den _).mpr
      rw [← C.act_comp,← C.act_comp,κ.coherent.fst_inr,κ.coherent.snd_inr,C.act_id,C.act_zero_map]
      exact ⟨(C.repr s X.den).zero_mem,hx⟩)

theorem c07_inl_apply (x : X.El s) : c07_inl X Y x = pairEl x 0 := by
  obtain ⟨p,hp,rfl⟩ := c07_represent x
  change (X.prod Y).view (C.act (Knobs.inl X.wire Y.wire) p) _ =
    (X.prod Y).view (C.pairPin p (0 : C.Pin s Y.wire)) _
  rw [view_eq_iff, pairPin, C.act_zero, add_zero, sub_self]
  exact (C.repr s (X.prod Y).den).zero_mem

theorem c07_inr_apply (y : Y.El s) : c07_inr X Y y = pairEl 0 y := by
  obtain ⟨q,hq,rfl⟩ := c07_represent y
  change (X.prod Y).view (C.act (Knobs.inr X.wire Y.wire) q) _ =
    (X.prod Y).view (C.pairPin (0 : C.Pin s X.wire) q) _
  rw [view_eq_iff, pairPin, C.act_zero, zero_add, sub_self]
  exact (C.repr s (X.prod Y).den).zero_mem

theorem fst_image_graphOver (f : Hom X Y) (U : X.Sub) :
    (c07_fst X Y).image (f.graphOver U) = U := by
  apply c07_ext_sub
  intro s x
  rw [c07_image_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [c07_fst_apply]
    exact (mem_graphOver.mp hz).1
  · intro hx
    exact ⟨pairEl x (f x), by rw [mem_graphOver,c07_fst_pair,c07_snd_pair]; exact ⟨hx,rfl⟩,
      by rw [c07_fst_apply,c07_fst_pair]⟩

theorem snd_image_graphOver (f : Hom X Y) (U : X.Sub) :
    (c07_snd X Y).image (f.graphOver U) = f.image U := by
  apply c07_ext_sub
  intro s y
  rw [c07_image_iff,c07_image_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [c07_snd_apply]
    exact ⟨_,mem_graphOver.mp hz⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨pairEl x (f x), by rw [mem_graphOver,c07_fst_pair,c07_snd_pair]; exact ⟨hx,rfl⟩,
      by rw [c07_snd_apply,c07_snd_pair]⟩

end Obj.Hom
end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys

import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Sub

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{External,Prod}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}

structure Descends (X Y : C.Obj) (f : kx.Arr X.wire Y.wire) : Prop where
  num_image : X.num.image f ≤ Y.num
  den_image : X.den.image f ≤ Y.den

namespace Descends

variable {f : kx.Arr X.wire Y.wire} {p : C.Pin s X.wire}

theorem num (h : Descends X Y f) (hp : X.num.contains p) : Y.num.contains (C.act f p) :=
  h.num_image s (Zone.act_mem_image f hp)

theorem den (h : Descends X Y f) (hp : X.den.contains p) : Y.den.contains (C.act f p) :=
  h.den_image s (Zone.act_mem_image f hp)

theorem mk' (hn : ∀ ⦃p : C.Pin ⊤ X.wire⦄, X.num.contains p → Y.num.contains (C.act f p))
    (hd : ∀ ⦃p : C.Pin ⊤ X.wire⦄, X.den.contains p → Y.den.contains (C.act f p)) :
    Descends X Y f :=
  ⟨Zone.image_le_iff.mpr hn, Zone.image_le_iff.mpr hd⟩

theorem id (X : C.Obj) : Descends X X (Knobs.id _) := by
  apply mk' <;> intro p hp <;> rwa [C.act_id]

theorem zero (X Y : C.Obj) : Descends X Y 0 := by
  apply mk' <;> intro p _ <;> rw [C.act_zero_map] <;> exact Zone.zero_mem _

theorem comp {g : kx.Arr Y.wire Z.wire} (hg : Descends Y Z g) (hf : Descends X Y f) :
    Descends X Z (Knobs.Arr.comp g f) :=
  mk' (fun _ hp => by rw [C.act_comp]; exact hg.num (hf.num hp))
    (fun _ hp => by rw [C.act_comp]; exact hg.den (hf.den hp))

theorem add {g : kx.Arr X.wire Y.wire} (hf : Descends X Y f) (hg : Descends X Y g) :
    Descends X Y (f+g) := by
  apply mk' <;> intro p hp <;> rw [C.act_add_map]
  · exact Y.num.add_mem (hf.num hp) (hg.num hp)
  · exact Y.den.add_mem (hf.den hp) (hg.den hp)

theorem neg (h : Descends X Y f) : Descends X Y (-f) := by
  apply mk' <;> intro p hp <;> rw [C.act_neg_map]
  · exact Y.num.neg_mem (h.num hp)
  · exact Y.den.neg_mem (h.den hp)

theorem sub {g : kx.Arr X.wire Y.wire} (hf : Descends X Y f) (hg : Descends X Y g) :
    Descends X Y (f-g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

variable (h : Descends X Y f)

def act : X.El s → Y.El s :=
  Obj.lift (fun _ hp => Y.view _ (h.num hp)) fun p q _ _ e => by
    rw [Obj.view_eq, ← C.act_sub]
    exact h.den e

theorem act_view (p : C.Pin s X.wire) (hp : X.num.contains p) :
    h.act (X.view p hp) = Y.view (C.act f p) (h.num hp) := rfl

def push (U : X.Sub) : Y.Sub :=
  ⟨U.zone.image f ⊔ Y.den, le_sup_right, sup_le
    ((Zone.image_mono f U.hi).trans h.num_image) Y.le⟩

def pull (V : Y.Sub) : X.Sub :=
  ⟨X.num.whereIn f V.zone,
    fun t _ hx => Zone.mem_whereIn.mpr ⟨X.le t hx,V.lo t (h.den hx)⟩,
    fun _ _ hx => (Zone.mem_whereIn.mp hx).1⟩

theorem mem_push {U : X.Sub} {y : Y.El s} :
    (h.push U).contains y ↔ ∃ x, U.contains x ∧ h.act x = y := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    change (U.zone.image f ⊔ Y.den).contains p at hp
    obtain ⟨_,ha,q,hq,rfl⟩ := Zone.mem_sup.mp hp
    obtain ⟨p,k,rfl⟩ := Zone.mem_image.mp ha
    refine ⟨X.view p (U.hi s k), Obj.Sub.view_mem.mpr k, ?_⟩
    rw [act_view, Obj.view_eq]
    simpa using Y.den.neg_mem hq
  · rintro ⟨_,⟨p,k,rfl⟩,rfl⟩
    rw [act_view, Obj.Sub.view_mem]
    exact (show U.zone.image f ≤ (h.push U).zone from le_sup_left) s (Zone.act_mem_image f k)

theorem mem_pull {V : Y.Sub} {x : X.El s} :
    (h.pull V).contains x ↔ V.contains (h.act x) := by
  induction x using Obj.El.ind with
  | view p k =>
    rw [Obj.Sub.view_mem,act_view,Obj.Sub.view_mem]
    exact Zone.mem_whereIn.trans (and_iff_right k)

theorem dim (U : X.Sub) :
    (U ⊓ h.pull ⊥).dim + (h.push U).dim = U.dim := by
  have e : (U ⊓ h.pull ⊥).zone = U.zone.whereIn f Y.den := by
    apply Zone.ext
    intro x
    change (U.zone ⊓ X.num.whereIn f Y.den).contains x ↔ _
    rw [Zone.mem_inf,Zone.mem_whereIn,Zone.mem_whereIn]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,U.hi ⊤ a.1,a.2⟩⟩
  change (U ⊓ h.pull ⊥).zone.dim - X.den.dim +
    ((U.zone.image f ⊔ Y.den).dim - Y.den.dim) = U.zone.dim - X.den.dim
  rw [e, Zone.dim_whereIn, Zone.leak_eq]
  abel

theorem fst (X Y : C.Obj) : Descends (X.prod Y) X (Knobs.fst ..) :=
  mk' (fun _ h => (C.repr_prod X.num Y.num _ |>.mp h).1)
    (fun _ h => (C.repr_prod X.den Y.den _ |>.mp h).1)

theorem snd (X Y : C.Obj) : Descends (X.prod Y) Y (Knobs.snd ..) :=
  mk' (fun _ h => (C.repr_prod X.num Y.num _ |>.mp h).2)
    (fun _ h => (C.repr_prod X.den Y.den _ |>.mp h).2)

theorem pair {g : kx.Arr X.wire Z.wire} (hf : Descends X Y f) (hg : Descends X Z g) :
    Descends X (Y.prod Z) (Knobs.Arr.pair f g) := by
  apply mk' <;> intro p hp <;> rw [act_pair]
  · exact (C.repr_prod Y.num Z.num _).mpr (by
      rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨hf.num hp,hg.num hp⟩)
  · exact (C.repr_prod Y.den Z.den _).mpr (by
      rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨hf.den hp,hg.den hp⟩)

end Descends

theorem act_inl {A B : kx.Wire} (x : C.Pin s A) :
    C.act (Knobs.inl A B) x = C.pairPin x 0 := by rw [pairPin,C.act_zero,add_zero]
theorem act_inr {A B : kx.Wire} (y : C.Pin s B) :
    C.act (Knobs.inr A B) y = C.pairPin 0 y := by rw [pairPin,C.act_zero,zero_add]

namespace Descends

theorem inl (X Y : C.Obj) : Descends X (X.prod Y) (Knobs.inl ..) := by
  apply mk' <;> intro p hp <;> rw [act_inl]
  · exact (C.repr_prod X.num Y.num _).mpr (by
      rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨hp,Y.num.zero_mem⟩)
  · exact (C.repr_prod X.den Y.den _).mpr (by
      rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨hp,Y.den.zero_mem⟩)

theorem inr (X Y : C.Obj) : Descends Y (X.prod Y) (Knobs.inr ..) := by
  apply mk' <;> intro p hp <;> rw [act_inr]
  · exact (C.repr_prod X.num Y.num _).mpr (by
      rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨X.num.zero_mem,hp⟩)
  · exact (C.repr_prod X.den Y.den _).mpr (by
      rw [C.fst_pairPin,C.snd_pairPin]; exact ⟨X.den.zero_mem,hp⟩)

end Descends

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX

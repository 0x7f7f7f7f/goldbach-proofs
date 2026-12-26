import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Rel

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/Hom.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z W : C.Obj}

open Obj

namespace Obj.Hom

theorem pair_mem_graph {x : X.El s} {y : Y.El s} {f : Hom X Y} :
    f.graph.contains (pairEl x y) ↔ f x = y := by
  rw [f.mem_graph,El.fst_pair,El.snd_pair]

theorem graph_injective : Function.Injective (@graph G kx C X Y) := by
  intro f g e
  have h : ∀ {t} (x : X.El t), f x = g x := by
    intro t x
    rw [← pair_mem_graph, e, pair_mem_graph]
  cases f with
  | mk a R ha =>
    cases g with
    | mk b S hb =>
      change R = S at e
      subst S
      have he : @a = @b := by
        funext t
        apply AddMonoidHom.ext
        exact fun x => h x
      cases he
      rfl

theorem graph_inj {f g : Hom X Y} : f.graph = g.graph ↔ f = g := graph_injective.eq_iff

theorem ext {f g : Hom X Y} (h : ∀ x : X.El ⊤, f x = g x) : f = g := by
  apply graph_injective
  apply Sub.ext
  rw [El.forall_pair]
  intro x y
  rw [pair_mem_graph,pair_mem_graph,h x]

theorem congr {f g : Hom X Y} (h : f = g) (x : X.El s) : f x = g x := by rw [h]

@[simp] theorem apply_zero (f : Hom X Y) : f (0 : X.El s) = 0 := map_zero f.fn
@[simp] theorem apply_add (f : Hom X Y) (x y : X.El s) : f (x+y) = f x + f y :=
  map_add f.fn x y
@[simp] theorem apply_neg (f : Hom X Y) (x : X.El s) : f (-x) = -f x := map_neg f.fn x
@[simp] theorem apply_sub (f : Hom X Y) (x y : X.El s) : f (x-y) = f x - f y :=
  map_sub f.fn x y

theorem isGraph (f : Hom X Y) : f.graph.IsGraph ⊤ :=
  Sub.isGraph_of_iff (fun x => f x) (fun _ _ => pair_mem_graph)

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  (g.graph.after f.graph).toHom (Sub.isGraph_of_iff (fun x => g (f x)) (by
    intro x z
    rw [Sub.mem_after,El.fst_pair,El.snd_pair]
    simp only [pair_mem_graph,exists_eq_left']))

def pair (f : Hom X Y) (g : Hom X Z) : Hom X (Y.prod Z) :=
  (f.graph.pair g.graph).toHom (Sub.isGraph_of_iff (fun x => pairEl (f x) (g x)) (by
    intro x yz
    rw [Sub.mem_pair,El.fst_pair,El.snd_pair,pair_mem_graph,pair_mem_graph,
      El.ext_iff,El.fst_pair,El.snd_pair]))

@[simp] theorem comp_apply (g : Hom Y Z) (f : Hom X Y) (x : X.El s) :
    g.comp f x = g (f x) := by
  rw [comp,Sub.toHom_apply,Sub.mem_after,El.fst_pair,El.snd_pair]
  exact ⟨f x,pair_mem_graph.mpr rfl,pair_mem_graph.mpr rfl⟩

@[simp] theorem pair_apply (f : Hom X Y) (g : Hom X Z) (x : X.El s) :
    f.pair g x = pairEl (f x) (g x) := by
  rw [pair,Sub.toHom_apply,Sub.mem_pair,El.fst_pair,El.snd_pair,El.fst_pair,
    El.snd_pair,pair_mem_graph,pair_mem_graph]
  exact ⟨rfl,rfl⟩

end Obj.Hom

namespace Descends

variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

private theorem graph_spec (x : X.El s) (y : Y.El s) :
    (((id X).pair h).push ⊤).contains (pairEl x y) ↔ h.act x = y := by
  rw [mem_push]
  simp only [pair_act (id X) h,id_act,El.pair_inj,Sub.mem_top,true_and,exists_eq_left]

def hom : Hom X Y :=
  (((id X).pair h).push ⊤).toHom (Sub.isGraph_of_iff h.act h.graph_spec)

theorem hom_apply (x : X.El s) : h.hom x = h.act x := by
  rw [hom,Sub.toHom_apply,h.graph_spec]

theorem hom_view (p : C.Pin s X.wire) (hp : X.num.contains p) :
    h.hom (X.view p hp) = Y.view (C.act f p) (h.num hp) := by rw [hom_apply,act_view]

end Descends

namespace Obj.Hom

def fst (X Y : C.Obj) : Hom (X.prod Y) X := (Descends.fst X Y).hom
def snd (X Y : C.Obj) : Hom (X.prod Y) Y := (Descends.snd X Y).hom
def inl (X Y : C.Obj) : Hom X (X.prod Y) := (Descends.inl X Y).hom
def inr (X Y : C.Obj) : Hom Y (X.prod Y) := (Descends.inr X Y).hom
def swap (X Y : C.Obj) : Hom (X.prod Y) (Y.prod X) := (snd ..).pair (fst ..)

variable (x : X.El s) (y : Y.El s) (z : (X.prod Y).El s)

@[simp] theorem id_apply : id X x = x := rfl
@[simp] theorem fst_apply : fst X Y z = pairFst z := by
  rw [fst,Descends.hom_apply,Descends.fst_act]
@[simp] theorem snd_apply : snd X Y z = pairSnd z := by
  rw [snd,Descends.hom_apply,Descends.snd_act]
@[simp] theorem inl_apply : inl X Y x = pairEl x 0 := by
  rw [inl,Descends.hom_apply,Descends.inl_act]
@[simp] theorem inr_apply : inr X Y y = pairEl 0 y := by
  rw [inr,Descends.hom_apply,Descends.inr_act]
@[simp] theorem swap_apply : swap X Y z = pairEl (pairSnd z) (pairFst z) := by
  rw [swap,pair_apply,snd_apply,fst_apply]

def plus (X : C.Obj) : Hom (X.prod X) X :=
  ((Descends.fst X X).add (Descends.snd ..)).hom

@[simp] theorem plus_apply (w : (X.prod X).El s) :
    plus X w = pairFst w + pairSnd w := by
  induction w using El.ind
  rw [plus,Descends.hom_view,El.view_fst,El.view_snd,add_view,view_eq,
    C.act_add_map,sub_self]
  exact X.den.zero_mem

instance : Zero (Hom X Y) := ⟨zero X Y⟩
instance : Add (Hom X Y) := ⟨fun f g => (plus Y).comp (f.pair g)⟩
instance : Neg (Hom X Y) := ⟨fun f => f.comp ((Descends.id X).neg.hom)⟩

@[simp] theorem zero_apply : (0 : Hom X Y) x = 0 := rfl

@[simp] theorem add_apply (f g : Hom X Y) (a : X.El s) : (f + g) a = f a + g a := by
  change (plus Y).comp (f.pair g) a = _
  rw [comp_apply,pair_apply,plus_apply,El.fst_pair,El.snd_pair]

@[simp] theorem neg_apply (f : Hom X Y) (a : X.El s) : (-f) a = -f a := by
  change f.comp _ a = _
  rw [comp_apply, ← apply_neg]
  apply congrArg (fun v : X.El s => f v)
  induction a using El.ind
  rw [Descends.hom_view,neg_view,view_eq,C.act_neg_map,C.act_id,sub_self]
  exact X.den.zero_mem

instance : AddCommGroup (Hom X Y) := by
  let group : AddGroup (Hom X Y) := AddGroup.ofLeftAxioms
    (fun _ _ _ => ext fun _ => by simp [add_assoc])
    (fun _ => ext fun _ => by simp)
    (fun _ => ext fun _ => by simp)
  exact { group with add_comm := fun _ _ => ext fun _ => by simp [add_comm] }

@[simp] theorem sub_apply (f g : Hom X Y) (a : X.El s) : (f - g) a = f a - g a := by
  simp [sub_eq_add_neg]

def prod (f : Hom X Y) (g : Hom Z W) : Hom (X.prod Z) (Y.prod W) :=
  (f.comp (fst ..)).pair (g.comp (snd ..))

def copair (f : Hom X Z) (g : Hom Y Z) : Hom (X.prod Y) Z :=
  f.comp (fst ..) + g.comp (snd ..)

@[simp] theorem prod_apply (f : Hom X Y) (g : Hom Z W) (w : (X.prod Z).El s) :
    f.prod g w = pairEl (f (pairFst w)) (g (pairSnd w)) := by simp [prod]

@[simp] theorem copair_apply (f : Hom X Z) (g : Hom Y Z) (w : (X.prod Y).El s) :
    f.copair g w = f (pairFst w) + g (pairSnd w) := by simp [copair]

@[simp] theorem id_comp (f : Hom X Y) : (id Y).comp f = f := ext fun _ => by simp
@[simp] theorem comp_id (f : Hom X Y) : f.comp (id X) = f := ext fun _ => by simp

theorem comp_assoc (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ => by simp

theorem homOps (C : HXSys G kx) : HomOps C where
  has_comp g f := ⟨g.comp f,fun _ => comp_apply ..⟩
  has_add f g := ⟨f + g,fun _ => add_apply ..⟩
  has_neg f := ⟨-f,fun _ => neg_apply ..⟩
  has_fst X Y := ⟨fst X Y,fun _ => fst_apply _⟩
  has_snd X Y := ⟨snd X Y,fun _ => snd_apply _⟩
  has_inl X Y := ⟨inl X Y,fun _ => inl_apply _⟩
  has_inr X Y := ⟨inr X Y,fun _ => inr_apply _⟩

end Obj.Hom

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX

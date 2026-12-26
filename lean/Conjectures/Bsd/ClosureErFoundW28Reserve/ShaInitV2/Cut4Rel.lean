import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Prod

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Rel,Graph}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}

namespace Obj.Sub

def dom (R : (X.prod Y).Sub) : X.Sub := (Descends.fst X Y).push R
def range (R : (X.prod Y).Sub) : Y.Sub := (Descends.snd X Y).push R
def inv (R : (X.prod Y).Sub) : (Y.prod X).Sub :=
  ((Descends.snd Y X).pair (Descends.fst Y X)).pull R

def vert (R : (X.prod Y).Sub) : Y.Sub := (Descends.inr X Y).pull R
def ker (R : (X.prod Y).Sub) : X.Sub := (Descends.inl X Y).pull R
def relImage (R : (X.prod Y).Sub) (U : X.Sub) : Y.Sub := (R ⊓ U.prod ⊤).range
def relPreimage (R : (X.prod Y).Sub) (V : Y.Sub) : X.Sub :=
  (R ⊓ (⊤ : X.Sub).prod V).dom

open Descends in
def after (S : (Y.prod Z).Sub) (R : (X.prod Y).Sub) : (X.prod Z).Sub :=
  ((fst X _).pair ((snd Y Z).comp (snd ..))).push
    (((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓ (snd ..).pull S)

open Descends in
def pair (R : (X.prod Y).Sub) (S : (X.prod Z).Sub) : (X.prod (Y.prod Z)).Sub :=
  ((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
    ((fst X _).pair ((snd Y Z).comp (snd ..))).pull S

variable {R : (X.prod Y).Sub} {x : X.El s} {y : Y.El s}

theorem mem_dom : R.dom.contains x ↔ ∃ y, R.contains (pairEl x y) := by
  rw [dom, Descends.mem_push, El.exists_pair]
  simp only [Descends.fst_act,El.fst_pair]
  constructor
  · rintro ⟨a,b,h,rfl⟩; exact ⟨b,h⟩
  · rintro ⟨b,h⟩; exact ⟨x,b,h,rfl⟩

theorem mem_range : R.range.contains y ↔ ∃ x, R.contains (pairEl x y) := by
  rw [range, Descends.mem_push, El.exists_pair]
  simp only [Descends.snd_act,El.snd_pair]
  constructor
  · rintro ⟨a,b,h,rfl⟩; exact ⟨a,h⟩
  · rintro ⟨a,h⟩; exact ⟨a,y,h,rfl⟩

theorem mem_vert : R.vert.contains y ↔ R.contains (pairEl 0 y) := by
  rw [vert,Descends.mem_pull,Descends.inr_act]

theorem mem_ker : R.ker.contains x ↔ R.contains (pairEl x 0) := by
  rw [ker,Descends.mem_pull,Descends.inl_act]

theorem mem_inv {z : (Y.prod X).El s} :
    R.inv.contains z ↔ R.contains (pairEl (pairSnd z) (pairFst z)) := by
  rw [inv,Descends.mem_pull,Descends.pair_act (Descends.snd Y X) (Descends.fst Y X),Descends.fst_act,Descends.snd_act]

theorem mem_relImage {U : X.Sub} :
    (R.relImage U).contains y ↔ ∃ x, U.contains x ∧ R.contains (pairEl x y) := by
  rw [relImage,mem_range]
  simp only [mem_inf,mem_prod,El.fst_pair,mem_top,true_and,and_comm]

theorem mem_relPreimage {V : Y.Sub} :
    (R.relPreimage V).contains x ↔ ∃ y, V.contains y ∧ R.contains (pairEl x y) := by
  rw [relPreimage,mem_dom]
  simp only [mem_inf,mem_prod,El.snd_pair,mem_top,true_and,and_comm]

open Descends in
private theorem act12 (z : (X.prod (Y.prod Z)).El s) :
    ((fst X _).pair ((fst Y Z).comp (snd ..))).act z =
      pairEl (pairFst z) (pairFst (pairSnd z)) := by
  rw [pair_act (fst ..) ((fst Y Z).comp (snd ..)),comp_act (fst Y Z) (snd ..),
    fst_act,snd_act,fst_act]

open Descends in
private theorem act13 (z : (X.prod (Y.prod Z)).El s) :
    ((fst X _).pair ((snd Y Z).comp (snd ..))).act z =
      pairEl (pairFst z) (pairSnd (pairSnd z)) := by
  rw [pair_act (fst ..) ((snd Y Z).comp (snd ..)),comp_act (snd Y Z) (snd ..),
    fst_act,snd_act,snd_act]

theorem mem_after {S : (Y.prod Z).Sub} {z : (X.prod Z).El s} :
    (S.after R).contains z ↔
      ∃ y, R.contains (pairEl (pairFst z) y) ∧ S.contains (pairEl y (pairSnd z)) := by
  rw [after,Descends.mem_push]
  simp only [mem_inf,Descends.mem_pull,act12,act13,Descends.snd_act]
  constructor
  · rintro ⟨w,⟨hr,hs⟩,rfl⟩
    rw [El.fst_pair,El.snd_pair]
    exact ⟨pairFst (pairSnd w),hr,by rwa [El.eta]⟩
  · rintro ⟨b,hr,hs⟩
    refine ⟨pairEl (pairFst z) (pairEl b (pairSnd z)), ?_⟩
    simp only [El.fst_pair,El.snd_pair,El.eta,hr,hs,and_self]

theorem mem_pair {S : (X.prod Z).Sub} {z : (X.prod (Y.prod Z)).El s} :
    (R.pair S).contains z ↔ R.contains (pairEl (pairFst z) (pairFst (pairSnd z))) ∧
      S.contains (pairEl (pairFst z) (pairSnd (pairSnd z))) := by
  rw [pair,mem_inf,Descends.mem_pull,Descends.mem_pull,act12,act13]

theorem dim_vert_add_dom (R : (X.prod Y).Sub) :
    R.vert.dim + R.dom.dim = R.dim := by
  have k : R ⊓ (Descends.fst X Y).pull ⊥ = (⊥ : X.Sub).prod R.vert := by
    apply ext
    rw [El.forall_pair]
    intro a b
    rw [mem_inf,Descends.mem_pull,Descends.fst_act,mem_prod,El.fst_pair,El.snd_pair,
      mem_bot,mem_vert]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨h,rfl⟩
  simpa only [k,dim_prod,dim_bot,zero_add,dom] using (Descends.fst X Y).dim R

theorem dim_ker_add_range (R : (X.prod Y).Sub) :
    R.ker.dim + R.range.dim = R.dim := by
  have k : R ⊓ (Descends.snd X Y).pull ⊥ = R.ker.prod ⊥ := by
    apply ext
    rw [El.forall_pair]
    intro a b
    rw [mem_inf,Descends.mem_pull,Descends.snd_act,mem_prod,El.fst_pair,El.snd_pair,
      mem_bot,mem_ker]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
  simpa only [k,dim_prod,dim_bot,add_zero,range] using (Descends.snd X Y).dim R

theorem zone_dom (R : (X.prod Y).Sub) :
    R.dom.zone = R.zone.image (Knobs.fst ..) := by
  change R.zone.image _ ⊔ X.den = _
  apply sup_eq_left.mpr
  intro t x hx
  apply Zone.mem_image.mpr
  refine ⟨C.pairPin x 0,R.lo t ?_,C.fst_pairPin ..⟩
  apply (C.repr_prod X.den Y.den _).mpr
  rw [C.fst_pairPin,C.snd_pairPin]
  exact ⟨hx,Y.den.zero_mem⟩

structure IsGraph (R : (X.prod Y).Sub) (s : Obs G) : Prop where
  total : ∀ x : X.El s, ∃ y, R.contains (pairEl x y)
  single : ∀ ⦃x : X.El s⦄ ⦃y z⦄, R.contains (pairEl x y) → R.contains (pairEl x z) → y = z

theorem isGraph_iff :
    R.IsGraph s ↔ LeAt s ⊤ R.dom ∧ LeAt s R.vert ⊥ := by
  constructor
  · intro h
    exact ⟨fun x _ => mem_dom.mpr (h.total x),fun y hy =>
      mem_bot.mpr (h.single (mem_vert.mp hy) (by rw [El.pair_zero]; exact R.zero_mem))⟩
  · rintro ⟨h,k⟩
    refine ⟨fun x => mem_dom.mp (h (mem_top (x := x))), ?_⟩
    intro x y z hy hz
    apply sub_eq_zero.mp (mem_bot.mp (k (mem_vert.mpr ?_)))
    simpa only [← El.pair_sub,sub_self] using R.sub_mem hy hz

theorem IsGraph.atObs (h : R.IsGraph ⊤) (s : Obs G) : R.IsGraph s := by
  rw [isGraph_iff] at *
  exact ⟨.of_le (leAt_top.mp h.1), .of_le (leAt_top.mp h.2)⟩

theorem isGraph_of_iff (f : X.El s → Y.El s)
    (h : ∀ x y, R.contains (pairEl x y) ↔ f x = y) : R.IsGraph s where
  total x := ⟨_,(h x _).mpr rfl⟩
  single := fun _ _ _ ha hb => ((h _ _).mp ha).symm.trans ((h _ _).mp hb)

namespace IsGraph

def run (h : R.IsGraph s) (x : X.El s) : Y.El s := (h.total x).choose

variable (h : R.IsGraph s)

theorem mem (x : X.El s) : R.contains (pairEl x (h.run x)) := (h.total x).choose_spec

theorem mem_iff {x : X.El s} {y} : R.contains (pairEl x y) ↔ h.run x = y :=
  ⟨fun k => h.single (h.mem _) k, by rintro rfl; exact h.mem x⟩

theorem run_zero : h.run 0 = 0 :=
  h.mem_iff.mp (by rw [El.pair_zero]; exact R.zero_mem)

theorem run_add (x y : X.El s) : h.run (x+y) = h.run x + h.run y :=
  h.mem_iff.mp (by rw [El.pair_add]; exact R.add_mem (h.mem x) (h.mem y))

theorem run_neg (x : X.El s) : h.run (-x) = -h.run x :=
  eq_neg_of_add_eq_zero_left (by rw [← run_add,neg_add_cancel,run_zero])

theorem run_sub (x y : X.El s) : h.run (x-y) = h.run x - h.run y := by
  rw [sub_eq_add_neg,run_add,run_neg,sub_eq_add_neg]

end IsGraph

def toHom (R : (X.prod Y).Sub) (h : R.IsGraph ⊤) : Hom X Y where
  fn := fun {t} => {
    toFun := (h.atObs t).run
    map_zero' := (h.atObs t).run_zero
    map_add' := (h.atObs t).run_add }
  graph := R
  mem_graph := fun {t} z => by
    change R.contains z ↔ (h.atObs t).run (pairFst z) = pairSnd z
    rw [← (h.atObs t).mem_iff,El.eta]

theorem graph_toHom (R : (X.prod Y).Sub) (h : R.IsGraph ⊤) :
    (R.toHom h).graph = R := rfl

theorem toHom_apply {h : R.IsGraph ⊤} {x : X.El s} {y : Y.El s} :
    R.toHom h x = y ↔ R.contains (pairEl x y) := (h.atObs s).mem_iff.symm

end Obj.Sub

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX

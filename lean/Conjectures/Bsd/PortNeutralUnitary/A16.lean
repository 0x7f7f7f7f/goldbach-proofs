import Conjectures.Bsd.PortNeutralUnitary.A15

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Maps.Lift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet}

structure LiftData (F : C.Map E) (J : D.Map E) where
  l : C.Ob → J.Link
  tgt {X} : F.Dom X → (l X).tgt = F.ob X
namespace LiftData
variable {F : C.Map E} {J : D.Map E} (s : F.LiftData J)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def ofExists (h : ∀ X, F.Dom X → ∃ l : J.Link, l.tgt = F.ob X) :
    F.LiftData J where
  l X := J.liftLink (F.ob X)
  tgt d := J.tgt_liftLink_of_exists (h _ d)

def arr (f : C.Arr) : D.Arr :=
  (s.l f.src).liftArr (s.l f.tgt) (F.arr f)

theorem src_arr (f : C.Arr) : (s.arr f).src = (s.l f.src).src := by unfold arr; exact Link.src_liftArr (s.l f.src) (s.l f.tgt) (F.arr f)

theorem tgt_arr (f : C.Arr) : (s.arr f).tgt = (s.l f.tgt).src := by unfold arr; exact Link.tgt_liftArr (s.l f.src) (s.l f.tgt) (F.arr f)

private theorem l_arr_aux [J.Full] (t : (Sheet.Arr.On f X Y)) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.arr f) = F.arr f := by
  (focus (rewrite [arr, t.src, t.tgt, Link.arr_liftArr]; rotate_left; exact on_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp t).left)) (Eq.symm (s.tgt d)), Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp t).right)) (Eq.symm (s.tgt e))⟩; try with_reducible rfl))
variable [J.Full] [J.Faithful]
section
omit [J.Full] [J.Faithful]

private def ob (X) := (s.l X).src

private theorem src_l_aux (X) : (s.l X).src = s.ob X := rfl

def lift : C.Map D where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := (s.l X).src
  arr := s.arr
  src_arr := s.src_arr
  tgt_arr := s.tgt_arr
  arr_id' X _ := by
    (focus (rewrite [← (s.l X).arr_inj (s.l X), l_arr_aux, Link.arr_id, F.arr_id, tgt]; rotate_left; (expose_names; exact h); (expose_names; exact h); exact on_iff.mpr ⟨src_id X, tgt_id X⟩; (expose_names; exact h); (expose_names; exact h); exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s X.id) (Eq.trans (src_l_aux s X.id.src) (congrArg (fun x => s.ob x) (src_id X)))) (Eq.symm (src_l_aux s X)), Eq.trans (Eq.trans (tgt_arr s X.id) (Eq.trans (src_l_aux s X.id.tgt) (congrArg (fun x => s.ob x) (tgt_id X)))) (Eq.symm (src_l_aux s X))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id (s.l X).src) (src_l_aux s X)) (Eq.symm (src_l_aux s X)), Eq.trans (Eq.trans (tgt_id (s.l X).src) (src_l_aux s X)) (Eq.symm (src_l_aux s X))⟩; try with_reducible rfl))
  arr_add' f _ _ _ _ := by
    (focus (rewrite [← (s.l f.src).arr_inj (s.l f.tgt), Link.arr_add,
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_add]; rotate_left; (expose_names; exact par_iff.mpr ⟨(par_iff.mp h).left, (par_iff.mp h).right⟩); (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact on_iff.mpr ⟨Eq.symm (par_iff.mp h).left, Eq.symm (par_iff.mp h).right⟩); (expose_names; exact h_1); (expose_names; exact h_2); exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact on_iff.mpr ⟨Eq.refl (f + x).src, Eq.refl (f + x).tgt⟩); (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s f) (Eq.trans (src_l_aux s f.src) (congrArg (fun x => s.ob x) (par_iff.mp h).left))) (Eq.symm (Eq.trans (src_l_aux s f.src) (congrArg (fun x => s.ob x) (par_iff.mp h).left))), Eq.trans (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) (par_iff.mp h).right))) (Eq.symm (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) (par_iff.mp h).right)))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s x) (src_l_aux s x.src)) (Eq.symm (Eq.trans (src_l_aux s f.src) (congrArg (fun x => s.ob x) (par_iff.mp h).left))), Eq.trans (Eq.trans (tgt_arr s x) (src_l_aux s x.tgt)) (Eq.symm (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) (par_iff.mp h).right)))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s (f + x)) (Eq.trans (src_l_aux s (f + x).src) (congrArg (fun x => s.ob x) (Eq.trans (src_add f x) (par_iff.mp h).left)))) (Eq.symm (Eq.trans (src_l_aux s f.src) (congrArg (fun x => s.ob x) (par_iff.mp h).left))), Eq.trans (Eq.trans (tgt_arr s (f + x)) (Eq.trans (src_l_aux s (f + x).tgt) (congrArg (fun x => s.ob x) (Eq.trans (tgt_add f x) (par_iff.mp h).right)))) (Eq.symm (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) (par_iff.mp h).right)))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_add (s.arr f) (s.arr x)) (Eq.trans (src_arr s f) (Eq.trans (src_l_aux s f.src) (congrArg (fun x => s.ob x) (par_iff.mp h).left)))) (Eq.symm (Eq.trans (src_l_aux s f.src) (congrArg (fun x => s.ob x) (par_iff.mp h).left))), Eq.trans (Eq.trans (tgt_add (s.arr f) (s.arr x)) (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) (par_iff.mp h).right)))) (Eq.symm (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) (par_iff.mp h).right)))⟩); try with_reducible rfl))
  arr_comp' g f _ _ _ _ := by
    (focus (rewrite [← (s.l f.src).arr_inj (s.l g.tgt), Link.arr_comp _ (s.l f.tgt),
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_comp]; rotate_left; (expose_names; exact h); (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact h_3); exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact on_iff.mpr ⟨Eq.symm h, Eq.refl g.tgt⟩); (expose_names; exact h_2); (expose_names; exact h_3); exact on_iff.mpr ⟨src_comp g f, tgt_comp g f⟩; (expose_names; exact h_1); (expose_names; exact h_3); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s f) (src_l_aux s f.src)) (Eq.symm (src_l_aux s f.src)), Eq.trans (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) h))) (Eq.symm (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) h)))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s g) (src_l_aux s g.src)) (Eq.symm (Eq.trans (src_l_aux s f.tgt) (congrArg (fun x => s.ob x) h))), Eq.trans (Eq.trans (tgt_arr s g) (src_l_aux s g.tgt)) (Eq.symm (src_l_aux s g.tgt))⟩); exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_arr s (g.comp f)) (Eq.trans (src_l_aux s (g.comp f).src) (congrArg (fun x => s.ob x) (src_comp g f)))) (Eq.symm (src_l_aux s f.src)), Eq.trans (Eq.trans (tgt_arr s (g.comp f)) (Eq.trans (src_l_aux s (g.comp f).tgt) (congrArg (fun x => s.ob x) (tgt_comp g f)))) (Eq.symm (src_l_aux s g.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.arr g) (s.arr f)) (Eq.trans (src_arr s f) (src_l_aux s f.src))) (Eq.symm (src_l_aux s f.src)), Eq.trans (Eq.trans (tgt_comp (s.arr g) (s.arr f)) (Eq.trans (tgt_arr s g) (src_l_aux s g.tgt))) (Eq.symm (src_l_aux s g.tgt))⟩; try with_reducible rfl))
end

@[simp] theorem dom_lift (X) : s.lift.Dom X ↔ F.Dom X := Iff.rfl

theorem src_l (X) : (s.l X).src = s.lift.ob X := rfl

theorem dom_lift_ob (X) : J.Dom (s.lift.ob X) := (s.l X).dom

theorem dom_comp (X) : (J.comp s.lift).Dom X ↔ F.Dom X :=
  ⟨fun d => d.1, fun d => ⟨d, by exact dom_lift_ob s X⟩⟩

theorem l_arr (t : (Sheet.Arr.On f X Y)) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.lift.arr f) = F.arr f := s.l_arr_aux t d e

def compare : (J.comp s.lift).Trans F :=
  Trans.ofApp (fun _ d => d.1) (fun X => (s.l X).iso) (by intros; (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Link.src_iso (s.l X_1)) (congrArg (fun x => J.5 x) (src_l s X_1))) (Eq.symm (comp_ob J s.lift X_1)), Eq.trans (Link.tgt_iso (s.l X_1)) (s.tgt ((dom_lift s X_1).mp ((comp_dom J s.lift X_1).mp h).left))⟩))
    (fun f d e => by (focus (rewrite [← s.l_arr f.on_self d.1 e.1, Link.arr_iso, comp_arr]; rotate_left; exact Eq.trans (s.lift.src_arr f) (Eq.symm (src_l s f.src)); try with_reducible rfl)))

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  unfold compare
  apply Trans.ofApp_app
  exact (comp_dom J s.lift X).mpr ⟨(dom_lift s X).mpr d, dom_lift_ob s X⟩

theorem isIso_compare : s.compare.IsIso := by
  intro X d
  (focus (rewrite [compare_app]; rotate_left; exact (dom_lift s X).mp ((comp_dom J s.lift X).mp d).left; try with_reducible rfl))
  exact (s.l X).isIso

instance [F.Total] : s.lift.Total := ⟨fun _ => by (expose_names; exact (dom_lift s x).mpr (dom_all F x))⟩

instance [F.ClosedSub] : s.lift.ClosedSub := ⟨fun m d => F.dom_mono m d⟩

instance [F.ClosedQuot] : s.lift.ClosedQuot := ⟨fun m d => F.dom_epi m d⟩

instance [F.Faithful] : s.lift.Faithful :=
  faithful_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) s.isIso_compare.faithful

instance [F.Full] : s.lift.Full :=
  full_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) s.isIso_compare.full

instance [J.Total] [F.EssSurj] : s.lift.EssSurj :=
  essSurj_of_comp _ J (s.isIso_compare.essSurj (by intros; (expose_names; exact (comp_dom J s.lift X_1).mpr ⟨(dom_lift s X_1).mpr h, dom_lift_ob s X_1⟩)))
section
variable [J.PP]

instance [J.Reflects] [F.ExactOn] : s.lift.ExactOn :=
  exactOn_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) s.isIso_compare.exactOn

instance [J.Reflects] [F.MidExact] : s.lift.MidExact :=
  midExact_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) s.isIso_compare.midExact
variable [J.Embeds] [F.PP]

def ppData : s.lift.PPData where
  cut X U := (s.l X).liftCut (F.cut U)
  bot {X} _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, cut_bot, Link.cut_bot]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => F.cut ⊥ ≤ x.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) (Cut.wt_bot_le X.full))); exact Link.liftCut_le_full (s.l X) (F.cut ⊥); exact Cut.wt_bot_le (s.l X).src.full; try with_reducible rfl))
  full {X} _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, cut_full, Link.cut_full_of, tgt]; rotate_left; (expose_names; exact (dom_lift s X).mp h); exact Eq.symm (src_l s X); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact Eq.mpr (congrArg (fun x => F.cut X.full ≤ x.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) (le_refl X.full))); exact Link.liftCut_le_full (s.l X) (F.cut X.full); exact Eq.mpr (congrArg (fun x => (s.lift.ob X).full ≤ x.full) (src_l s X)) (le_refl (s.lift.ob X).full); try with_reducible rfl))
  sup {X _ _} _ _ _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_sup, Link.cut_liftCut,
      Link.cut_liftCut, cut_sup]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => F.cut x_1 ≤ x.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) h_2)); (expose_names; exact Eq.mpr (congrArg (fun x_2 => F.cut x ≤ x_2.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) h_1)); (expose_names; exact Eq.mpr (congrArg (fun x_2 => F.cut (x ⊔ x_1) ≤ x_2.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) (sup_le h_1 h_2))); (expose_names; exact Link.liftCut_le_full (s.l X) (F.cut (x ⊔ x_1))); (expose_names; exact sup_le (Link.liftCut_le_full (s.l X) (F.cut x)) (Link.liftCut_le_full (s.l X) (F.cut x_1))); try with_reducible rfl))
  inf {X _ _} _ _ _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_inf, Link.cut_liftCut,
      Link.cut_liftCut, F.cut_inf (X := X)]; rotate_left; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact Eq.mpr (congrArg (fun x => F.cut x_1 ≤ x.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) h_2)); (expose_names; exact Eq.mpr (congrArg (fun x_2 => F.cut x ≤ x_2.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) h_1)); (expose_names; exact Eq.mpr (congrArg (fun x_2 => F.cut (x ⊓ x_1) ≤ x_2.full) (s.tgt ((dom_lift s X).mp h))) (cut_le_full F ((dom_lift s X).mp h) (le_trans inf_le_left h_1))); (expose_names; exact Link.liftCut_le_full (s.l X) (F.cut (x ⊓ x_1))); (expose_names; exact le_trans inf_le_left (Link.liftCut_le_full (s.l X) (F.cut x))); try with_reducible rfl))
  map {f _} _ _ _ := by
    (focus (rewrite [← (s.l f.tgt).cut_inj, Link.cut_liftCut, Link.cut_map (s.l f.src),
      Link.cut_liftCut, l_arr, cut_map]; rotate_left; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s f.tgt).mp h_1); (expose_names; exact h_2); exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s f.tgt).mp h_1); (expose_names; exact Eq.mpr (congrArg (fun x_1 => F.cut x ≤ x_1.full) (s.tgt ((dom_lift s f.src).mp h))) (cut_le_full F ((dom_lift s f.src).mp h) h_2)); exact on_iff.mpr ⟨Eq.trans (s.lift.src_arr f) (Eq.symm (src_l s f.src)), Eq.trans (s.lift.tgt_arr f) (Eq.symm (src_l s f.tgt))⟩; (expose_names; exact Eq.mpr (congrArg (fun x_1 => F.cut (f.map x) ≤ x_1.full) (s.tgt ((dom_lift s f.tgt).mp h_1))) (cut_le_full F ((dom_lift s f.tgt).mp h_1) (map_le_full f x))); (expose_names; exact Link.liftCut_le_full (s.l f.tgt) (F.cut (f.map x))); (expose_names; exact le_trans (map_le_full (s.lift.arr f) (Link.liftCut (s.l f.src) (F.cut x))) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (s.l f.tgt).src.full) (s.lift.tgt_arr f)) (congrArg (fun x => (s.lift.ob f.tgt).full ≤ x.full) (src_l s f.tgt))) (le_refl (s.lift.ob f.tgt).full))); try with_reducible rfl))
  comap {f _} _ _ _ := by
    (focus (rewrite [← (s.l f.src).cut_inj, Link.cut_liftCut, Link.cut_comap _ (s.l f.tgt),
      Link.cut_liftCut, l_arr, cut_comap]; rotate_left; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s f.tgt).mp h_1); (expose_names; exact h_2); exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s f.tgt).mp h_1); (expose_names; exact Eq.mpr (congrArg (fun x_1 => F.cut x ≤ x_1.full) (s.tgt ((dom_lift s f.tgt).mp h_1))) (cut_le_full F ((dom_lift s f.tgt).mp h_1) h_2)); exact on_iff.mpr ⟨Eq.trans (s.lift.src_arr f) (Eq.symm (src_l s f.src)), Eq.trans (s.lift.tgt_arr f) (Eq.symm (src_l s f.tgt))⟩; (expose_names; exact Eq.mpr (congrArg (fun x_1 => F.cut (f.comap x) ≤ x_1.full) (s.tgt ((dom_lift s f.src).mp h))) (cut_le_full F ((dom_lift s f.src).mp h) (comap_le_full f x))); (expose_names; exact Link.liftCut_le_full (s.l f.src) (F.cut (f.comap x))); (expose_names; exact le_trans (comap_le_full (s.lift.arr f) (Link.liftCut (s.l f.tgt) (F.cut x))) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (s.l f.src).src.full) (s.lift.src_arr f)) (congrArg (fun x => (s.lift.ob f.src).full ≤ x.full) (src_l s f.src))) (le_refl (s.lift.ob f.src).full))); try with_reducible rfl))

instance : s.lift.PP := s.ppData.pp

theorem l_cut (d : F.Dom X) (u : U ≤ X.full) :
    (s.l X).cut (s.lift.cut U) = F.cut U := by
  have e : s.lift.cut U = (s.l X).liftCut (F.cut U) := s.ppData.cut_eq d u
  (focus (rewrite [e, Link.cut_liftCut]; rotate_left; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (s.tgt d)) (cut_le_full F d u); try with_reducible rfl))

theorem respects_compare : s.compare.Respects := by
  intro X d U u
  (focus (rewrite [compare_app, comp_cut, ← Link.cut_eq, l_cut]; rotate_left; exact (dom_lift s X).mp ((comp_dom J s.lift X).mp d).left; exact u; exact Eq.mpr (congrArg (fun x => s.lift.cut U ≤ x.full) (src_l s X)) (cut_le_full s.lift ((dom_lift s X).mpr ((dom_lift s X).mp ((comp_dom J s.lift X).mp d).left)) u); exact (dom_lift s X).mp ((comp_dom J s.lift X).mp d).left; try with_reducible rfl))

instance [F.Reflects] : s.lift.Reflects :=
  reflects_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) (s.isIso_compare.reflects s.respects_compare)

instance [F.CutSurj] : s.lift.CutSurj :=
  cutSurj_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) (s.isIso_compare.cutSurj s.respects_compare)

instance [F.Embeds] : s.lift.Embeds where

instance [J.Total] [F.IsEquiv] : s.lift.IsEquiv where
end
variable [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym]

def unit : D.Arr :=
  (s.l 1).liftArr 1 F.unit

def split (X Y : C.Ob) : D.Arr :=
  (s.l (X * Y)).liftArr (s.l X * s.l Y) (F.split X Y)

private theorem src_unit : s.unit.src = s.lift.ob 1 := by unfold unit; exact Eq.trans (Link.src_liftArr (s.l 1) 1 F.unit) (src_l s 1)

omit [J.Full] [J.Faithful] in
private theorem tgt_unit : s.unit.tgt = 1 := by unfold unit; exact Eq.trans (Link.tgt_liftArr (s.l 1) 1 F.unit) (Link.src_one J)

private theorem src_split (X Y) : (s.split X Y).src = s.lift.ob (X * Y) := by
  unfold split
  exact Eq.trans (Link.src_liftArr (s.l (X * Y)) (s.l X * s.l Y) (F.split X Y)) (src_l s (X * Y))

private theorem tgt_split (X Y) :
    (s.split X Y).tgt = s.lift.ob X * s.lift.ob Y := by unfold split; exact Eq.trans (Link.tgt_liftArr (s.l (X * Y)) (s.l X * s.l Y) (F.split X Y)) (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y))))

omit [J.Faithful] in
private theorem l_unit_aux : (s.l 1).arr 1 s.unit = F.unit := by
  (focus (rewrite [unit, Link.arr_liftArr]; rotate_left; exact on_iff.mpr ⟨Eq.trans (Map.src_unit F) (Eq.symm (s.tgt (dom_one F))), Eq.trans (Map.tgt_unit F) (Eq.symm (Link.tgt_one J))⟩; try with_reducible rfl))

omit [J.Faithful] in
private theorem l_split_aux (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.split X Y) = F.split X Y := by
  (focus (rewrite [split, Link.arr_liftArr]; rotate_left; exact on_iff.mpr ⟨Eq.trans (Map.src_split F X Y) (Eq.symm (s.tgt (dom_mul F d e))), Eq.trans (Map.tgt_split F X Y) (Eq.symm (Eq.trans (Link.tgt_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).tgt) (s.tgt d)) (congrArg (fun x => F.ob X * x) (s.tgt e)))))⟩; try with_reducible rfl))

omit [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym] in
private theorem l_id (d : F.Dom X) :
    (s.l X).arr (s.l X) (s.lift.ob X).id = (F.ob X).id := by
  (focus (rewrite [Link.arr_id_of, tgt]; rotate_left; exact d; exact Eq.symm (src_l s X); try with_reducible rfl))

instance : s.lift.Sym where
  dom_one := by exact (dom_lift s 1).mpr (dom_one F)
  dom_mul _ _ := by (expose_names; exact (dom_lift s (X_1 * Y_1)).mpr (dom_mul F ((dom_lift s X_1).mp h) ((dom_lift s Y_1).mp h_1)))
  unit := s.unit
  split := s.split
  unit_on := by exact on_iff.mpr ⟨src_unit s, tgt_unit s⟩
  split_on _ _ := by (expose_names; exact on_iff.mpr ⟨src_split s x x_1, tgt_split s x x_1⟩)
  unit_iso := by
    (focus (rewrite [← (s.l 1).iso_arr_iff_full 1, l_unit_aux]; rotate_left; exact on_iff.mpr ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩; try with_reducible rfl))
    exact iso_unit F
  split_iso X Y _ _ := by
    (focus (rewrite [← (s.l (X * Y)).iso_arr_iff_full (s.l X * s.l Y), l_split_aux]; rotate_left; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s Y).mp h_1); exact on_iff.mpr ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y)))))⟩; try with_reducible rfl))
    (expose_names; exact iso_split F ((dom_lift s X).mp h) ((dom_lift s Y).mp h_1))
  split_one_mul X _ := by
    (focus (rewrite [← (s.l (1 * X)).arr_inj (1 * s.l X),
      Link.arr_comp _ (s.l 1 * s.l X), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_one_mul,
      one_mul, one_mul, l_id]; rotate_left; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s X).mp h); exact dom_one F; (expose_names; exact (dom_lift s X).mp h); exact on_iff.mpr ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩; exact on_iff.mpr ⟨Eq.trans (src_id (s.lift.ob X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (s.lift.ob X)) (Eq.symm (src_l s X))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_split s 1 X) (congrArg (fun x => s.lift.5 x) (one_mul X))) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => s.lift.5 x) (one_mul X)))), Eq.trans (tgt_split s 1 X) (Eq.symm (Eq.trans (Link.src_mul (s.l 1) (s.l X)) (Eq.trans (congrArg (fun x => x * (s.l X).src) (src_l s 1)) (congrArg (fun x => s.lift.ob 1 * x) (src_l s X)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul s.unit (s.lift.ob X).id) (Eq.trans (congrArg (fun x => x * (s.lift.ob X).id.src) (src_unit s)) (congrArg (fun x => s.lift.ob 1 * x) (src_id (s.lift.ob X))))) (Eq.symm (Eq.trans (Link.src_mul (s.l 1) (s.l X)) (Eq.trans (congrArg (fun x => x * (s.l X).src) (src_l s 1)) (congrArg (fun x => s.lift.ob 1 * x) (src_l s X))))), Eq.trans (Eq.trans (tgt_mul s.unit (s.lift.ob X).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.lift.ob X).id.tgt) (tgt_unit s)) (congrArg (fun x => 1 * x) (tgt_id (s.lift.ob X)))) (one_mul (s.lift.ob X)))) (Eq.symm (Eq.trans (Link.src_mul 1 (s.l X)) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.l X).src) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (s.lift.ob X)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.unit * (s.lift.ob X).id) (s.split 1 X)) (Eq.trans (src_split s 1 X) (congrArg (fun x => s.lift.5 x) (one_mul X)))) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => s.lift.5 x) (one_mul X)))), Eq.trans (Eq.trans (tgt_comp (s.unit * (s.lift.ob X).id) (s.split 1 X)) (Eq.trans (tgt_mul s.unit (s.lift.ob X).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.lift.ob X).id.tgt) (tgt_unit s)) (congrArg (fun x => 1 * x) (tgt_id (s.lift.ob X)))) (one_mul (s.lift.ob X))))) (Eq.symm (Eq.trans (Link.src_mul 1 (s.l X)) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.l X).src) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (s.lift.ob X)))))⟩; exact on_iff.mpr ⟨Eq.trans (src_id (s.lift.ob X)) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => s.lift.5 x) (one_mul X)))), Eq.trans (tgt_id (s.lift.ob X)) (Eq.symm (Eq.trans (Link.src_mul 1 (s.l X)) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.l X).src) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (s.lift.ob X)))))⟩; try with_reducible rfl))
  split_mul_one X _ := by
    (focus (rewrite [← (s.l (X * 1)).arr_inj (s.l X * 1),
      Link.arr_comp _ (s.l X * s.l 1), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_mul_one,
      mul_one, mul_one, l_id]; rotate_left; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s X).mp h); exact dom_one F; exact on_iff.mpr ⟨Eq.trans (src_id (s.lift.ob X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (s.lift.ob X)) (Eq.symm (src_l s X))⟩; exact on_iff.mpr ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_split s X 1) (congrArg (fun x => s.lift.5 x) (mul_one X))) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => s.lift.5 x) (mul_one X)))), Eq.trans (tgt_split s X 1) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l 1)) (Eq.trans (congrArg (fun x => x * (s.l 1).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s 1)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.lift.ob X).id s.unit) (Eq.trans (congrArg (fun x => x * s.unit.src) (src_id (s.lift.ob X))) (congrArg (fun x => s.lift.ob X * x) (src_unit s)))) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l 1)) (Eq.trans (congrArg (fun x => x * (s.l 1).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s 1))))), Eq.trans (Eq.trans (tgt_mul (s.lift.ob X).id s.unit) (Eq.trans (Eq.trans (congrArg (fun x => x * s.unit.tgt) (tgt_id (s.lift.ob X))) (congrArg (fun x => s.lift.ob X * x) (tgt_unit s))) (mul_one (s.lift.ob X)))) (Eq.symm (Eq.trans (Link.src_mul (s.l X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (Link.src_one J))) (mul_one (s.lift.ob X)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp ((s.lift.ob X).id * s.unit) (s.split X 1)) (Eq.trans (src_split s X 1) (congrArg (fun x => s.lift.5 x) (mul_one X)))) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => s.lift.5 x) (mul_one X)))), Eq.trans (Eq.trans (tgt_comp ((s.lift.ob X).id * s.unit) (s.split X 1)) (Eq.trans (tgt_mul (s.lift.ob X).id s.unit) (Eq.trans (Eq.trans (congrArg (fun x => x * s.unit.tgt) (tgt_id (s.lift.ob X))) (congrArg (fun x => s.lift.ob X * x) (tgt_unit s))) (mul_one (s.lift.ob X))))) (Eq.symm (Eq.trans (Link.src_mul (s.l X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (Link.src_one J))) (mul_one (s.lift.ob X)))))⟩; exact on_iff.mpr ⟨Eq.trans (src_id (s.lift.ob X)) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => s.lift.5 x) (mul_one X)))), Eq.trans (tgt_id (s.lift.ob X)) (Eq.symm (Eq.trans (Link.src_mul (s.l X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (Link.src_one J))) (mul_one (s.lift.ob X)))))⟩; try with_reducible rfl))
  split_assoc X Y Z _ _ _ := by
    (focus (rewrite [← (s.l (X * Y * Z)).arr_inj (s.l X * s.l Y * s.l Z),
      Link.arr_comp _ (s.l (X * Y) * s.l Z), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      mul_assoc, mul_assoc,
      Link.arr_comp _ (s.l X * s.l (Y * Z)), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      F.split_assoc]; rotate_left; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s Y).mp h_1); (expose_names; exact (dom_lift s Z).mp h_2); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact dom_mul F ((dom_lift s Y).mp h_1) ((dom_lift s Z).mp h_2)); (expose_names; exact (dom_lift s Y).mp h_1); (expose_names; exact (dom_lift s Z).mp h_2); exact on_iff.mpr ⟨Eq.trans (src_id (s.lift.ob X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (s.lift.ob X)) (Eq.symm (src_l s X))⟩; exact on_iff.mpr ⟨Eq.trans (src_split s Y Z) (Eq.symm (src_l s (Y * Z))), Eq.trans (tgt_split s Y Z) (Eq.symm (Eq.trans (Link.src_mul (s.l Y) (s.l Z)) (Eq.trans (congrArg (fun x => x * (s.l Z).src) (src_l s Y)) (congrArg (fun x => s.lift.ob Y * x) (src_l s Z)))))⟩; exact on_iff.mpr ⟨Eq.trans (src_split s X (Y * Z)) (Eq.symm (src_l s (X * (Y * Z)))), Eq.trans (tgt_split s X (Y * Z)) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l (Y * Z))) (Eq.trans (congrArg (fun x => x * (s.l (Y * Z)).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s (Y * Z))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.lift.ob X).id (s.split Y Z)) (Eq.trans (congrArg (fun x => x * (s.split Y Z).src) (src_id (s.lift.ob X))) (congrArg (fun x => s.lift.ob X * x) (src_split s Y Z)))) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l (Y * Z))) (Eq.trans (congrArg (fun x => x * (s.l (Y * Z)).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s (Y * Z)))))), Eq.trans (Eq.trans (tgt_mul (s.lift.ob X).id (s.split Y Z)) (Eq.trans (congrArg (fun x => x * (s.split Y Z).tgt) (tgt_id (s.lift.ob X))) (congrArg (fun x => s.lift.ob X * x) (tgt_split s Y Z)))) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l Y * s.l Z)) (Eq.trans (congrArg (fun x => x * (s.l Y * s.l Z).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (Eq.trans (Link.src_mul (s.l Y) (s.l Z)) (Eq.trans (congrArg (fun x => x * (s.l Z).src) (src_l s Y)) (congrArg (fun x => s.lift.ob Y * x) (src_l s Z))))))))⟩; (expose_names; exact (dom_lift s Z).mp h_2); (expose_names; exact dom_mul F ((dom_lift s X).mp h) ((dom_lift s Y).mp h_1)); (expose_names; exact (dom_lift s Z).mp h_2); (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s Y).mp h_1); exact on_iff.mpr ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y)))))⟩; exact on_iff.mpr ⟨Eq.trans (src_id (s.lift.ob Z)) (Eq.symm (src_l s Z)), Eq.trans (tgt_id (s.lift.ob Z)) (Eq.symm (src_l s Z))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_split s (X * Y) Z) (congrArg (fun x => s.lift.5 x) (mul_assoc X Y Z))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => s.lift.5 x) (mul_assoc X Y Z)))), Eq.trans (tgt_split s (X * Y) Z) (Eq.symm (Eq.trans (Link.src_mul (s.l (X * Y)) (s.l Z)) (Eq.trans (congrArg (fun x => x * (s.l Z).src) (src_l s (X * Y))) (congrArg (fun x => s.lift.ob (X * Y) * x) (src_l s Z)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.split X Y) (s.lift.ob Z).id) (Eq.trans (congrArg (fun x => x * (s.lift.ob Z).id.src) (src_split s X Y)) (congrArg (fun x => s.lift.ob (X * Y) * x) (src_id (s.lift.ob Z))))) (Eq.symm (Eq.trans (Link.src_mul (s.l (X * Y)) (s.l Z)) (Eq.trans (congrArg (fun x => x * (s.l Z).src) (src_l s (X * Y))) (congrArg (fun x => s.lift.ob (X * Y) * x) (src_l s Z))))), Eq.trans (Eq.trans (tgt_mul (s.split X Y) (s.lift.ob Z).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.lift.ob Z).id.tgt) (tgt_split s X Y)) (congrArg (fun x => s.lift.ob X * s.lift.ob Y * x) (tgt_id (s.lift.ob Z)))) (mul_assoc (s.lift.ob X) (s.lift.ob Y) (s.lift.ob Z)))) (Eq.symm (Eq.trans (Link.src_mul (s.l X * s.l Y) (s.l Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.l Z).src) (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y))))) (congrArg (fun x => s.lift.ob X * s.lift.ob Y * x) (src_l s Z))) (mul_assoc (s.lift.ob X) (s.lift.ob Y) (s.lift.ob Z)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.split X Y * (s.lift.ob Z).id) (s.split (X * Y) Z)) (Eq.trans (src_split s (X * Y) Z) (congrArg (fun x => s.lift.5 x) (mul_assoc X Y Z)))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => s.lift.5 x) (mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp (s.split X Y * (s.lift.ob Z).id) (s.split (X * Y) Z)) (Eq.trans (tgt_mul (s.split X Y) (s.lift.ob Z).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.lift.ob Z).id.tgt) (tgt_split s X Y)) (congrArg (fun x => s.lift.ob X * s.lift.ob Y * x) (tgt_id (s.lift.ob Z)))) (mul_assoc (s.lift.ob X) (s.lift.ob Y) (s.lift.ob Z))))) (Eq.symm (Eq.trans (Link.src_mul (s.l X * s.l Y) (s.l Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.l Z).src) (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y))))) (congrArg (fun x => s.lift.ob X * s.lift.ob Y * x) (src_l s Z))) (mul_assoc (s.lift.ob X) (s.lift.ob Y) (s.lift.ob Z)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp ((s.lift.ob X).id * s.split Y Z) (s.split X (Y * Z))) (src_split s X (Y * Z))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => s.lift.5 x) (mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp ((s.lift.ob X).id * s.split Y Z) (s.split X (Y * Z))) (Eq.trans (tgt_mul (s.lift.ob X).id (s.split Y Z)) (Eq.trans (congrArg (fun x => x * (s.split Y Z).tgt) (tgt_id (s.lift.ob X))) (congrArg (fun x => s.lift.ob X * x) (tgt_split s Y Z))))) (Eq.symm (Eq.trans (Link.src_mul (s.l X * s.l Y) (s.l Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.l Z).src) (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y))))) (congrArg (fun x => s.lift.ob X * s.lift.ob Y * x) (src_l s Z))) (mul_assoc (s.lift.ob X) (s.lift.ob Y) (s.lift.ob Z)))))⟩; try with_reducible rfl))
  natural f g _ _ _ _ := by
    (focus (rewrite [← (s.l (f.src * g.src)).arr_inj (s.l f.tgt * s.l g.tgt),
      Link.arr_comp _ (s.l f.src * s.l g.src), Link.arr_mul,
      l_arr, l_arr, l_split_aux,
      Link.arr_comp _ (s.l (f.tgt * g.tgt)), l_split_aux, l_arr, F.split_nat]; rotate_left; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s f.tgt).mp h_1); (expose_names; exact (dom_lift s g.src).mp h_2); (expose_names; exact (dom_lift s g.tgt).mp h_3); exact on_iff.mpr ⟨src_mul f g, tgt_mul f g⟩; (expose_names; exact dom_mul F ((dom_lift s f.src).mp h) ((dom_lift s g.src).mp h_2)); (expose_names; exact dom_mul F ((dom_lift s f.tgt).mp h_1) ((dom_lift s g.tgt).mp h_3)); (expose_names; exact (dom_lift s f.tgt).mp h_1); (expose_names; exact (dom_lift s g.tgt).mp h_3); exact on_iff.mpr ⟨Eq.trans (Eq.trans (s.lift.src_arr (f * g)) (congrArg (fun x => s.lift.5 x) (src_mul f g))) (Eq.symm (src_l s (f.src * g.src))), Eq.trans (Eq.trans (s.lift.tgt_arr (f * g)) (congrArg (fun x => s.lift.5 x) (tgt_mul f g))) (Eq.symm (src_l s (f.tgt * g.tgt)))⟩; exact on_iff.mpr ⟨Eq.trans (src_split s f.tgt g.tgt) (Eq.symm (src_l s (f.tgt * g.tgt))), Eq.trans (tgt_split s f.tgt g.tgt) (Eq.symm (Eq.trans (Link.src_mul (s.l f.tgt) (s.l g.tgt)) (Eq.trans (congrArg (fun x => x * (s.l g.tgt).src) (src_l s f.tgt)) (congrArg (fun x => s.lift.ob f.tgt * x) (src_l s g.tgt)))))⟩; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s g.src).mp h_2); exact on_iff.mpr ⟨Eq.refl g.src, Eq.refl g.tgt⟩; (expose_names; exact (dom_lift s g.src).mp h_2); (expose_names; exact (dom_lift s g.tgt).mp h_3); exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; (expose_names; exact (dom_lift s f.src).mp h); (expose_names; exact (dom_lift s f.tgt).mp h_1); exact on_iff.mpr ⟨Eq.trans (s.lift.src_arr f) (Eq.symm (src_l s f.src)), Eq.trans (s.lift.tgt_arr f) (Eq.symm (src_l s f.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (s.lift.src_arr g) (Eq.symm (src_l s g.src)), Eq.trans (s.lift.tgt_arr g) (Eq.symm (src_l s g.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_split s f.src g.src) (Eq.symm (src_l s (f.src * g.src))), Eq.trans (tgt_split s f.src g.src) (Eq.symm (Eq.trans (Link.src_mul (s.l f.src) (s.l g.src)) (Eq.trans (congrArg (fun x => x * (s.l g.src).src) (src_l s f.src)) (congrArg (fun x => s.lift.ob f.src * x) (src_l s g.src)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.lift.arr f) (s.lift.arr g)) (Eq.trans (congrArg (fun x => x * (s.lift.arr g).src) (s.lift.src_arr f)) (congrArg (fun x => s.lift.ob f.src * x) (s.lift.src_arr g)))) (Eq.symm (Eq.trans (Link.src_mul (s.l f.src) (s.l g.src)) (Eq.trans (congrArg (fun x => x * (s.l g.src).src) (src_l s f.src)) (congrArg (fun x => s.lift.ob f.src * x) (src_l s g.src))))), Eq.trans (Eq.trans (tgt_mul (s.lift.arr f) (s.lift.arr g)) (Eq.trans (congrArg (fun x => x * (s.lift.arr g).tgt) (s.lift.tgt_arr f)) (congrArg (fun x => s.lift.ob f.tgt * x) (s.lift.tgt_arr g)))) (Eq.symm (Eq.trans (Link.src_mul (s.l f.tgt) (s.l g.tgt)) (Eq.trans (congrArg (fun x => x * (s.l g.tgt).src) (src_l s f.tgt)) (congrArg (fun x => s.lift.ob f.tgt * x) (src_l s g.tgt)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.lift.arr f * s.lift.arr g) (s.split f.src g.src)) (src_split s f.src g.src)) (Eq.symm (src_l s (f.src * g.src))), Eq.trans (Eq.trans (tgt_comp (s.lift.arr f * s.lift.arr g) (s.split f.src g.src)) (Eq.trans (tgt_mul (s.lift.arr f) (s.lift.arr g)) (Eq.trans (congrArg (fun x => x * (s.lift.arr g).tgt) (s.lift.tgt_arr f)) (congrArg (fun x => s.lift.ob f.tgt * x) (s.lift.tgt_arr g))))) (Eq.symm (Eq.trans (Link.src_mul (s.l f.tgt) (s.l g.tgt)) (Eq.trans (congrArg (fun x => x * (s.l g.tgt).src) (src_l s f.tgt)) (congrArg (fun x => s.lift.ob f.tgt * x) (src_l s g.tgt)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.split f.tgt g.tgt) (s.lift.arr (f * g))) (Eq.trans (s.lift.src_arr (f * g)) (congrArg (fun x => s.lift.5 x) (src_mul f g)))) (Eq.symm (src_l s (f.src * g.src))), Eq.trans (Eq.trans (tgt_comp (s.split f.tgt g.tgt) (s.lift.arr (f * g))) (tgt_split s f.tgt g.tgt)) (Eq.symm (Eq.trans (Link.src_mul (s.l f.tgt) (s.l g.tgt)) (Eq.trans (congrArg (fun x => x * (s.l g.tgt).src) (src_l s f.tgt)) (congrArg (fun x => s.lift.ob f.tgt * x) (src_l s g.tgt)))))⟩; try with_reducible rfl))
  swap X Y _ _ := by
    (focus (rewrite [← (s.l (X * Y)).arr_inj (s.l Y * s.l X),
      Link.arr_comp _ (s.l X * s.l Y), Link.arr_swap_of, tgt, tgt, l_split_aux,
      Link.arr_comp _ (s.l (Y * X)), l_split_aux, l_arr, F.split_swap]; rotate_left; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s Y).mp h_1); exact on_iff.mpr ⟨src_swap X Y, tgt_swap X Y⟩; (expose_names; exact dom_mul F ((dom_lift s X).mp h) ((dom_lift s Y).mp h_1)); (expose_names; exact dom_mul F ((dom_lift s Y).mp h_1) ((dom_lift s X).mp h)); (expose_names; exact (dom_lift s Y).mp h_1); (expose_names; exact (dom_lift s X).mp h); exact on_iff.mpr ⟨Eq.trans (Eq.trans (s.lift.src_arr (X.swap Y)) (congrArg (fun x => s.lift.5 x) (src_swap X Y))) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (s.lift.tgt_arr (X.swap Y)) (congrArg (fun x => s.lift.5 x) (tgt_swap X Y))) (Eq.symm (src_l s (Y * X)))⟩; exact on_iff.mpr ⟨Eq.trans (src_split s Y X) (Eq.symm (src_l s (Y * X))), Eq.trans (tgt_split s Y X) (Eq.symm (Eq.trans (Link.src_mul (s.l Y) (s.l X)) (Eq.trans (congrArg (fun x => x * (s.l X).src) (src_l s Y)) (congrArg (fun x => s.lift.ob Y * x) (src_l s X)))))⟩; (expose_names; exact (dom_lift s X).mp h); (expose_names; exact (dom_lift s Y).mp h_1); (expose_names; exact (dom_lift s Y).mp h_1); (expose_names; exact (dom_lift s X).mp h); exact Eq.symm (src_l s X); exact Eq.symm (src_l s Y); exact on_iff.mpr ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y)))))⟩; exact on_iff.mpr ⟨Eq.trans (src_swap (s.lift.ob X) (s.lift.ob Y)) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (src_l s X)) (congrArg (fun x => s.lift.ob X * x) (src_l s Y))))), Eq.trans (tgt_swap (s.lift.ob X) (s.lift.ob Y)) (Eq.symm (Eq.trans (Link.src_mul (s.l Y) (s.l X)) (Eq.trans (congrArg (fun x => x * (s.l X).src) (src_l s Y)) (congrArg (fun x => s.lift.ob Y * x) (src_l s X)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp ((s.lift.ob X).swap (s.lift.ob Y)) (s.split X Y)) (src_split s X Y)) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (tgt_comp ((s.lift.ob X).swap (s.lift.ob Y)) (s.split X Y)) (tgt_swap (s.lift.ob X) (s.lift.ob Y))) (Eq.symm (Eq.trans (Link.src_mul (s.l Y) (s.l X)) (Eq.trans (congrArg (fun x => x * (s.l X).src) (src_l s Y)) (congrArg (fun x => s.lift.ob Y * x) (src_l s X)))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.split Y X) (s.lift.arr (X.swap Y))) (Eq.trans (s.lift.src_arr (X.swap Y)) (congrArg (fun x => s.lift.5 x) (src_swap X Y)))) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (tgt_comp (s.split Y X) (s.lift.arr (X.swap Y))) (tgt_split s Y X)) (Eq.symm (Eq.trans (Link.src_mul (s.l Y) (s.l X)) (Eq.trans (congrArg (fun x => x * (s.l X).src) (src_l s Y)) (congrArg (fun x => s.lift.ob Y * x) (src_l s X)))))⟩; try with_reducible rfl))

theorem l_unit : (s.l 1).arr 1 s.lift.unit = F.unit := s.l_unit_aux

theorem l_split (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.lift.split X Y) = F.split X Y :=
  s.l_split_aux d e

theorem monoidal_compare : s.compare.Monoidal where
  unit := by (focus (rewrite [compare_app, comp_unit, ← s.l_unit, Link.arr_iso, Link.iso_one]; rotate_left; exact Eq.trans (Map.src_unit s.lift) (Eq.symm (src_l s 1)); exact dom_one F; try with_reducible rfl))
  split _ _ d e := by
    (focus (rewrite [compare_app, compare_app, compare_app, comp_split,
      ← s.l_split d.1 e.1, Link.arr_iso, Link.iso_mul, comp_assoc,
      src_l, src_l]; rotate_left; (expose_names; exact Eq.trans (Map.src_split s.lift x x_1) (Eq.symm (src_l s (x * x_1)))); (expose_names; exact (dom_lift s x_1).mp ((comp_dom J s.lift x_1).mp e).left); (expose_names; exact (dom_lift s x).mp ((comp_dom J s.lift x).mp d).left); (expose_names; exact dom_mul F ((dom_lift s x).mp ((comp_dom J s.lift x).mp d).left) ((dom_lift s x_1).mp ((comp_dom J s.lift x_1).mp e).left)); try with_reducible rfl))

instance [C.Rectangle] [D.Rectangle] [E.Rectangle] [J.PP] [J.Embeds] [J.Rect]
    [F.PP] [F.Rect] : s.lift.Rect :=
  rect_of_comp _ J (by intros; (expose_names; exact dom_lift_ob s X_1)) (s.isIso_compare.rect s.respects_compare s.monoidal_compare)
end LiftData
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Maps.Reassociate.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {A B C D : Sheet}

theorem assoc_dom (H : C.Map D) (G : B.Map C) (F : A.Map B) (X) :
    ((H.comp G).comp F).Dom X ↔ (H.comp (G.comp F)).Dom X := and_assoc.symm
variable [A.Tensor] [B.Tensor] [C.Tensor] [D.Tensor]
section
variable (H : C.Map D) (G : B.Map C) (F : A.Map B) [H.Sym] [G.Sym] [F.Sym]

theorem assoc_unit :
    ((H.comp G).comp F).unit = (H.comp (G.comp F)).unit := by
  have := ((H.comp G).comp F).dom_one
  have := (H.comp G).dom_one
  (focus (rewrite [comp_unit, comp_unit, comp_arr, comp_unit, comp_unit,
    comp_assoc, H.arr_comp]; rotate_left; exact Eq.trans (Eq.trans (G.tgt_arr F.unit) (congrArg (fun x => G.5 x) (tgt_unit F))) (Eq.symm (src_unit G)); (expose_names; exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (G.src_arr F.unit) (congrArg (fun x => G.5 x) (src_unit F)))) ((comp_dom H G (F.ob 1)).mp ((comp_dom (comp H G) F 1).mp this_1).right).right); exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (G.tgt_arr F.unit) (congrArg (fun x => G.5 x) (tgt_unit F)))) ((comp_dom H G 1).mp this).right; exact Eq.mpr (congrArg (fun x => H.1 x) (tgt_unit G)) (dom_one H); try with_reducible rfl))

theorem assoc_split {X Y} (d : ((H.comp G).comp F).Dom X) (e : ((H.comp G).comp F).Dom Y) :
    ((H.comp G).comp F).split X Y = (H.comp (G.comp F)).split X Y := by
  have := ((H.comp G).comp F).dom_mul d e
  have : (H.comp G).Dom (F.ob X * F.ob Y) := (H.comp G).dom_mul (by exact (comp_dom H G (F.ob X)).mpr ⟨((comp_dom H G (F.ob X)).mp ((comp_dom (comp H G) F X).mp d).right).left, ((comp_dom H G (F.ob X)).mp ((comp_dom (comp H G) F X).mp d).right).right⟩) (by exact (comp_dom H G (F.ob Y)).mpr ⟨((comp_dom H G (F.ob Y)).mp ((comp_dom (comp H G) F Y).mp e).right).left, ((comp_dom H G (F.ob Y)).mp ((comp_dom (comp H G) F Y).mp e).right).right⟩)
  (focus (rewrite [comp_split, comp_split, comp_arr, comp_split, comp_split,
    comp_assoc, H.arr_comp, comp_ob, comp_ob]; rotate_left; exact Eq.trans (Eq.trans (G.tgt_arr (F.split X Y)) (congrArg (fun x => G.5 x) (tgt_split F X Y))) (Eq.symm (src_split G (F.ob X) (F.ob Y))); (expose_names; exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (G.src_arr (F.split X Y)) (congrArg (fun x => G.5 x) (src_split F X Y)))) ((comp_dom H G (F.ob (X * Y))).mp ((comp_dom (comp H G) F (X * Y)).mp this_1).right).right); exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (G.tgt_arr (F.split X Y)) (congrArg (fun x => G.5 x) (tgt_split F X Y)))) ((comp_dom H G (F.ob X * F.ob Y)).mp this).right; exact Eq.mpr (congrArg (fun x => H.1 x) (tgt_split G (F.ob X) (F.ob Y))) (dom_mul H ((comp_dom H G (F.ob X)).mp ((comp_dom (comp H G) F X).mp d).right).right ((comp_dom H G (F.ob Y)).mp ((comp_dom (comp H G) F Y).mp e).right).right); try with_reducible rfl))
end
section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]
section
variable (F : B.Map C) [F.Sym]

theorem inclusion_comp_unit :
    ((inclusion P).comp F).unit = F.unit := by
  (focus (rewrite [comp_unit, inclusion_unit, inclusion_arr, ← id_one, id_comp]; rotate_left; exact tgt_unit F; try with_reducible rfl))

theorem inclusion_comp_split (X Y) :
    ((inclusion P).comp F).split X Y = F.split X Y := by
  (focus (rewrite [comp_split, inclusion_split, inclusion_arr, id_comp]; rotate_left; exact tgt_split F X Y; try with_reducible rfl))
end
variable (G : C.Map D) [G.Sym]

theorem comp_inclusion_unit :
    (G.comp (inclusion P)).unit = G.unit := by
  (focus (rewrite [comp_unit, inclusion_unit, ← id_one, arr_id, comp_id]; rotate_left; exact src_unit G; exact dom_one G; try with_reducible rfl))

theorem comp_inclusion_split {X Y} (d : G.Dom X) (e : G.Dom Y) :
    (G.comp (inclusion P)).split X Y = G.split X Y := by
  (focus (rewrite [comp_split, inclusion_split, arr_id, inclusion_ob, inclusion_ob, comp_id]; rotate_left; exact src_split G X Y; exact dom_mul G d e; try with_reducible rfl))
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Maps.Replace.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet}

structure Section (F : C.Map D) where
  l : C.Ob → F.Link
  src {X} : F.Dom X → (l X).src = X
namespace Section
variable {F : C.Map D} (s : F.Section)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def liftData : F.LiftData D.idMap where
  l X := ⟨(s.l X).tgt, F.ob (s.l X).src, by exact (inclusion_dom (fun x => True) (s.l X).tgt).mpr True.intro, (s.l X).iso.inv,
    by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_inv (s.l X).iso) (Link.tgt_iso (s.l X))) (Eq.symm (inclusion_ob (fun x => True) (s.l X).tgt)), Eq.trans (tgt_inv (s.l X).iso) (Link.src_iso (s.l X))⟩, by exact Iso.inv (s.l X).isIso⟩
  tgt d := congrArg F.ob (s.src d)

abbrev replace : C.Map D := s.liftData.lift

theorem dom_replace (X) : s.replace.Dom X ↔ F.Dom X := Iff.rfl

theorem ob_replace (X) : s.replace.ob X = (s.l X).tgt := rfl

theorem tgt (X) : (s.l X).tgt = s.replace.ob X := rfl

private def back : s.replace.Trans F where
  dom d := d
  app := s.liftData.compare.app
  on X := s.liftData.compare.on X
  natural' f _ _ := s.liftData.compare.natural (by (expose_names; exact (comp_dom (idMap D) s.liftData.lift f.src).mpr ⟨(LiftData.dom_lift s.liftData f.src).mpr ((LiftData.dom_lift s.liftData f.src).mp h), (inclusion_dom (fun x => True) (s.liftData.lift.ob f.src)).mpr True.intro⟩)) (by (expose_names; exact (comp_dom (idMap D) s.liftData.lift f.tgt).mpr ⟨(LiftData.dom_lift s.liftData f.tgt).mpr ((LiftData.dom_lift s.liftData f.tgt).mp h_1), (inclusion_dom (fun x => True) (s.liftData.lift.ob f.tgt)).mpr True.intro⟩))

private theorem backIso : s.back.IsIso := fun X _ => s.liftData.isIso_compare X (by (expose_names; exact (comp_dom (idMap D) s.liftData.lift X).mpr ⟨(LiftData.dom_lift s.liftData X).mpr ((LiftData.dom_lift s.liftData X).mp h), (inclusion_dom (fun x => True) (s.liftData.lift.ob X)).mpr True.intro⟩))

def compare : F.Trans s.replace :=
  s.back.inv s.backIso (fun _ d => d)

theorem isIso_compare : s.compare.IsIso :=
  Trans.isIso_inv s.backIso _

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  change (s.liftData.compare.app X).inv = _
  rw [s.liftData.compare_app d]
  exact (s.l X).isIso.inv_inv

theorem compare_link (d : F.Dom X) : s.compare.link X = s.l X := by
  have i := s.isIso_compare
  apply Link.ext (by exact Eq.trans (Trans.src_link d (Trans.IsIso.iso_app i d)) (Eq.symm (s.src d)))
  (focus (rewrite [Trans.iso_link, compare_app]; rotate_left; exact d; exact d; exact Trans.IsIso.iso_app i d; try with_reducible rfl))

theorem replace_arr (t : (Sheet.Arr.On f X Y)) (d : F.Dom X) (e : F.Dom Y) :
    s.replace.arr f = (s.l X).arr (s.l Y) f := by
  rw [← s.compare_link d, ← s.compare_link e, s.isIso_compare.link_arr t d e]
section
variable [F.PP]

private theorem backRespects : s.back.Respects :=
  fun X _ U u => s.liftData.respects_compare X (by (expose_names; exact (comp_dom (idMap D) s.liftData.lift X).mpr ⟨(LiftData.dom_lift s.liftData X).mpr ((LiftData.dom_lift s.liftData X).mp h), (inclusion_dom (fun x => True) (s.liftData.lift.ob X)).mpr True.intro⟩)) U u

theorem respects_compare : s.compare.Respects := s.backRespects.inv s.backIso _

theorem replace_cut (d : F.Dom X) (u : U ≤ X.full) :
    s.replace.cut U = (s.l X).cut U := by
  rw [← s.compare_link d, s.isIso_compare.link_cut s.respects_compare d u]
end
section
variable [C.Tensor] [D.Tensor] [F.Sym]

private theorem backMonoidal : s.back.Monoidal where
  unit := by
    have h := s.liftData.monoidal_compare.unit
    rw [inclusion_comp_unit] at h
    exact h
  split X Y _ _ := by
    have h := s.liftData.monoidal_compare.split X Y (by (expose_names; exact (comp_dom (idMap D) s.liftData.lift X).mpr ⟨(LiftData.dom_lift s.liftData X).mpr ((LiftData.dom_lift s.liftData X).mp h), (inclusion_dom (fun x => True) (s.liftData.lift.ob X)).mpr True.intro⟩)) (by (expose_names; exact (comp_dom (idMap D) s.liftData.lift Y).mpr ⟨(LiftData.dom_lift s.liftData Y).mpr ((LiftData.dom_lift s.liftData Y).mp h_1), (inclusion_dom (fun x => True) (s.liftData.lift.ob Y)).mpr True.intro⟩))
    rw [inclusion_comp_split] at h
    exact h

theorem monoidal_compare : s.compare.Monoidal := s.backMonoidal.inv s.backIso _

theorem replace_unit : s.replace.unit = (s.l 1).cmp 1 := by
  apply (s.l 1).isIso.epi.cancel (by exact Eq.trans (Eq.trans (Link.tgt_iso (s.l 1)) (tgt s 1)) (Eq.symm (src_unit s.replace))) (by exact Eq.trans (Eq.trans (Link.tgt_iso (s.l 1)) (tgt s 1)) (Eq.symm (Eq.trans (Link.src_cmp (s.l 1) 1) (tgt s 1))))
  (focus (rewrite [Link.cmp_iso, ← compare_app, s.monoidal_compare.unit, Link.iso_one]; rotate_left; exact dom_one F; exact Eq.trans (s.src (dom_one F)) (Eq.symm (Link.src_one F)); try with_reducible rfl))

theorem replace_split (d : F.Dom X) (e : F.Dom Y) :
    s.replace.split X Y = (s.l (X * Y)).cmp (s.l X * s.l Y) := by
  apply (s.l (X * Y)).isIso.epi.cancel (by exact Eq.trans (Eq.trans (Link.tgt_iso (s.l (X * Y))) (tgt s (X * Y))) (Eq.symm (src_split s.replace X Y))) (by exact Eq.trans (Eq.trans (Link.tgt_iso (s.l (X * Y))) (tgt s (X * Y))) (Eq.symm (Eq.trans (Link.src_cmp (s.l (X * Y)) (s.l X * s.l Y)) (tgt s (X * Y)))))
  (focus (rewrite [Link.cmp_iso, ← compare_app, s.monoidal_compare.split,
    compare_app, compare_app, Link.iso_mul, src, src]; rotate_left; exact e; exact d; exact e; exact d; exact d; exact e; exact dom_mul F d e; exact Eq.trans (s.src (dom_mul F d e)) (Eq.symm (Eq.trans (Link.src_mul (s.l X) (s.l Y)) (Eq.trans (congrArg (fun x => x * (s.l Y).src) (s.src d)) (congrArg (fun x => X * x) (s.src e))))); try with_reducible rfl))
end

theorem strictAdd (zero : s.l 0 = 0)
    (plus : ∀ X Y, F.Dom X → F.Dom Y → s.l ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (s.l X) (s.l Y))) :
    s.replace.StrictAdd where
  zero := by rw [ob_replace, zero, Link.tgt_zero]
  fst X Y _ _ := by
    (focus (rewrite [s.replace_arr (by exact on_iff.mpr ⟨src_fstP X Y, tgt_fst X Y⟩ : (Sheet.Arr.On (X.fst Y) ((Sheet.HasPlus.plus X Y)) X)), plus,
      Link.arr_fst_of, tgt, tgt]; rotate_left; (expose_names; exact Eq.symm (s.src ((LiftData.dom_lift s.liftData X).mp h))); (expose_names; exact Eq.symm (s.src ((LiftData.dom_lift s.liftData Y).mp h_1))); (expose_names; exact (LiftData.dom_lift s.liftData X).mp h); (expose_names; exact (LiftData.dom_lift s.liftData Y).mp h_1); (expose_names; exact F.dom_plus ((LiftData.dom_lift s.liftData X).mp h) ((LiftData.dom_lift s.liftData Y).mp h_1)); (expose_names; exact (LiftData.dom_lift s.liftData X).mp h); try with_reducible rfl))
  snd X Y _ _ := by
    (focus (rewrite [s.replace_arr (by exact on_iff.mpr ⟨src_sndP X Y, tgt_snd X Y⟩ : (Sheet.Arr.On (X.snd Y) ((Sheet.HasPlus.plus X Y)) Y)), plus,
      Link.arr_snd_of, tgt, tgt]; rotate_left; (expose_names; exact Eq.symm (s.src ((LiftData.dom_lift s.liftData X).mp h))); (expose_names; exact Eq.symm (s.src ((LiftData.dom_lift s.liftData Y).mp h_1))); (expose_names; exact (LiftData.dom_lift s.liftData X).mp h); (expose_names; exact (LiftData.dom_lift s.liftData Y).mp h_1); (expose_names; exact F.dom_plus ((LiftData.dom_lift s.liftData X).mp h) ((LiftData.dom_lift s.liftData Y).mp h_1)); (expose_names; exact (LiftData.dom_lift s.liftData Y).mp h_1); try with_reducible rfl))

theorem strictSub [C.Reg] [D.Reg] [F.PP]
    (sub : ∀ X U, F.Dom X → F.Dom (X.sub U) → U ≤ X.full →
      s.l (X.sub U) = (s.l X).sub U) :
    s.replace.StrictSub where
  incl X U d _ _ := by
    (focus (rewrite [s.replace_arr (by exact on_iff.mpr ⟨src_incl X U, tgt_incl X U⟩ : (Sheet.Arr.On (X.incl U) (X.sub U) X)), sub,
      Link.arr_incl_of, tgt, s.replace_cut (show F.Dom X from d)]; rotate_left; (expose_names; exact h_1); exact Eq.symm (s.src ((LiftData.dom_lift s.liftData X).mp d)); (expose_names; exact (LiftData.dom_lift s.liftData (X.sub U)).mp h); exact (LiftData.dom_lift s.liftData X).mp d; (expose_names; exact (LiftData.dom_lift s.liftData (X.sub U)).mp h); (expose_names; exact h_1); (expose_names; exact (LiftData.dom_lift s.liftData (X.sub U)).mp h); exact (LiftData.dom_lift s.liftData X).mp d; try with_reducible rfl))

theorem strictQuot [C.Coker] [D.Coker] [F.PP]
    (quot : ∀ X U, F.Dom X → F.Dom (X.quot U) → U ≤ X.full →
      s.l (X.quot U) = (s.l X).quot U) :
    s.replace.StrictQuot where
  proj X U d _ _ := by
    (focus (rewrite [s.replace_arr (by exact on_iff.mpr ⟨src_proj X U, tgt_proj X U⟩ : (Sheet.Arr.On (X.proj U) X (X.quot U))), quot,
      Link.arr_proj_of, tgt, s.replace_cut (show F.Dom X from d)]; rotate_left; (expose_names; exact h_1); exact Eq.symm (s.src ((LiftData.dom_lift s.liftData X).mp d)); (expose_names; exact (LiftData.dom_lift s.liftData (X.quot U)).mp h); exact (LiftData.dom_lift s.liftData X).mp d; (expose_names; exact (LiftData.dom_lift s.liftData (X.quot U)).mp h); (expose_names; exact h_1); exact (LiftData.dom_lift s.liftData X).mp d; (expose_names; exact (LiftData.dom_lift s.liftData (X.quot U)).mp h); try with_reducible rfl))
variable [C.Tensor] [D.Tensor]

theorem strictMul [F.Sym] (one : s.l 1 = 1)
    (mul : ∀ X Y, F.Dom X → F.Dom Y → s.l (X * Y) = s.l X * s.l Y) :
    s.replace.StrictMul where
  unit_one := by rw [replace_unit, one, Link.cmp_self, Link.tgt_one, id_one]
  split_id _ _ _ _ := by
    (focus (rewrite [replace_split, mul, Link.cmp_self, Link.tgt_mul, tgt, tgt]; rotate_left; (expose_names; exact (LiftData.dom_lift s.liftData x).mp h); (expose_names; exact (LiftData.dom_lift s.liftData x_1).mp h_1); (expose_names; exact (LiftData.dom_lift s.liftData x).mp h); (expose_names; exact (LiftData.dom_lift s.liftData x_1).mp h_1); try with_reducible rfl))
variable [C.Tag] [D.Tag]

theorem strictTag (tag : ∀ X r, F.Dom X → s.l (X.tag r) = (s.l X).tag r) :
    s.replace.StrictTag where
  enter X r _ := by
    (focus (rewrite [s.replace_arr (by exact on_iff.mpr ⟨src_enter X r, tgt_enter X r⟩ : (Sheet.Arr.On (X.enter r) X (X.tag r))), tag, Link.arr_enter_of, tgt]; rotate_left; (expose_names; exact Eq.symm (s.src ((LiftData.dom_lift s.liftData X).mp h))); (expose_names; exact (LiftData.dom_lift s.liftData X).mp h); (expose_names; exact (LiftData.dom_lift s.liftData X).mp h); (expose_names; exact dom_tag F ((LiftData.dom_lift s.liftData X).mp h) r); try with_reducible rfl))
variable [C.Ab] [D.Ab] [F.PP] [F.Sym]

structure IsStrict : Prop where
  zero : s.l 0 = 0
  one : s.l 1 = 1
  plus : ∀ X Y, F.Dom X → F.Dom Y → s.l ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (s.l X) (s.l Y))
  mul : ∀ X Y, F.Dom X → F.Dom Y → s.l (X * Y) = s.l X * s.l Y
  tag : ∀ X r, F.Dom X → s.l (X.tag r) = (s.l X).tag r
  sub : ∀ X U, F.Dom X → F.Dom (X.sub U) → U ≤ X.full → s.l (X.sub U) = (s.l X).sub U
  quot : ∀ X U, F.Dom X → F.Dom (X.quot U) → U ≤ X.full → s.l (X.quot U) = (s.l X).quot U

theorem strict (h : s.IsStrict) : s.replace.Strict where
  toStrictAdd := s.strictAdd h.zero h.plus
  toStrictMul := s.strictMul h.one h.mul
  toStrictTag := s.strictTag h.tag
  toStrictSub := s.strictSub h.sub
  toStrictQuot := s.strictQuot h.quot
end Section
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Maps.LinkComp.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E}
namespace Link
variable {l l' : F.Link} {m m' : G.Link} {n n' : (G.comp F).Link}
variable {X : C.Ob} {U : C.Cut} {f : C.Arr}

def comp (m : G.Link) (l : F.Link) : (G.comp F).Link :=
  (G.comp F).linkOf l.src m.tgt ((Sheet.Arr.comp m.iso (G.arr l.iso)))

theorem dom_ob_iff (G : D.Map E) (l : F.Link) :
    G.Dom (F.ob l.src) ↔ G.Dom l.tgt := by
  rw [← src_iso, ← tgt_iso, G.dom_iso_iff l.isIso]

theorem comp_dom_iff (G : D.Map E) (l : F.Link) :
    (G.comp F).Dom l.src ↔ G.Dom l.tgt := by
  rw [Map.comp_dom, dom_ob_iff, and_iff_right l.dom]

theorem dom_comp (h : l.tgt = m.src) : (G.comp F).Dom l.src := by
  rw [comp_dom_iff]
  exact Eq.mpr (congrArg (fun x => G.1 x) h) m.dom
section
variable (h : l.tgt = m.src)
include h

private theorem comp_aux :
    (m.comp l).src = l.src ∧ (m.comp l).tgt = m.tgt ∧
    (m.comp l).iso = (Sheet.Arr.comp m.iso (G.arr l.iso)) := by
  have := dom_comp h
  (focus (rewrite [comp, linkOf_eq]; rotate_left; exact (comp_dom G F l.src).mpr ⟨((comp_dom G F l.src).mp this).left, ((comp_dom G F l.src).mp this).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp m.iso (G.arr l.iso)) (Eq.trans (G.src_arr l.iso) (congrArg (fun x => G.5 x) (src_iso l)))) (Eq.symm (comp_ob G F l.src)), Eq.trans (tgt_comp m.iso (G.arr l.iso)) (tgt_iso m)⟩; exact Iso.comp m.isIso (Map.iso_arr G l.isIso (Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp this).right)) (Eq.trans (Eq.trans (G.tgt_arr l.iso) (congrArg (fun x => G.5 x) (Eq.trans (tgt_iso l) h))) (Eq.symm (src_iso m))); try with_reducible rfl))
  exact ⟨rfl, rfl, rfl⟩

theorem src_comp : (m.comp l).src = l.src := (comp_aux h).1

theorem tgt_comp : (m.comp l).tgt = m.tgt := (comp_aux h).2.1

theorem iso_comp : (m.comp l).iso = (Sheet.Arr.comp m.iso (G.arr l.iso)) := (comp_aux h).2.2

theorem comp_arr (h' : l'.tgt = m'.src) (t : (Sheet.Arr.On f l.src l'.src)) :
    (m.comp l).arr (m'.comp l') f = m.arr m' (l.arr l' f) := by
  have := dom_comp h
  have := dom_comp h'
  apply arr_eq _ _ (by exact Eq.trans (on_iff.mp t).left (Eq.symm (src_comp h))) (by exact Eq.trans (src_arr m m' (arr l l' f)) (Eq.symm (tgt_comp h)))
  (focus (rewrite [iso_comp, ← comp_assoc, arr_iso, comp_assoc, ← G.arr_comp, arr_iso,
    G.arr_comp, iso_comp, Map.comp_arr, comp_assoc]; rotate_left; exact h'; exact Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp t).right)) (Eq.symm (src_iso l')); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp t).left))) ((comp_dom G F l.src).mp this_1).right); exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp t).right))) ((comp_dom G F l'.src).mp this).right; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_iso l') h')) m'.dom; exact (on_iff.mp t).left; exact Eq.trans (Eq.trans (tgt_iso l) h) (Eq.symm (Eq.trans (src_arr l l' f) h)); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp this_1).right); exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_iso l) h)) m.dom; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_arr l l' f) h')) m'.dom; exact Eq.trans (src_arr l l' f) h; exact h; try with_reducible rfl))

theorem comp_cut [F.PP] [G.PP] (U : C.Cut) :
    (m.comp l).cut U = m.cut (l.cut U) := by
  have := dom_comp h
  (focus (rewrite [cut_eq m, Link.cut, iso_comp, map_comp, src_comp, Map.comp_cut,
    ← G.cut_map]; rotate_left; exact Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp this).right; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_iso l) h)) m.dom; exact Eq.mpr (congrArg (fun x => F.cut (U ⊓ l.src.full) ≤ x.full) (src_iso l)) (Map.cut_le_full F ((comp_dom G F l.src).mp this).left inf_le_right); exact h; exact h; exact le_trans (cut_le_full l U) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) h) (le_refl m.src.full)); try with_reducible rfl))
  rfl

theorem comp_cmp (h' : l'.tgt = m'.src) (s : l.src = l'.src) :
    (m.comp l).cmp (m'.comp l') = m.arr m' (l.cmp l') := by
  (focus (rewrite [← arr_id_cmp _ _ (src_comp h).symm, comp_arr, arr_id_cmp]; rotate_left; exact Eq.refl l.src; exact h; exact h'; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id l.src) s) (Eq.symm s), Eq.trans (tgt_id l.src) s⟩; try with_reducible rfl))
end

theorem comp_zero : (0 : G.Link).comp (0 : F.Link) = 0 :=
  eq_zero (by exact Eq.trans (src_comp (Eq.refl (Link.tgt 0))) (src_zero F)) (by exact Eq.trans (tgt_comp (Eq.refl (Link.tgt 0))) (tgt_zero G))

theorem comp_plus (h : l.tgt = m.src) (h' : l'.tgt = m'.src) :
    ((Sheet.HasPlus.plus m m')).comp ((Sheet.HasPlus.plus l l')) = (Sheet.HasPlus.plus (m.comp l) (m'.comp l')) := by
  apply eq_plus (by exact Eq.trans (Eq.trans (src_comp (Eq.trans (Eq.trans (tgt_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.tgt) h) (congrArg (fun x => HasPlus.plus m.src x) h'))) (Eq.symm (src_plusP m m')))) (src_plusP l l')) (Eq.symm (Eq.trans (congrArg (fun x => HasPlus.plus x (comp m' l').src) (src_comp h)) (congrArg (fun x => HasPlus.plus l.src x) (src_comp h')))))
  · (focus (rewrite [comp_arr, arr_fst_of, arr_fst_of, tgt_comp, tgt_comp]; rotate_left; exact h'; exact h; exact h; exact h'; exact src_comp h; exact src_comp h'; exact Eq.trans (Eq.trans (tgt_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.tgt) h) (congrArg (fun x => HasPlus.plus m.src x) h'))) (Eq.symm (src_plusP m m')); exact h; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_fstP (comp m l).src (comp m' l').src) (Eq.trans (congrArg (fun x => HasPlus.plus x (comp m' l').src) (src_comp h)) (congrArg (fun x => HasPlus.plus l.src x) (src_comp h')))) (Eq.symm (src_plusP l l')), Eq.trans (tgt_fst (comp m l).src (comp m' l').src) (src_comp h)⟩; try with_reducible rfl))
  · (focus (rewrite [comp_arr, arr_snd_of, arr_snd_of, tgt_comp, tgt_comp]; rotate_left; exact h'; exact h; exact h; exact h'; exact src_comp h; exact src_comp h'; exact Eq.trans (Eq.trans (tgt_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.tgt) h) (congrArg (fun x => HasPlus.plus m.src x) h'))) (Eq.symm (src_plusP m m')); exact h'; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_sndP (comp m l).src (comp m' l').src) (Eq.trans (congrArg (fun x => HasPlus.plus x (comp m' l').src) (src_comp h)) (congrArg (fun x => HasPlus.plus l.src x) (src_comp h')))) (Eq.symm (src_plusP l l')), Eq.trans (tgt_snd (comp m l).src (comp m' l').src) (src_comp h')⟩; try with_reducible rfl))
section
variable [F.PP] [G.PP]

theorem mid_sub [C.Reg] [D.Reg] [E.Reg] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.sub U)) :
    (l.sub U).tgt = (m.sub (l.cut U)).src := by
  have : G.Dom (m.src.sub (l.cut U)) := by
    (focus (rewrite [← h, ← l.tgt_sub, ← comp_dom_iff, src_sub]; rotate_left; exact ((comp_dom G F (l.src.sub U)).mp d).left; exact ((comp_dom G F (l.src.sub U)).mp d).left; try with_reducible rfl))
    exact d
  exact Eq.trans (Eq.trans (tgt_sub l ((comp_dom G F (l.src.sub U)).mp d).left) (congrArg (fun x => x.sub (l.cut U)) h)) (Eq.symm (src_sub m this))

theorem comp_sub [C.Reg] [D.Reg] [E.Reg] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.sub U)) :
    (m.comp l).sub U = (m.sub (l.cut U)).comp (l.sub U) := by
  have e : G.Dom (m.src.sub (l.cut U)) := by
    (focus (rewrite [← h, ← l.tgt_sub, ← comp_dom_iff, src_sub]; rotate_left; exact ((comp_dom G F (l.src.sub U)).mp d).left; exact ((comp_dom G F (l.src.sub U)).mp d).left; try with_reducible rfl))
    exact d
  have k := mid_sub h d
  symm
  apply eq_sub (by exact Eq.trans (Eq.trans (src_comp (Eq.trans (Eq.trans (tgt_sub l ((comp_dom G F (l.src.sub U)).mp d).left) (congrArg (fun x => x.sub (l.cut U)) h)) (Eq.symm (src_sub m e)))) (src_sub l ((comp_dom G F (l.src.sub U)).mp d).left)) (Eq.symm (congrArg (fun x => x.sub U) (src_comp h))))
  (focus (rewrite [comp_arr, arr_incl_of, arr_incl_of, tgt_comp, comp_cut]; rotate_left; exact h; exact h; exact h; exact Eq.mpr (congrArg (fun x => G.1 (x.sub (l.cut U))) h) e; exact src_comp h; exact Eq.mpr (congrArg (fun x => F.1 (x.sub U)) (src_comp h)) ((comp_dom G F (l.src.sub U)).mp d).left; exact Eq.trans (Eq.trans (tgt_sub l ((comp_dom G F (l.src.sub U)).mp d).left) (congrArg (fun x => x.sub (l.cut U)) h)) (Eq.symm (src_sub m e)); exact h; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_incl (comp m l).src U) (congrArg (fun x => x.sub U) (src_comp h))) (Eq.symm (src_sub l ((comp_dom G F (l.src.sub U)).mp d).left)), Eq.trans (tgt_incl (comp m l).src U) (src_comp h)⟩; try with_reducible rfl))

theorem mid_quot [C.Coker] [D.Coker] [E.Coker] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.quot U)) :
    (l.quot U).tgt = (m.quot (l.cut U)).src := by
  have : G.Dom (m.src.quot (l.cut U)) := by
    (focus (rewrite [← h, ← l.tgt_quot, ← comp_dom_iff, src_quot]; rotate_left; exact ((comp_dom G F (l.src.quot U)).mp d).left; exact ((comp_dom G F (l.src.quot U)).mp d).left; try with_reducible rfl))
    exact d
  exact Eq.trans (Eq.trans (tgt_quot l ((comp_dom G F (l.src.quot U)).mp d).left) (congrArg (fun x => x.quot (l.cut U)) h)) (Eq.symm (src_quot m this))

theorem comp_quot [C.Coker] [D.Coker] [E.Coker] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.quot U)) :
    (m.comp l).quot U = (m.quot (l.cut U)).comp (l.quot U) := by
  have e : G.Dom (m.src.quot (l.cut U)) := by
    (focus (rewrite [← h, ← l.tgt_quot, ← comp_dom_iff, src_quot]; rotate_left; exact ((comp_dom G F (l.src.quot U)).mp d).left; exact ((comp_dom G F (l.src.quot U)).mp d).left; try with_reducible rfl))
    exact d
  have k := mid_quot h d
  symm
  apply eq_quot (by exact Eq.trans (Eq.trans (src_comp (Eq.trans (Eq.trans (tgt_quot l ((comp_dom G F (l.src.quot U)).mp d).left) (congrArg (fun x => x.quot (l.cut U)) h)) (Eq.symm (src_quot m e)))) (src_quot l ((comp_dom G F (l.src.quot U)).mp d).left)) (Eq.symm (congrArg (fun x => x.quot U) (src_comp h))))
  (focus (rewrite [comp_arr, arr_proj_of, arr_proj_of, tgt_comp, comp_cut]; rotate_left; exact h; exact h; exact h; exact Eq.mpr (congrArg (fun x => G.1 (x.quot (l.cut U))) h) e; exact src_comp h; exact Eq.mpr (congrArg (fun x => F.1 (x.quot U)) (src_comp h)) ((comp_dom G F (l.src.quot U)).mp d).left; exact h; exact Eq.trans (Eq.trans (tgt_quot l ((comp_dom G F (l.src.quot U)).mp d).left) (congrArg (fun x => x.quot (l.cut U)) h)) (Eq.symm (src_quot m e)); exact on_iff.mpr ⟨Eq.trans (src_proj (comp m l).src U) (src_comp h), Eq.trans (Eq.trans (tgt_proj (comp m l).src U) (congrArg (fun x => x.quot U) (src_comp h))) (Eq.symm (src_quot l ((comp_dom G F (l.src.quot U)).mp d).left))⟩; try with_reducible rfl))
end
section
variable [C.Tensor] [D.Tensor] [E.Tensor]

theorem comp_tag [C.Tag] [D.Tag] [E.Tag] (h : l.tgt = m.src) (r : ℝ) :
    (m.tag r).comp (l.tag r) = (m.comp l).tag r := by
  apply eq_tag (by exact Eq.trans (Eq.trans (src_comp (Eq.trans (Eq.trans (tgt_tag l r) (congrArg (fun x => x.tag r) h)) (Eq.symm (src_tag m r)))) (src_tag l r)) (Eq.symm (congrArg (fun x => x.tag r) (src_comp h))))
  (focus (rewrite [comp_arr, arr_enter_of, arr_enter_of, tgt_comp]; rotate_left; exact h; exact h; exact src_comp h; exact h; exact Eq.trans (Eq.trans (tgt_tag l r) (congrArg (fun x => x.tag r) h)) (Eq.symm (src_tag m r)); exact on_iff.mpr ⟨Eq.trans (src_enter (comp m l).src r) (src_comp h), Eq.trans (Eq.trans (tgt_enter (comp m l).src r) (congrArg (fun x => x.tag r) (src_comp h))) (Eq.symm (src_tag l r))⟩; try with_reducible rfl))
variable [F.Sym] [G.Sym]

theorem comp_one : (1 : G.Link).comp (1 : F.Link) = 1 := by
  apply ext (by exact Eq.trans (Eq.trans (src_comp (Eq.trans (tgt_one F) (Eq.symm (src_one G)))) (src_one F)) (Eq.symm (src_one (Map.comp G F))))
  (focus (rewrite [iso_comp, iso_one, iso_one, iso_one, comp_unit]; rotate_left; exact Eq.trans (tgt_one F) (Eq.symm (src_one G)); try with_reducible rfl))

theorem comp_mul (h : l.tgt = m.src) (h' : l'.tgt = m'.src) :
    (m * m').comp (l * l') = m.comp l * m'.comp l' := by
  have := dom_comp h
  have := dom_comp h'
  have := (G.comp F).dom_mul (dom_comp h) (dom_comp h')
  apply ext (by exact Eq.trans (Eq.trans (src_comp (Eq.trans (Eq.trans (tgt_mul l l') (Eq.trans (congrArg (fun x => x * l'.tgt) h) (congrArg (fun x => m.src * x) h'))) (Eq.symm (src_mul m m')))) (src_mul l l')) (Eq.symm (Eq.trans (src_mul (comp m l) (comp m' l')) (Eq.trans (congrArg (fun x => x * (comp m' l').src) (src_comp h)) (congrArg (fun x => l.src * x) (src_comp h'))))))
  (focus (rewrite [iso_comp, iso_mul, iso_mul, iso_mul, iso_comp, iso_comp, G.arr_comp,
    comp_mul_comp, src_comp, src_comp, comp_split, comp_assoc, comp_assoc,
    ← comp_assoc (G.arr l.iso * G.arr l'.iso), G.split_nat_src,
    tgt_iso, tgt_iso, h, h', comp_assoc]; rotate_left; exact src_iso l; exact src_iso l'; (expose_names; exact ((comp_dom G F l.src).mp this_1).right); exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_iso l) h)) m.dom; (expose_names; exact ((comp_dom G F l'.src).mp this_2).right); exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_iso l') h')) m'.dom; exact h'; exact h; exact Eq.trans (Eq.trans (G.tgt_arr l.iso) (congrArg (fun x => G.5 x) (Eq.trans (tgt_iso l) h))) (Eq.symm (src_iso m)); exact Eq.trans (Eq.trans (G.tgt_arr l'.iso) (congrArg (fun x => G.5 x) (Eq.trans (tgt_iso l') h'))) (Eq.symm (src_iso m')); exact Eq.trans (tgt_split F l.src l'.src) (Eq.symm (Eq.trans (Arr.src_mul l.iso l'.iso) (Eq.trans (congrArg (fun x => x * l'.iso.src) (src_iso l)) (congrArg (fun x => F.ob l.src * x) (src_iso l'))))); exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F l.src l'.src)) ((comp_dom G F (l.src * l'.src)).mp this).right; (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F l.src l'.src)) (dom_mul G ((comp_dom G F l.src).mp this_1).right ((comp_dom G F l'.src).mp this_2).right)); exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (Arr.tgt_mul l.iso l'.iso) (Eq.trans (congrArg (fun x => x * l'.iso.tgt) (Eq.trans (tgt_iso l) h)) (congrArg (fun x => m.src * x) (Eq.trans (tgt_iso l') h'))))) (dom_mul G m.dom m'.dom); exact h'; exact h; exact Eq.trans (Eq.trans (tgt_mul l l') (Eq.trans (congrArg (fun x => x * l'.tgt) h) (congrArg (fun x => m.src * x) h'))) (Eq.symm (src_mul m m')); try with_reducible rfl))
end

def Seq (l : F.Link) (m : G.Link) (n : (G.comp F).Link) : Prop :=
  l.tgt = m.src ∧ m.comp l = n

theorem seq (h : l.tgt = m.src) : l.Seq m (m.comp l) := ⟨h, rfl⟩
namespace Seq
section
variable (p : l.Seq m n)
include p

theorem mid : l.tgt = m.src := p.1

theorem comp : m.comp l = n := p.2

theorem src : n.src = l.src := p.comp ▸ src_comp p.mid

theorem tgt : n.tgt = m.tgt := p.comp ▸ tgt_comp p.mid

theorem iso : n.iso = (Sheet.Arr.comp m.iso (G.arr l.iso)) := p.comp ▸ iso_comp p.mid

theorem arr (p' : l'.Seq m' n') (t : (Sheet.Arr.On f l.src l'.src)) :
    n.arr n' f = m.arr m' (l.arr l' f) := by
  rw [← p.comp, ← p'.comp, comp_arr p.mid p'.mid t]

theorem cmp (p' : l'.Seq m' n') (s : l.src = l'.src) :
    n.cmp n' = m.arr m' (l.cmp l') := by
  rw [← p.comp, ← p'.comp, comp_cmp p.mid p'.mid s]

theorem cut [F.PP] [G.PP] (U : C.Cut) :
    n.cut U = m.cut (l.cut U) := by rw [← p.comp, comp_cut p.mid]

theorem uniq (p' : l.Seq m n') : n = n' := p.comp.symm.trans p'.comp

theorem uniq_right (p' : l.Seq m' n) : m = m' := by
  apply ext (p.mid.symm.trans p'.mid)
  have := dom_comp p.mid
  have i := G.iso_arr l.isIso (by exact Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp this).right)
  exact i.epi.cancel (by rw [Map.tgt_arr, tgt_iso, p.mid, src_iso])
    (by rw [Map.tgt_arr, tgt_iso, p'.mid, src_iso]) (p.iso.symm.trans p'.iso)

theorem uniq_left [G.Faithful] (p' : l'.Seq m n) : l = l' := by
  have h := p.src.symm.trans p'.src
  apply ext h
  have d := dom_comp p.mid
  have d' := dom_comp p'.mid
  have k := p.mid
  have k' := p'.mid
  apply Faithful.inj (F := G) (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h)) (Eq.symm (src_iso l')), Eq.trans (Eq.trans (tgt_iso l) k) (Eq.symm (Eq.trans (tgt_iso l') k'))⟩) (by exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) ((comp_dom G F l'.src).mp d').right) (by exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_iso l) k)) m.dom)
  exact m.isIso.mono.cancel (by exact Eq.trans (Eq.trans (G.tgt_arr l.iso) (congrArg (fun x => G.5 x) (Eq.trans (tgt_iso l) k))) (Eq.symm (src_iso m))) (by exact Eq.trans (Eq.trans (G.tgt_arr l'.iso) (congrArg (fun x => G.5 x) (Eq.trans (tgt_iso l') k'))) (Eq.symm (src_iso m))) (p.iso.symm.trans p'.iso)

theorem plus (p' : l'.Seq m' n') : ((Sheet.HasPlus.plus l l')).Seq ((Sheet.HasPlus.plus m m')) ((Sheet.HasPlus.plus n n')) := by
  refine ⟨by rw [tgt_plusP, src_plusP, p.mid, p'.mid], ?_⟩
  rw [comp_plus p.mid p'.mid, p.comp, p'.comp]

theorem sub [F.PP] [G.PP] [C.Reg] [D.Reg] [E.Reg]
    (d : (G.comp F).Dom (l.src.sub U)) :
    (l.sub U).Seq (m.sub (l.cut U)) (n.sub U) :=
  ⟨mid_sub p.mid d, by rw [← comp_sub p.mid d, p.comp]⟩

theorem quot [F.PP] [G.PP] [C.Coker] [D.Coker] [E.Coker]
    (d : (G.comp F).Dom (l.src.quot U)) :
    (l.quot U).Seq (m.quot (l.cut U)) (n.quot U) :=
  ⟨mid_quot p.mid d, by rw [← comp_quot p.mid d, p.comp]⟩
variable [C.Tensor] [D.Tensor] [E.Tensor]

theorem tag [C.Tag] [D.Tag] [E.Tag] (r : ℝ) :
    (l.tag r).Seq (m.tag r) (n.tag r) :=
  ⟨by rw [tgt_tag, src_tag, p.mid], by rw [comp_tag p.mid, p.comp]⟩

theorem mul [F.Sym] [G.Sym] (p' : l'.Seq m' n') :
    (l * l').Seq (m * m') (n * n') :=
  ⟨by rw [tgt_mul, src_mul, p.mid, p'.mid],
   by rw [comp_mul p.mid p'.mid, p.comp, p'.comp]⟩
end

theorem zero : (0 : F.Link).Seq (0 : G.Link) 0 := ⟨by exact Eq.refl (Link.tgt 0), comp_zero⟩

theorem one [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] :
    (1 : F.Link).Seq (1 : G.Link) 1 := ⟨by exact Eq.trans (tgt_one F) (Eq.symm (src_one G)), comp_one⟩
end Seq

theorem seq_of (h : l.tgt = m.src) (s : n.src = l.src)
    (e : n.iso = (Sheet.Arr.comp m.iso (G.arr l.iso))) : l.Seq m n := by
  refine ⟨h, ext (by exact Eq.trans (src_comp h) (Eq.symm s)) ?_⟩
  (focus (rewrite [iso_comp, e]; rotate_left; exact h; try with_reducible rfl))

def factor (n : (G.comp F).Link) (l : F.Link) : G.Link :=
  G.linkOf l.tgt n.tgt ((Sheet.Arr.comp n.iso ((G.arr l.iso).inv)))

theorem seq_factor (h : n.src = l.src) : l.Seq (n.factor l) n := by
  have d : (G.comp F).Dom l.src := h ▸ n.dom
  have := (comp_dom_iff G l).mp d
  apply seq_of _ h
  · (focus (rewrite [factor, iso_linkOf, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Eq.trans (src_iso n) (Eq.trans (comp_ob G F n.src) (congrArg (fun x => G.5 (F.5 x)) h))) (Eq.symm (Eq.trans (G.src_arr l.iso) (congrArg (fun x => G.5 x) (src_iso l)))); exact Map.iso_arr G l.isIso (Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp d).right); exact this; exact on_iff.mpr ⟨Eq.trans (Arr.src_comp n.iso (G.arr l.iso).inv) (Eq.trans (src_inv (G.arr l.iso)) (Eq.trans (G.tgt_arr l.iso) (congrArg (fun x => G.5 x) (tgt_iso l)))), Eq.trans (Arr.tgt_comp n.iso (G.arr l.iso).inv) (tgt_iso n)⟩; exact Iso.comp n.isIso (Iso.inv (Map.iso_arr G l.isIso (Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp d).right))) (Eq.trans (Eq.trans (tgt_inv (G.arr l.iso)) (Eq.trans (G.src_arr l.iso) (congrArg (fun x => G.5 x) (src_iso l)))) (Eq.symm (Eq.trans (src_iso n) (Eq.trans (comp_ob G F n.src) (congrArg (fun x => G.5 (F.5 x)) h))))); try with_reducible rfl))
  · (focus (rewrite [factor, src_linkOf]; rotate_left; exact this; exact on_iff.mpr ⟨Eq.trans (Arr.src_comp n.iso (G.arr l.iso).inv) (Eq.trans (src_inv (G.arr l.iso)) (Eq.trans (G.tgt_arr l.iso) (congrArg (fun x => G.5 x) (tgt_iso l)))), Eq.trans (Arr.tgt_comp n.iso (G.arr l.iso).inv) (tgt_iso n)⟩; exact Iso.comp n.isIso (Iso.inv (Map.iso_arr G l.isIso (Eq.mpr (congrArg (fun x => G.1 x) (src_iso l)) ((comp_dom G F l.src).mp d).right))) (Eq.trans (Eq.trans (tgt_inv (G.arr l.iso)) (Eq.trans (G.src_arr l.iso) (congrArg (fun x => G.5 x) (src_iso l)))) (Eq.symm (Eq.trans (src_iso n) (Eq.trans (comp_ob G F n.src) (congrArg (fun x => G.5 (F.5 x)) h))))); try with_reducible rfl))

theorem src_factor (h : n.src = l.src) : (n.factor l).src = l.tgt :=
  (seq_factor h).mid.symm

theorem tgt_factor (h : n.src = l.src) : (n.factor l).tgt = n.tgt :=
  (seq_factor h).tgt.symm

theorem Seq.factor (p : l.Seq m n) : n.factor l = m :=
  (seq_factor p.src).uniq_right p
end Link

theorem comp_link {X : C.Ob} (d : (G.comp F).Dom X) :
    (G.comp F).link X = (G.link (F.ob X)).comp (F.link X) := by
  apply Link.ext (by exact Eq.trans (src_link (comp G F) ((comp_dom G F X).mpr ⟨((comp_dom G F X).mp d).left, ((comp_dom G F X).mp d).right⟩)) (Eq.symm (Eq.trans (Link.src_comp (Eq.trans (tgt_link F ((comp_dom G F X).mp d).left) (Eq.symm (src_link G ((comp_dom G F X).mp d).right)))) (src_link F ((comp_dom G F X).mp d).left))))
  (focus (rewrite [iso_link, Link.iso_comp, iso_link, iso_link, arr_id, comp_ob, id_comp]; rotate_left; exact tgt_id (G.ob (F.ob X)); exact ((comp_dom G F X).mp d).right; exact ((comp_dom G F X).mp d).left; exact ((comp_dom G F X).mp d).right; exact Eq.trans (tgt_link F ((comp_dom G F X).mp d).left) (Eq.symm (src_link G ((comp_dom G F X).mp d).right)); exact (comp_dom G F X).mpr ⟨((comp_dom G F X).mp d).left, ((comp_dom G F X).mp d).right⟩; try with_reducible rfl))

theorem seq_link {X : C.Ob} (d : (G.comp F).Dom X) :
    (F.link X).Seq (G.link (F.ob X)) ((G.comp F).link X) :=
  ⟨by exact Eq.trans (tgt_link F ((comp_dom G F X).mp d).left) (Eq.symm (src_link G ((comp_dom G F X).mp d).right)), (comp_link d).symm⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Tensor.ShapeClosed.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Shape
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Shape
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]
section
variable (S : C.Shape)

structure Closed (P : S.Lab → Prop) : Prop where
  zero : P S.zero
  one : P 1
  plus {a b} : P a → P b → P (S.plus a b)
  mul {a b} : P a → P b → P (a*b)
  tag {a} : P a → ∀ r, P (S.tag a r)
  sub {a} : P a → ∀ u, P (S.sub a u)
  quot {a} : P a → ∀ u, P (S.quot a u)
namespace Closed
variable {S}

theorem all {ι : Sort*} {P : ι → S.Lab → Prop} (h : ∀ i, S.Closed (P i)) :
    S.Closed (fun a => ∀ i, P i a) where
  zero i := (h i).zero
  one i := (h i).one
  plus a b i := (h i).plus (a i) (b i)
  mul a b i := (h i).mul (a i) (b i)
  tag a r i := (h i).tag (a i) r
  sub a u i := (h i).sub (a i) u
  quot a u i := (h i).quot (a i) u

theorem and {P Q : S.Lab → Prop} (p : S.Closed P) (q : S.Closed Q) :
    S.Closed (fun a => P a ∧ Q a) where
  zero := ⟨p.zero, q.zero⟩
  one := ⟨p.one, q.one⟩
  plus a b := ⟨p.plus a.1 b.1, q.plus a.2 b.2⟩
  mul a b := ⟨p.mul a.1 b.1, q.mul a.2 b.2⟩
  tag a r := ⟨p.tag a.1 r, q.tag a.2 r⟩
  sub a u := ⟨p.sub a.1 u, q.sub a.2 u⟩
  quot a u := ⟨p.quot a.1 u, q.quot a.2 u⟩

theorem top (S : C.Shape) : S.Closed (fun _ => True) := by
  constructor <;> intros <;> trivial
end Closed
end
section
variable {I : Type 1} (S : I → C.Shape)

structure FamilyClosed (P : C.Ob → (∀ i, (S i).Lab) → Prop) : Prop where
  obj {X a} : P X a → ∀ i, (S i).obj (a i) = X
  zero : P 0 (fun i => (S i).zero)
  one : P 1 (fun _ => 1)
  plus {X Y a b} : P X a → P Y b → P ((Sheet.HasPlus.plus X Y)) (fun i => (S i).plus (a i) (b i))
  mul {X Y a b} : P X a → P Y b → P (X*Y) (fun i => a i * b i)
  tag {X a} : P X a → ∀ r, P (X.tag r) (fun i => (S i).tag (a i) r)
  sub {X a} : P X a → ∀ u, P (X.sub u) (fun i => (S i).sub (a i) u)
  quot {X a} : P X a → ∀ u, P (X.quot u) (fun i => (S i).quot (a i) u)
namespace FamilyClosed
variable {S} {P : C.Ob → (∀ i, (S i).Lab) → Prop} (h : FamilyClosed S P)

private structure Fam (h : FamilyClosed S P) where
  obj : C.Ob
  lab : ∀ i, (S i).Lab
  sat : P obj lab
section
variable [Nonempty I]

private theorem fam_ext {a b : Fam h} (e : ∀ i, a.lab i = b.lab i) : a = b := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have : a.obj = b.obj := by rw [← h.obj a.sat i, ← h.obj b.sat i, e]
  cases a; cases b
  exact Fam.mk.injEq .. |>.mpr ⟨this, funext e⟩

private instance : Monoid (Fam h) where
  one := ⟨1, fun _ => 1, h.one⟩
  mul a b := ⟨_, _, h.mul a.sat b.sat⟩
  one_mul a := fam_ext h fun i => one_mul (a.lab i)
  mul_one a := fam_ext h fun i => mul_one (a.lab i)
  mul_assoc a b c := fam_ext h fun i => mul_assoc (a.lab i) (b.lab i) (c.lab i)

private def shape : C.Shape where
  Lab := Fam h
  obj := Fam.obj
  zero := ⟨_, _, h.zero⟩
  plus a b := ⟨_, _, h.plus a.sat b.sat⟩
  tag a r := ⟨_, _, h.tag a.sat r⟩
  sub a u := ⟨_, _, h.sub a.sat u⟩
  quot a u := ⟨_, _, h.quot a.sat u⟩
  obj_one := rfl
  obj_mul _ _ := rfl
  obj_zero := rfl
  obj_plus _ _ := rfl
  obj_tag _ _ := rfl
  obj_sub _ _ := rfl
  obj_quot _ _ := rfl
  eq_zero a e := fam_ext h fun i => (S i).eq_zero _ ((h.obj a.sat i).trans e)
  commute_tag a b _ _ e := fam_ext h fun i => (S i).commute_tag (a.lab i) (b.lab i) e
  sub_inf a u := fam_ext h fun i => by
    have t := (S i).sub_inf (a.lab i) u
    rw [h.obj a.sat i] at t
    exact t
  quot_inf a u := fam_ext h fun i => by
    have t := (S i).quot_inf (a.lab i) u
    rw [h.obj a.sat i] at t
    exact t
  sub_full a := fam_ext h fun i => by
    have t := (S i).sub_full (a.lab i)
    rw [h.obj a.sat i] at t
    exact t
  quot_bot a := fam_ext h fun i => (S i).quot_bot (a.lab i)
end

include h in
theorem exists_sections [C.FreeShape] (surj : ∀ X, ∃ a, P X a) :
    ∃ l : ∀ i, C.Ob → (S i).Lab, (∀ i, (S i).IsSection (l i)) ∧
      ∀ X, P X (fun i => l i X) := by
  cases isEmpty_or_nonempty I
  · choose a ha using surj
    exact ⟨fun i X => a X i, fun i => isEmptyElim i, ha⟩
  have e : Function.Surjective h.shape.obj := by
    intro X
    obtain ⟨a, s⟩ := surj X
    exact ⟨⟨_, _, s⟩, rfl⟩
  obtain ⟨l, k⟩ := FreeShape.split h.shape e
  let proj (i : I) (a : Fam h) := a.lab i
  refine ⟨fun i X => proj i (l X), fun i => {
    obj := fun X => (h.obj (Fam.sat (l X)) i).trans (k.obj X)
    one := congrArg (proj i) k.one
    zero := congrArg (proj i) k.zero
    plus := fun X Y => congrArg (proj i) (k.plus X Y)
    mul := fun X Y => congrArg (proj i) (k.mul X Y)
    tag := fun X r => congrArg (proj i) (k.tag X r)
    sub := fun X u => congrArg (proj i) (k.sub X u)
    quot := fun X u => congrArg (proj i) (k.quot X u)
  }, ?_⟩
  intro X
  exact (congrArg (fun Y => P Y (Fam.lab (l X))) (k.obj X)).mp (Fam.sat (l X))
end FamilyClosed
end

theorem Closed.familyClosed {I : Type 1} {S : I → C.Shape}
    {P : ∀ i, (S i).Lab → Prop} (h : ∀ i, (S i).Closed (P i)) :
    FamilyClosed S (fun X a => ∀ i, (S i).obj (a i) = X ∧ P i (a i)) where
  obj a i := (a i).1
  zero i := ⟨(S i).obj_zero, (h i).zero⟩
  one i := ⟨(S i).obj_one, (h i).one⟩
  plus a b i :=
    ⟨by rw [obj_plus, (a i).1, (b i).1], (h i).plus (a i).2 (b i).2⟩
  mul a b i :=
    ⟨by rw [obj_mul, (a i).1, (b i).1], (h i).mul (a i).2 (b i).2⟩
  tag a r i := ⟨by rw [obj_tag, (a i).1], (h i).tag (a i).2 r⟩
  sub a u i := ⟨by rw [obj_sub, (a i).1], (h i).sub (a i).2 u⟩
  quot a u i := ⟨by rw [obj_quot, (a i).1], (h i).quot (a i).2 u⟩

theorem Closed.exists_section [C.FreeShape] {S : C.Shape} {P : S.Lab → Prop}
    (h : S.Closed P) (surj : ∀ X, ∃ a, S.obj a = X ∧ P a) :
    ∃ l, S.IsSection l ∧ ∀ X, P (l X) := by
  have k := Closed.familyClosed (I := PUnit) (S := fun _ => S)
    (P := fun _ => P) (fun _ => h)
  obtain ⟨l, s, p⟩ := k.exists_sections (fun X => by
    obtain ⟨a, e⟩ := surj X
    exact ⟨fun _ => a, fun _ => e⟩)
  exact ⟨_, s ⟨⟩, fun X => (p X ⟨⟩).2⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Shape
end
end
end

-- Cat.Maps.Square.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet}
section
variable [C.Ab] [D.Ab]
namespace Link
section
variable {G : C.Map D} [G.PP]

omit [C.Ab] in
theorem eq_zero_of_src [D.StrictZero] {l : G.Link} (h : l.src = 0) : l = 0 := by
  apply eq_zero h
  rw [← full_eq_bot, ← l.cut_full, h, full_zero, l.cut_bot]
variable [C.StrictZero] [D.StrictZero]

theorem sub_full (l : G.Link) : l.sub l.src.full = l := by
  symm
  apply eq_sub
  · rw [Ob.sub_full]
  · rw [incl_full, arr_id, cut_full, incl_full]

theorem quot_bot (l : G.Link) : l.quot ⊥ = l := by
  symm
  apply eq_quot
  · rw [Ob.quot_bot]
  · rw [proj_bot, arr_id, cut_bot, proj_bot]
end
end Link
variable [C.Tensor] [D.Tensor] [C.Tag] [D.Tag] [C.StrictZero] [D.StrictZero]
variable (G : C.Map D) [G.Total] [G.PP] [G.Sym]

def linkShape : C.Shape where
  Lab := G.Link
  obj := Link.src
  zero := 0
  plus a b := (Sheet.HasPlus.plus a b)
  tag := Link.tag
  sub := Link.sub
  quot := Link.quot
  obj_one := by exact Link.src_one G
  obj_mul _ _ := by (expose_names; exact Link.src_mul x x_1)
  obj_zero := by exact Eq.refl (Link.src 0)
  obj_plus _ _ := by (expose_names; exact Eq.refl (HasPlus.plus x x_1).src)
  obj_tag _ _ := by (expose_names; exact Link.src_tag x x_1)
  obj_sub _ _ := by (expose_names; exact Link.src_sub x (dom_sub G x.dom x_1))
  obj_quot _ _ := by (expose_names; exact Link.src_quot x (dom_quot G x.dom x_1))
  eq_zero _ := Link.eq_zero_of_src
  commute_tag a b := Link.tag_commute a b
  sub_inf := Link.sub_inf
  quot_inf := Link.quot_inf
  sub_full := Link.sub_full
  quot_bot := Link.quot_bot

abbrev LinkClosed (P : G.Link → Prop) : Prop := G.linkShape.Closed P

theorem linkClosed_of (P : G.Link → Prop)
    (zero : P 0) (one : P 1)
    (plus : ∀ l k, P l → P k → P ((Sheet.HasPlus.plus l k)))
    (mul : ∀ l k, P l → P k → P (l * k))
    (tag : ∀ l r, P l → P (l.tag r))
    (sub : ∀ l U, P l → U ≤ l.src.full → P (l.sub U))
    (quot : ∀ l U, P l → U ≤ l.src.full → P (l.quot U)) :
    G.LinkClosed P where
  zero := zero
  one := one
  plus := plus _ _
  mul := mul _ _
  tag p _ := tag _ _ p
  sub {l} p U := by
    have h := sub _ (U ⊓ _) p inf_le_right
    erw [Link.sub_inf] at h
    exact h
  quot {l} p U := by
    have h := quot _ (U ⊓ _) p inf_le_right
    erw [Link.quot_inf] at h
    exact h

theorem isStrict_of_shape {l : C.Ob → G.Link} (h : G.linkShape.IsSection l) :
    Section.IsStrict (F := G) ⟨l, fun _ => h.obj _⟩ where
  zero := h.zero
  one := h.one
  plus X Y _ _ := h.plus X Y
  mul X Y _ _ := h.mul X Y
  tag X r _ := h.tag X r
  sub X u _ _ _ := h.sub X u
  quot X u _ _ _ := h.quot X u
section
variable [C.FreeShape]

theorem exists_strict_section (P : G.Link → Prop) (closed : G.LinkClosed P)
    (surj : ∀ X, ∃ l : G.Link, l.src = X ∧ P l) :
    ∃ s : G.Section, s.IsStrict ∧ ∀ X, P (s.l X) := by
  obtain ⟨l, h, p⟩ := Shape.Closed.exists_section closed surj
  exact ⟨_, G.isStrict_of_shape h, p⟩

theorem strictify (P : G.Link → Prop) (closed : G.LinkClosed P)
    (surj : ∀ X, ∃ l : G.Link, l.src = X ∧ P l) :
    ∃ (G' : C.Map D) (_ : G'.Total) (_ : G'.PP) (_ : G'.Sym)
      (_ : G'.Strict) (ε : G.Trans G'),
      ε.IsIso ∧ ε.Monoidal ∧ ∀ X, P (ε.link X) := by
  obtain ⟨s, hs, p⟩ := G.exists_strict_section P closed surj
  refine ⟨s.replace, inferInstance, inferInstance, inferInstance, s.strict hs,
    s.compare, s.isIso_compare, s.monoidal_compare, fun X => ?_⟩
  (focus (rewrite [Section.compare_link]; rotate_left; exact dom_all G X; try with_reducible rfl))
  exact p X

theorem strictify_simple :
    ∃ (G' : C.Map D) (_ : G'.Total) (_ : G'.PP) (_ : G'.Sym)
      (_ : G'.Strict) (ε : G.Trans G'), ε.IsIso ∧ ε.Monoidal := by
  obtain ⟨G', t, p, s, k, ε, i, m, _⟩ := G.strictify (fun _ => True) (Shape.Closed.top _)
    (fun X => ⟨G.link X, by exact src_link G (dom_all G X), trivial⟩)
  exact ⟨G', t, p, s, k, ε, i, m⟩
end
end
namespace Trans
variable {G : C.Map D} {F : D.Map E} {H : C.Map E}

def Constraint (η : (F.comp G).Trans H) (l : G.Link) : Prop :=
  F.arr l.iso = η.app l.src
section
variable [G.Total] [F.Total] [H.Total]

theorem square {G' : C.Map D} [G'.Total] (η : (F.comp G).Trans H)
    {ε : G.Trans G'} (i : ε.IsIso) (h : ∀ X, η.Constraint (ε.link X)) :
    F.comp G' = H ∧ ∀ X, F.arr (ε.app X) = η.app X := by
  have app (X) : F.arr (ε.app X) = η.app X := by
    have p := h X
    (focus (rewrite [Constraint, iso_link, src_link] at p; rotate_left; exact dom_all G X; exact IsIso.iso_app i (dom_all G X); exact dom_all G X; exact IsIso.iso_app i (dom_all G X); try with_reducible rfl))
    exact p
  refine ⟨ext_total (fun f => ?_), app⟩
  have k : (F.arr (ε.app f.src)).Iso := by exact iso_arr F (IsIso.iso_app i (dom_all G f.src)) (dom_all F (ε.app f.src).src)
  apply k.epi.cancel (by exact Eq.trans (Eq.trans (F.tgt_arr (ε.app f.src)) (congrArg (fun x => F.5 x) (tgt_app ε f.src))) (Eq.symm (Eq.trans ((Map.comp F G').src_arr f) (comp_ob F G' f.src)))) (by rw [app]; exact Eq.trans (tgt_app η f.src) (Eq.symm (H.src_arr f)))
  (focus (rewrite [comp_arr, ← arr_comp, ε.natural, arr_comp, app, app, η.natural, comp_arr]; rotate_left; exact (comp_dom F G f.src).mpr ⟨dom_all G f.src, dom_all F (G.ob f.src)⟩; exact (comp_dom F G f.tgt).mpr ⟨dom_all G f.tgt, dom_all F (G.ob f.tgt)⟩; exact Eq.trans (G.tgt_arr f) (Eq.symm (src_app ε f.tgt)); exact dom_all F (G.arr f).src; exact dom_all F (G.arr f).tgt; exact dom_all F (ε.app f.tgt).tgt; exact dom_all G f.src; exact dom_all G f.tgt; exact Eq.trans (tgt_app ε f.src) (Eq.symm (G'.src_arr f)); exact dom_all F (ε.app f.src).src; exact dom_all F (ε.app f.src).tgt; exact dom_all F (G'.arr f).tgt; try with_reducible rfl))
end
section
variable [F.Total] [H.Total] (η : (F.comp G).Trans H)

theorem constraint_iff (l : G.Link) :
    η.Constraint l ↔ η.Rel ((F.link l.tgt).comp l) (H.link l.src) := by
  constructor
  · intro h
    refine ⟨by exact Eq.trans (Link.src_comp (Eq.symm (Map.src_link F (dom_all F l.tgt)))) (Eq.symm (Map.src_link H (dom_all H l.src))), ?_⟩
    (focus (rewrite [Link.iso_comp, Map.iso_link, id_comp, Map.iso_link,
      Link.src_comp, id_comp]; rotate_left; exact tgt_app η l.src; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact dom_all H l.src; exact Eq.trans (F.tgt_arr l.iso) (congrArg (fun x => F.5 x) (Link.tgt_iso l)); exact dom_all F l.tgt; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); try with_reducible rfl))
    exact h
  · intro h
    have e := h.iso
    (focus (rewrite [Link.iso_comp, Map.iso_link, id_comp, Map.iso_link,
      Link.src_comp, id_comp] at e; rotate_left; exact tgt_app η l.src; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact dom_all H l.src; exact Eq.trans (F.tgt_arr l.iso) (congrArg (fun x => F.5 x) (Link.tgt_iso l)); exact dom_all F l.tgt; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); try with_reducible rfl))
    exact e
end
variable [C.Ab] [D.Ab] [E.Ab] [C.Tensor] [D.Tensor] [E.Tensor]
  [C.Tag] [D.Tag] [E.Tag] [C.StrictZero] [D.StrictZero]
  [G.Total] [G.PP] [G.Sym]
  [F.Total] [F.PP] [F.Sym] [F.Strict]
  [H.Total] [H.PP] [H.Sym] [H.Strict]

theorem constraint_closed (η : (F.comp G).Trans H) (i : η.IsIso) (m : η.Monoidal) :
    G.LinkClosed η.Constraint := by
  apply linkClosed_of
  · rw [constraint_iff, Link.src_zero, Link.tgt_zero, link_zero, link_zero, Link.comp_zero]
    exact Rel.zero η
  · rw [constraint_iff, Link.src_one, Link.tgt_one, link_one, link_one, Link.comp_one]
    exact Rel.one m
  · intro l k a b
    rw [constraint_iff] at a b ⊢
    (focus (rewrite [Link.src_plusP, Link.tgt_plusP, link_plus, link_plus, Link.comp_plus]; rotate_left; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact Eq.symm (Map.src_link F (dom_all F k.tgt)); exact dom_all H l.src; exact dom_all H k.src; exact dom_all F l.tgt; exact dom_all F k.tgt; try with_reducible rfl))
    exact a.plus b
  · intro l k a b
    rw [constraint_iff] at a b ⊢
    (focus (rewrite [Link.src_mul, Link.tgt_mul, link_mul, link_mul, Link.comp_mul]; rotate_left; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact Eq.symm (Map.src_link F (dom_all F k.tgt)); exact dom_all H l.src; exact dom_all H k.src; exact dom_all F l.tgt; exact dom_all F k.tgt; try with_reducible rfl))
    exact a.mul b m
  · intro l r a
    rw [constraint_iff] at a ⊢
    (focus (rewrite [Link.src_tag, Link.tgt_tag, link_tag, link_tag, Link.comp_tag]; rotate_left; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact dom_all H l.src; exact dom_all F l.tgt; try with_reducible rfl))
    exact a.tag r
  · intro l U a u
    rw [constraint_iff] at a ⊢
    (focus (rewrite [Link.src_sub, Link.tgt_sub, link_sub, link_sub, ← Link.comp_sub]; rotate_left; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact (comp_dom F G (l.src.sub U)).mpr ⟨dom_sub G l.dom U, dom_all F (G.ob (l.src.sub U))⟩; exact dom_all H l.src; exact dom_sub H (dom_all H l.src) U; exact u; exact dom_all F l.tgt; exact dom_sub F (dom_all F l.tgt) (l.cut U); exact Link.cut_le_full l U; exact dom_sub G l.dom U; exact dom_sub G l.dom U; try with_reducible rfl))
    exact a.sub i.respects (by exact (comp_dom F G ((Link.comp (Map.link F l.tgt) l).src.sub U)).mpr ⟨dom_sub G (dom_all G (Link.comp (Map.link F l.tgt) l).src) U, dom_all F (G.ob ((Link.comp (Map.link F l.tgt) l).src.sub U))⟩)
  · intro l U a u
    rw [constraint_iff] at a ⊢
    (focus (rewrite [Link.src_quot, Link.tgt_quot, link_quot, link_quot, ← Link.comp_quot]; rotate_left; exact Eq.symm (Map.src_link F (dom_all F l.tgt)); exact (comp_dom F G (l.src.quot U)).mpr ⟨dom_quot G l.dom U, dom_all F (G.ob (l.src.quot U))⟩; exact dom_all H l.src; exact dom_quot H (dom_all H l.src) U; exact u; exact dom_all F l.tgt; exact dom_quot F (dom_all F l.tgt) (l.cut U); exact Link.cut_le_full l U; exact dom_quot G l.dom U; exact dom_quot G l.dom U; try with_reducible rfl))
    exact a.quot i.respects (by exact (comp_dom F G ((Link.comp (Map.link F l.tgt) l).src.quot U)).mpr ⟨dom_quot G (dom_all G (Link.comp (Map.link F l.tgt) l).src) U, dom_all F (G.ob ((Link.comp (Map.link F l.tgt) l).src.quot U))⟩)

theorem strictify_square [C.FreeShape] (η : (F.comp G).Trans H)
    (i : η.IsIso) (m : η.Monoidal)
    (liftable : ∀ X, ∃ a : D.Arr, a.src = G.ob X ∧ a.Iso ∧ F.arr a = η.app X) :
    ∃ (G' : C.Map D) (_ : G'.Total) (_ : G'.PP) (_ : G'.Sym)
      (_ : G'.Strict) (ε : G.Trans G'),
      ε.IsIso ∧ ε.Monoidal ∧
      F.comp G' = H ∧ ∀ X, F.arr (ε.app X) = η.app X := by
  have p (X) : ∃ l : G.Link, l.src = X ∧ η.Constraint l := by
    obtain ⟨a, h, j, e⟩ := liftable X
    exact ⟨⟨X, a.tgt, by exact dom_all G X, a, by exact on_iff.mpr ⟨h, Eq.refl a.tgt⟩, j⟩, rfl, e⟩
  obtain ⟨G', t, pp, s, k, ε, ei, em, e⟩ :=
    G.strictify _ (η.constraint_closed i m) p
  exact ⟨G', t, pp, s, k, ε, ei, em, η.square ei e⟩
end Trans
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Linear.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Center
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X Y : C.Ob} {f g : C.Arr}
namespace Center
alias extPort := Conjectures.Bsd.SeedC03.Sheet.Center.ext
@[simp] alias src_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.src_app
@[simp] alias tgt_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.tgt_app

instance : Zero C.Center := ⟨{
  app X := X.zero X
  on X := ⟨rfl, rfl⟩
  natural f := by simp
  stable X U _ := Arr.map_le_iff.mpr fun _ _ => U.zero_mem }⟩

instance : One C.Center := ⟨{
  app X := X.id
  on X := ⟨rfl, rfl⟩
  natural f := by simp
  stable X U _ := Arr.map_le_iff.mpr fun _ hx => X.id_mem_of_mem hx }⟩

instance : Add C.Center := ⟨fun z w => {
  app X := z.app X + w.app X
  on X := by simp
  natural f := by
    rw [Arr.comp_add, Arr.add_comp, z.natural, w.natural] <;> simp
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => by
    rw [Arr.add_apply (by simp)]
    exact U.add_mem (z.app_mem hu hx) (w.app_mem hu hx) }⟩

instance : Neg C.Center := ⟨fun z => {
  app X := - z.app X
  on X := by simp
  natural f := by rw [Arr.comp_neg, Arr.neg_comp, z.natural]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => U.neg_mem (z.app_mem hu hx) }⟩

instance : Mul C.Center := ⟨fun z w => {
  app X := (Sheet.Arr.comp (z.app X) (w.app X))
  on X := by simp
  natural f := by rw [← Arr.comp_assoc, z.natural, Arr.comp_assoc, w.natural, ← Arr.comp_assoc]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => z.app_mem hu (w.app_mem hu hx) }⟩
@[simp] alias zero_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.zero_app
@[simp] alias one_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.one_app
@[simp] alias add_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.add_app
@[simp] alias neg_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.neg_app
@[simp] alias mul_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.mul_app

instance : CommRing C.Center := {
  nsmul := nsmulRec
  zsmul := zsmulRec
  , add_assoc x y z := at_ext fun X => add_assoc (atEnd x X) (atEnd y X) (atEnd z X)
  , add_zero x := at_ext fun X => add_zero (atEnd x X)
  zero_add x := at_ext fun X => zero_add (atEnd x X)
  , add_comm x y := at_ext fun X => add_comm (atEnd x X) (atEnd y X)
  neg_add_cancel x := at_ext fun X => neg_add_cancel (atEnd x X)
  mul_assoc x y z := at_ext fun X => mul_assoc (atEnd x X) (atEnd y X) (atEnd z X)
  mul_zero x := at_ext fun X => mul_zero (atEnd x X)
  zero_mul x := at_ext fun X => zero_mul (atEnd x X)
  mul_one x := at_ext fun X => mul_one (atEnd x X)
  one_mul x := at_ext fun X => one_mul (atEnd x X)
  left_distrib x y z := at_ext fun X => mul_add (atEnd x X) (atEnd y X) (atEnd z X)
  right_distrib x y z := at_ext fun X => add_mul (atEnd x X) (atEnd y X) (atEnd z X)
  mul_comm x y := ext fun X => y.natural_on (x.on X)
}
end Center
@[simp] alias Ob.arr_centerPort := Conjectures.Bsd.SeedC03.Sheet.Ob.arr_center
universe u
variable {K : Type u} [Field K]
variable [C.Linear K]
@[simp] alias scalar_appPort := Conjectures.Bsd.SeedC03.Sheet.scalar_app
namespace Ob
@[simp] alias src_scaPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_sca
@[simp] alias tgt_scaPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_sca
@[simp] alias sca_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.sca_zero
@[simp] alias sca_onePort := Conjectures.Bsd.SeedC03.Sheet.Ob.sca_one
@[simp] alias sca_negPort := Conjectures.Bsd.SeedC03.Sheet.Ob.sca_neg
end Ob
namespace Arr
@[simp] alias src_smulPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_smul
@[simp] alias tgt_smulPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_smul

@[simp] theorem smul_id (X : C.Ob) (a : K) : a • X.id = X.sca a := by
  rw [← sca_comp a (X.tgt_id), comp_id (X.src_sca a)]

@[simp] theorem smul_zero (X Y : C.Ob) (a : K) : a • X.zero Y = X.zero Y := by
  rw [← sca_comp a (X.tgt_zero Y), comp_zero, Ob.tgt_sca]

@[simp] theorem zero_smul (f : C.Arr) : (0 : K) • f = f.src.zero f.tgt := by
  rw [← sca_comp _ rfl, Ob.sca_zero, zero_comp]

theorem smul_comp (a : K) (f g : C.Arr) : (Sheet.Arr.comp ((a • f)) g) = a • ((Sheet.Arr.comp f g)) :=
  rfl

theorem comp_smul (f : C.Arr) (a : K) (g : C.Arr) : (Sheet.Arr.comp f ((a • g))) = a • ((Sheet.Arr.comp f g)) := by
  rw [← comp_sca _ rfl, ← comp_assoc, comp_sca a (src_comp f g)]

instance : MulAction K C.Arr where
  one_smul f := by rw [← sca_comp _ rfl, Ob.sca_one, id_comp rfl]
  mul_smul a b f := by
    rw [← sca_comp _ rfl, Ob.sca_mul, comp_assoc, sca_comp b rfl, sca_comp a (tgt_smul b f)]

@[simp] theorem smul_sca (a b : K) (X : C.Ob) : a • X.sca b = X.sca (a*b) := by
  rw [← sca_comp _ (X.tgt_sca b), Ob.sca_mul]

theorem add_smul (a b : K) (f : C.Arr) : (a+b) • f = a • f + b • f := by
  rw [← sca_comp _ rfl, Ob.sca_add, add_comp (by simp), sca_comp a rfl, sca_comp b rfl]

@[simp] theorem neg_smul (a : K) (f : C.Arr) : (-a) • f = -(a • f) := by
  rw [← sca_comp _ rfl, Ob.sca_neg, neg_comp, sca_comp a rfl]

@[simp] theorem smul_neg (a : K) (f : C.Arr) : a • (-f) = -(a • f) := by
  rw [← sca_comp _ (tgt_neg f), comp_neg, sca_comp a rfl]

theorem sub_smul (a b : K) (f : C.Arr) : (a-b) • f = a • f - b • f := by
  rw [sub_eq_add_neg, add_smul, neg_smul]
  rfl

theorem smul_add (a : K) (f g : C.Arr) : a • (f + g) = a • f + a • g := by
  refine Arr.ext (by simp) (by simp) fun x => ?_
  change f.tgt.sca a (f x + f.tgt.id (g (f.src.id x))) =
    (a • f) x + (a • f).tgt.id ((a • g) ((a • f).src.id x))
  rw [tgt_smul, src_smul, map_add]
  refine congrArg ((a • f) x + ·) ?_
  have h : ((Sheet.Arr.comp (f.tgt.sca a) (((Sheet.Arr.comp f.tgt.id g))))) = (Sheet.Arr.comp f.tgt.id ((a • g))) := by
    rw [comp_smul, sca_comp a (by simp)]
  exact congr_apply h (f.src.id x)

theorem smul_sub (a : K) (f g : C.Arr) : a • (f - g) = a • f - a • g := by
  change a • (f + -g) = _
  rw [smul_add, smul_neg]
  rfl
end Arr

instance : SMul K (X.Hom Y) :=
  ⟨fun a f => ⟨a • f.arr, f.on.smul a⟩⟩
@[simp] alias Ob.Hom.arr_smulPort := Conjectures.Bsd.SeedC03.Sheet.Ob.Hom.arr_smul

instance : Module K (X.Hom Y) := {
  one_smul f := Ob.Hom.ext (one_smul K f.arr)
  mul_smul a b f := Ob.Hom.ext (mul_smul a b f.arr)
  smul_zero a := Ob.Hom.ext (Arr.smul_zero X Y a)
  smul_add a f g := Ob.Hom.ext (Arr.smul_add a f.arr g.arr)
  zero_smul f := by apply Ob.Hom.ext; simp
  , add_smul a b f := Ob.Hom.ext (Arr.add_smul a b f.arr)
}

instance : Algebra K (X.Hom X) where
  algebraMap := X.center.comp (C.scalar K)
  commutes' a f := Ob.Hom.ext ((C.scalar K a).natural_on f.on).symm
  smul_def' a f := Ob.Hom.ext (Arr.sca_comp a f.on.tgt).symm
@[simp] alias Ob.Hom.arr_algebraMapPort := Conjectures.Bsd.SeedC03.Sheet.Ob.Hom.arr_algebraMap

instance : Algebra K C.Center :=
  (C.scalar K).toAlgebra
@[simp] alias Center.app_algebraMapPort := Conjectures.Bsd.SeedC03.Sheet.Center.app_algebraMap
@[simp] alias Center.smul_appPort := Conjectures.Bsd.SeedC03.Sheet.Center.smul_app
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.UP.Extras.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable {K : Type*} [Field K]

theorem Fits.center (hx : Fits U X) (z : ∀ i, (C i).Center) :
    FitsArr U (fun i => (z i).app (X i)) :=
  .of_on hx hx (.of_forall fun _ => Center.on ..)

theorem Fits.sca [∀ i, (C i).Linear K] (hx : Fits U X) (a : K) :
    FitsArr U (fun i => (X i).sca a) :=
  hx.center (fun i => (C i).scalar K a)

theorem FitsArr.smul [∀ i, (C i).Linear K] (hf : FitsArr U f) (a : K) :
    FitsArr U (fun i => a • f i) :=
  (hf.tgt.sca a).comp hf
section
variable [∀ i, (C i).Tensor] [∀ i, (C i).Tag]

theorem Fits.tag (hx : Fits U X) (r : ℝ) : Fits U (fun i => (X i).tag r) :=
  hx.of_le (.of_forall fun i => by
    have h := ((X i).iso_enter r).rk_eq
    rw [Ob.src_enter, Ob.tgt_enter] at h
    exact h.ge)

theorem Fits.enter (hx : Fits U X) (r : ℝ) : FitsArr U (fun i => (X i).enter r) :=
  .of_on hx (hx.tag r) (.of_forall fun _ => Ob.enter_on ..)
end
variable [Small.{1} ι] [UPTheory]

private def centerApp (z : ∀ i, (C i).Center) (x : (UP U C).Ob) : (UP U C).Arr :=
  arr U (fun i => (z i).app (rep x i))

private theorem centerApp_on (z : ∀ i, (C i).Center) (x : (UP U C).Ob) :
    (Sheet.Arr.On (centerApp z x) x x) := by
  simpa only [ob_rep, centerApp] using arr_on (U := U) (.of_forall fun i => (z i).on (rep x i))

private theorem centerApp_eq (z : ∀ i, (C i).Center) (hx : Fits U X) :
    centerApp z (ob U X) = arr U (fun i => (z i).app (X i)) :=
  arr_congr ((rep_ob hx).mono fun _ => congrArg _)
variable [∀ i, (C i).Reg]
variable (U C)

private def centerVal (z : ∀ i, (C i).Center) : (UP U C).Center where
  app := centerApp z
  on := centerApp_on z
  natural a := by
    let I := (UP U C).idMap
    refine natural_extend I I (centerApp z) (centerApp_on z) ?_ a
    intro f hf
    change (Sheet.Arr.comp (arr U f) _) = (Sheet.Arr.comp _ (arr U f))
    rw [src_arr, tgt_arr, centerApp_eq z hf.src, centerApp_eq z hf.tgt,
      ← arr_comp hf (hf.src.center z), ← arr_comp (hf.tgt.center z) hf]
    exact arr_congr (.of_forall fun _ => Center.natural ..)
  stable x a ha := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨A, hA, rfl⟩ := cut_lift_on hx ha
    have ht := hx.cut (.of_forall hA)
    rw [centerApp_eq z hx, ← cut_map (hx.center z) ht]
    exact cut_mono ht (.of_forall fun i => (z i).stable _ _ (hA i))

def center : (∀ i, (C i).Center) →+* (UP U C).Center where
  toFun := centerVal U C
  map_one' := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    exact (centerApp_eq 1 hx).trans (arr_id hx)
  map_mul' z w := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    change centerApp (z*w) _ = (Sheet.Arr.comp (centerApp z _) (centerApp w _))
    rw [centerApp_eq _ hx, centerApp_eq z hx, centerApp_eq w hx]
    exact arr_comp (hx.center z) (hx.center w)
  map_zero' := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    exact (centerApp_eq 0 hx).trans (arr_zero hx hx)
  map_add' z w := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    change centerApp (z+w) _ = centerApp z _ + centerApp w _
    rw [centerApp_eq _ hx, centerApp_eq z hx, centerApp_eq w hx]
    exact arr_add (hx.center z) (hx.center w)
variable {U C}

theorem arr_center (hx : Fits U X) (z : ∀ i, (C i).Center) :
    arr U (fun i => (z i).app (X i)) = (center U C z).app (ob U X) :=
  (centerApp_eq z hx).symm

theorem center_congr {z w : ∀ i, (C i).Center}
    (h : ∀ᶠ i in (U : Filter ι), z i = w i) :
    center U C z = center U C w := by
  refine Center.ext fun x => ?_
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  rw [← arr_center hx, ← arr_center hx]
  exact arr_congr (h.mono fun i hi => by rw [hi])
section
variable [∀ i, (C i).Linear K]

instance : (UP U C).Linear K :=
  Linear.ofScalar ((center U C).comp (RingHom.pi (fun i => (C i).scalar K)))

theorem arr_sca (hx : Fits U X) (a : K) :
    arr U (fun i => (X i).sca a) = (ob U X).sca a :=
  arr_center hx (fun i => (C i).scalar K a)

theorem arr_smul (hf : FitsArr U f) (a : K) :
    arr U (fun i => a • f i) = a • arr U f := by
  change _ = (Sheet.Arr.comp ((arr U f).tgt.sca a) (arr U f))
  rw [tgt_arr, ← arr_sca hf.tgt]
  exact arr_comp (hf.tgt.sca a) hf
end
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

instance [∀ i, (C i).Linear K] [∀ i, (C i).Compatible K] :
    (UP U C).Compatible K where
  tensor x y a := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    rw [← ob_mul hx hy, ← arr_sca (hx.mul hy), ← arr_sca hx, ← arr_id hy,
      ← arr_mul (hx.sca a) hy.id]
    exact arr_congr (.of_forall fun _ => Compatible.tensor ..)

instance : (UP U C).Biexact :=
  biexact_of_len_mul tensor_length
variable [∀ i, (C i).Tag]

instance instTag : (UP U C).Tag where
  tagged x r := ob U (fun i => (rep x i).tag r)
  enter x r := arr U (fun i => (rep x i).enter r)
  enter_on x r := by
    simpa only [ob_rep] using arr_on (U := U)
      (.of_forall fun i => (rep x i).enter_on r)
  enter_iso x r :=
    arr_iso ((fits_rep x).enter r) (.of_forall fun _ => Ob.iso_enter ..)
  apart x y _ _ h := ob_apart ((fits_rep x).tag _) ((fits_rep y).tag _)
    (.of_forall fun _ => Ob.tag_apart _ _ h)

theorem ob_tag (hx : Fits U X) (r : ℝ) :
    ob U (fun i => (X i).tag r) = (ob U X).tag r := by
  symm
  apply ob_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

theorem arr_enter (hx : Fits U X) (r : ℝ) :
    arr U (fun i => (X i).enter r) = (ob U X).enter r := by
  symm
  apply arr_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

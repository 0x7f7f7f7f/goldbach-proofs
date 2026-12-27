import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V001
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Sqrt

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Explicit proof references from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf, adapted to the pinned declarations. -/

-- OAI.NumberTheory.RankCircuits.NSA.LegalRules
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open GermKit

instance objLaw : Law Obj.{u} (internalSpace Dyn.{u+1}) :=
  ⟨@ibox (fixed (Type u))⟩

instance objAllLegal : AllLegal Obj.{u} :=
  ⟨fun x I => isInternal_const I (ibox (A := fixed (Type u)) x)⟩


set_option maxHeartbeats 1500000 in
theorem germEquiv_ibox {A : Obj.{u}} (x : A) :
    germEquiv _ (ibox x) = payload x := by
  obtain ⟨j,a,h⟩ := exists_rep_hy A
  obtain ⟨r,y,hy⟩ := h.exists_rep x
  clear h
  have ht : Rep r.stage A (fun i => a (r i)) := hy.type
  rw [hy]
  exact rep_hy.mp (rep_ibox ht hy)

namespace Lift

variable {α : Type u} {β : Type v} {γ : Type w}

set_option maxHeartbeats 1500000 in
def map (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv _).symm (G.map f (germEquiv _ x))

set_option maxHeartbeats 1500000 in
def map₂ (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv _).symm (G.map₂ f (germEquiv _ x) (germEquiv _ y))

set_option maxHeartbeats 1500000 in
theorem map_eq (f : α → β) (x : Hy α) :
    map f x = (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f (ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed β) (by
                  (
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q5 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q4 (@Transfer.tr_std q1 (Type v) β) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                   exact Transfer.doneClose _ _ q8))) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  apply (germEquiv _).injective
  have r : Rep j (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f (ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed β) (by
                     (
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q4 (@Transfer.tr_std q1 (Type v) β) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                      exact Transfer.doneClose _ _ q8))) (fun i => f (a i)) := by (
                                                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q4
                                                                                     (@Transfer.tr_std q1 (Type v) β) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                                                   have q9 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ a (@Transfer.Prog.models_empty j) h
                                                                                   exact Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q9)
  rw [rep_hy.mp r, map, Equiv.apply_symm_apply, rep_hy.mp h]
  rfl

set_option maxHeartbeats 1500000 in
theorem map₂_eq (f : α → β → γ) (x : Hy α) (y : Hy β) :
    map₂ f x y = (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
      (fixed α) Transfer.Prog.empty x) y) (fixed γ) (by
                     (
                      have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) _ (fixed γ) _ q7 (@Transfer.tr_std q1 (Type w) γ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                        (Type v) β) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                      exact Transfer.doneClose _ _ q13))) := by
  obtain ⟨j,a,b,h,h'⟩ := pair_rep_hy x y
  apply (germEquiv _).injective
  have r : Rep j (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
    (fixed α) Transfer.Prog.empty x) y) (fixed γ) (by
                     (
                      have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) _ (fixed γ) _ q7 (@Transfer.tr_std q1 (Type w) γ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                        (Type v) β) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                      exact Transfer.doneClose _ _ q13))) (fun i => f (a i) (b i)) := by (
                                                                                          have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _
                                                                                            (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) =>
                                                                                            have q7 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ =>
                                                                                            f ρ.1.2 ρ.2) _ (fixed γ) _ q7 (@Transfer.tr_std q1 (Type w) γ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                            (@Transfer.tr_std q1 (Type v) β) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                                                          have q14 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ a (@Transfer.Prog.models_empty j) h
                                                                                          have q15 := Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ b q14 h'
                                                                                          exact Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q15)
  rw [rep_hy.mp r, map₂, Equiv.apply_symm_apply, rep_hy.mp h, rep_hy.mp h']
  rfl

set_option maxHeartbeats 1500000 in
theorem rep_map {j : ShelfModel.Stage} {x : Hy α} {X : ShelfModel.Sample → α}
    (f : α → β) (hx : Rep j x X) : Rep j (map f x) (fun i => f (X i)) := by
  apply rep_hy.mpr
  rw [map, Equiv.apply_symm_apply, rep_hy.mp hx]
  rfl

theorem rep_map₂ {j : ShelfModel.Stage} {x : Hy α} {X : ShelfModel.Sample → α}
    {y : Hy β} {Y : ShelfModel.Sample → β} (f : α → β → γ) (hx : Rep j x X) (hy : Rep j y Y) :
    Rep j (map₂ f x y) (fun i => f (X i) (Y i)) := by
  apply rep_hy.mpr
  rw [map₂, Equiv.apply_symm_apply, rep_hy.mp hx, rep_hy.mp hy]
  rfl

theorem plot_map (f : α → β) {I : Probe} {x : I → Hy α} (hx : Plot x) :
    Plot (fun i => map f (x i)) := by
  obtain ⟨x,rfl⟩ := hx.internal
  apply (plot_internal _).mpr
  obtain ⟨j,a,ha⟩ := exists_rep_hy I.obj
  obtain ⟨r,X,hX⟩ := (rep_arr ha (rep_std j α)).exists_rep x
  have hi := ha.reidx r
  obtain ⟨z,hz⟩ := (rep_arr hi (rep_std r.stage β)).exists_represented (fun k i => f (X k i))
  refine ⟨z,funext fun i => ?_⟩
  obtain ⟨t,I',ht⟩ := hi.exists_rep i
  exact ((rep_map f (rep_ieval (hi.reidx t) (rep_std t.stage α) (hX.reidx t) ht)).eq_iff
    (rep_ieval (hi.reidx t) (rep_std t.stage β) (hz.reidx t) ht)).mpr (Eventually.of_forall fun _ => rfl)

theorem plot_map₂ (f : α → β → γ) {I : Probe} {x : I → Hy α} {y : I → Hy β}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => map₂ f (x i) (y i)) := by
  obtain ⟨x,rfl⟩ := hx.internal
  obtain ⟨y,rfl⟩ := hy.internal
  apply (plot_internal _).mpr
  obtain ⟨j,a,ha⟩ := exists_rep_hy I.obj
  obtain ⟨r,X,hX⟩ := (rep_arr ha (rep_std j α)).exists_rep x
  obtain ⟨s,Y,hY⟩ := (rep_arr (ha.reidx r) (rep_std r.stage β)).exists_rep y
  have hi := (ha.reidx r).reidx s
  obtain ⟨z,hz⟩ := (rep_arr hi (rep_std s.stage γ)).exists_represented (fun k i => f (X (s k) i) (Y k i))
  refine ⟨z,funext fun i => ?_⟩
  obtain ⟨t,I',ht⟩ := hi.exists_rep i
  exact ((rep_map₂ f (rep_ieval (hi.reidx t) (rep_std t.stage α) ((hX.reidx s).reidx t) ht)
    (rep_ieval (hi.reidx t) (rep_std t.stage β) (hY.reidx t) ht)).eq_iff
    (rep_ieval (hi.reidx t) (rep_std t.stage γ) (hz.reidx t) ht)).mpr (Eventually.of_forall fun _ => rfl)

theorem liftPred_eq (p : α → Prop) (x : Hy α) :
    Germ.LiftPred p (germEquiv _ x).1 = Truth (map p x) := by
  rw [map_eq]
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  rw [rep_hy.mp h]
  apply propext
  symm
  change Transfer.Tr j _ (fun i => p (a i))
  (
   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
     have q5 := (Transfer.Prog.fits _ (fun ρ => Prop) (fun ρ => p ρ.2) _ (fixed Prop) _ q4 (@Transfer.tr_std q1 Type Prop) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
   have q9 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ a (@Transfer.Prog.models_empty j) h
   have q10 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q9
   have q11 := Transfer.doneClose _ _ q8
   have q12 := Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => Prop) (fun ρ => p ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x)
     (fixed Prop) q11) _ (fun i => p (a i)) (@Transfer.Prog.models_empty j) q10
   exact Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q12)

end Lift

namespace Transfer.Prog

variable {I : Probe}

set_option maxHeartbeats 1500000 in
theorem plot_push (Γ : Type u) (α : Γ → Type v)
    {A : I → Obj} {e : I → Env Γ} {x : ∀ i, A i} (he : Plot e) (hx : Plot x) :
    Plot (fun i => push Γ α (A i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using
    Lift.plot_map₂ (pushDyn α) he (plot_ibox hx)

set_option maxHeartbeats 1500000 in
theorem plot_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : Plot e) :
    Plot (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact Lift.plot_map (assertDyn P) he

set_option maxHeartbeats 1500000 in
theorem plot_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact Lift.plot_map (fun γ => Option.elim γ PEmpty F) he

set_option maxHeartbeats 1500000 in
theorem plot_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact legal_truth.map (Lift.plot_map _ he)

set_option maxHeartbeats 1500000 in
theorem plot_read (Γ : Type u) (α : Γ → Type v) (f : ∀ γ, α γ)
    {e : I → Env Γ} {A : I → Obj} {h : ∀ i, Fits Γ α f (e i) (A i)} (he : Plot e) :
    Plot (fun i => read Γ α f (e i) (A i) (h i)) := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  change IsInternal (fun i => ibox (read Γ α f (e i) (A i) (h i)))
  convert (Lift.plot_map g he).internal using 1
  ext i

  apply (germEquiv _).injective
  rw [germEquiv_ibox, read_impl, Lift.map, Equiv.apply_symm_apply]
  exact payload_fromPayload (A i) (result f (e i)) (h i)

end Transfer.Prog

set_option maxHeartbeats 1500000 in
theorem legal_ieval_const {A : Obj.{u}} {B : Obj.{v}} (f : (Arr A B)) :
    Legal (ieval f) :=
  (isInternal_arr f).legal

set_option maxHeartbeats 1500000 in
theorem legal_ieval :
    Legal (fun (A : Obj.{u}) (B : Obj.{v}) => @ieval A B) := by
  unfold ieval
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                plot_fun fun J_3 r_2 x_3 a =>
                  Transfer.Prog.plot_read
                    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 → ρ.2)) × ρ.1.1.2)
                    (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 → ρ.2))
                      (fun ρ => ρ.1.1.2)
                      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v)
                        (fun ρ => ρ.1.2 → ρ.2)
                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u)
                            (legal_auto Transfer.Prog.empty J_3)
                            (Plot.app (Plot.asLegal ‹Plot x› J_3)
                              (Plot.app (legal_ieval_const r J_3)
                                (Plot.app (legal_ieval_const r_1 J_3)
                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                          (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                            (Plot.app (legal_ieval_const r_1 J_3)
                              (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                        (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))
                      ‹Plot x_3›)

section
variable {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

set_option maxHeartbeats 1500000 in
theorem plot_ite {c : I → Prop} [∀ i, Decidable (c i)]
    {x y : ∀ i, α i} (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if c i then x i else y i) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  exact S.patch p hx hy
    (fun i h => congrArg Law.code (if_pos ((hp i).mpr h)))
    (fun i h => congrArg Law.code (if_neg (mt (hp i).mp h)))

set_option maxHeartbeats 1500000 in
theorem plot_dite {c : I → Prop} [∀ i, Decidable (c i)]
    {x : ∀ i, c i → α i} {y : ∀ i, ¬ c i → α i}
    (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if h : c i then x i h else y i h) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  apply plot_locality p
  · intro r hr
    let h i := (hp _).mpr (hr i)
    simpa only [dif_pos (h _)] using (hx.reindex r).app (plot_proof h)
  · intro r hr
    let h i := mt (hp _).mp (hr i)
    simpa only [dif_neg (h _)] using (hy.reindex r).app (plot_proof h)

end

section
variable {I : Probe} {α : I → Type u} {β : I → Type v}
  {S : Space} {T : Space} [∀ i, Law (α i) S] [∀ i, Law (β i) T]

set_option maxHeartbeats 1500000 in
theorem plot_pair {x : ∀ i, α i} {y : ∀ i, β i}
    (hx : Plot x) (hy : Plot y) : Plot (fun i => (x i, y i)) :=
  ⟨hx,hy⟩

set_option maxHeartbeats 1500000 in
theorem plot_fst {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

set_option maxHeartbeats 1500000 in
theorem plot_snd {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

variable {γ : ∀ i, α i → Type v} [∀ i a, Law (γ i a) T]

set_option maxHeartbeats 1500000 in
theorem plot_sigma_mk {x : ∀ i, α i} {y : ∀ i, γ i (x i)}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => (⟨x i,y i⟩ : Sigma (γ i))) := ⟨hx,hy⟩

set_option maxHeartbeats 1500000 in
theorem plot_sigma_fst {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

set_option maxHeartbeats 1500000 in
theorem plot_sigma_snd {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

end

section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]
variable {p : ∀ i, α i → Prop}

set_option maxHeartbeats 1500000 in
theorem plot_subtype_mk {x : ∀ i, α i} {h : ∀ i, p i (x i)}
    (hx : Plot x) :
    Plot (fun i => (⟨x i,h i⟩ : Subtype (p i))) := hx

set_option maxHeartbeats 1500000 in
theorem plot_val {x : ∀ i, Subtype (p i)}
    (hx : Plot x) : Plot (fun i => (x i).val) := hx

end

set_option maxHeartbeats 1500000 in
theorem legal_prop_cases {α : Type u} {S : Space} [Law α S] {f : Prop → α}
    (ht : Legal (f True)) (hf : Legal (f False)) : Legal f := by
  classical
  apply legal_fun
  intro I p hp
  have eq : (fun i => f (p i)) = fun i => if p i then f True else f False := by
    funext i
    by_cases h : p i <;> simp [h]
  rw [eq]
  exact plot_ite hp ht.plot hf.plot

set_option maxHeartbeats 1500000 in
theorem legal_truth_unary (f : Prop → Prop) : Legal f :=
  legal_prop_cases (legal_all _) (legal_all _)

set_option maxHeartbeats 1500000 in
theorem legal_truth_binary (f : Prop → Prop → Prop) : Legal f :=
  legal_prop_cases (legal_truth_unary _) (legal_truth_unary _)

set_option maxHeartbeats 1500000 in
theorem legal_and : Legal And := legal_truth_binary _
set_option maxHeartbeats 1500000 in
theorem legal_or : Legal Or := legal_truth_binary _
set_option maxHeartbeats 1500000 in
theorem legal_not : Legal Not := legal_truth_unary _
set_option maxHeartbeats 1500000 in
theorem legal_iff : Legal Iff := legal_truth_binary _
set_option maxHeartbeats 1500000 in
theorem legal_fact : Legal Fact := legal_truth_unary _
set_option maxHeartbeats 1500000 in
theorem legal_prop_eq : Legal (@Eq Prop) := legal_truth_binary _

set_option maxHeartbeats 1500000 in
theorem legal_forall_proof :
    Legal (fun (p : Prop) (q : p → Prop) => ∀ h, q h) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Prop), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → x i → Prop), Plot x_1 → Plot fun i => ∀ (h : x i), x_1 i h from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I p hp q hq => (?_ : Plot fun i => ∀ (h : p i), q i h)
  classical
  have eq : (fun i => ∀ h, q i h) = fun i => if h : p i then q i h else True := by
    funext i
    split
    · exact propext (forall_prop_of_true _)
    · rename_i h; simp [h]
  rw [eq]
  exact plot_dite hp hq (plot_fun fun J r x a => legal_auto True J)

set_option maxHeartbeats 1500000 in
theorem legal_internal_eq :
    Legal (fun (A : Obj) (x y : A) => x = y) := by
  have e : (fun (A : Obj) (x y : A) => x = y) =
      fun (A : Obj) (x y : A) => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2)) × ((ρ.1).2)) (fun ρ => ((ρ.1).2) = (ρ.2)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2)) (fun ρ => ((ρ.1).2)) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (ρ.2)) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (U.standard
        (Type _)) Transfer.Prog.empty A) x) y) := by
    funext A x y
    apply propext
    (suffices q0 : ∀ (A : Type _) (x y : A), x = y ↔ x = y from (by

        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) =>
          have q19 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage y q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (U.standard (Type _)) _ A _ (fun i => q2 (q4.run
          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ x _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = ρ.2) _ _ q12 :); have q14 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _
          (Rep.reidx q6 q7) q9) q13 :); have q17 := (fun (q15 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q15))) (q5 (q7.run q15)) (q8 q15) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q14 q17) :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q19 :) :); (Transfer.discharge _ _ _ _ _ q3 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q22 :)
        exact Transfer.doneClose _ _ q24); clear A x y; intro A x y)
    rfl
  rw [e]
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × ρ.1.2)
                  (fun ρ => ρ.1.2 = ρ.2)
                  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2)
                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2)
                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1)
                        (legal_auto Transfer.Prog.empty J_2)
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                      (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                        (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                    ‹Plot x_2›)

set_option maxHeartbeats 1500000 in
theorem legal_internal_nonempty :
    Legal (fun A : Obj => Nonempty A) := by
  have e : (fun A : Obj => Nonempty A) =
      fun A : Obj => Transfer.Prog.readProp ((_ : PUnit.{1}) × Type _) (fun ρ => Nonempty (ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (U.standard (Type _)) Transfer.Prog.empty A) := by
    funext A
    apply propext
    (suffices q0 : ∀ (A : Type _), Nonempty A ↔ Nonempty A from (by

        have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (U.standard (Type _)) _ A _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2) _ _ q4 :); have q6 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_nonempty _ _ q3) q5 :); have q8 := (Transfer.finish _ _ q6 (fun
          (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q9 :)
        exact Transfer.doneClose _ _ q11); clear A; intro A)
    rfl
  rw [e]
  exact fun I =>
          plot_fun fun J r x a =>
            Transfer.Prog.plot_readProp ((_ : PUnit.{1}) × Type u_1) (fun ρ => Nonempty ρ.2)
              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J)
                ‹Plot x›)

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Legal

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w

def ISigma {I : Obj.{u}} (A : Arr I (fixed (Type v))) : Obj :=
  readType ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A)

set_option maxHeartbeats 1500000 in
theorem rep_sigma {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j A aA) :
    Rep j (ISigma A) (fun i => Sigma (aA i)) :=
  rep_readType ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := j)) hI) hA)

def ISigma.mk {I : Obj.{u}} {A : Arr I (fixed (Type v))} (k : I) (x : A k) : ISigma A :=
  Prog.read ((ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (ρ.1.2 ρ.2)) (fun ρ => Sigma ρ.1.1.2) (fun ρ => @Sigma.mk ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (A k) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) k) x) (ISigma A) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
    obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
    obtain ⟨r3, ax, hx⟩ := (rep_ieval ((hI.reidx r1).reidx r2) (rep_std r2.stage (Type v)) (hA.reidx r2) hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (A k) _ x _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I _ k _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hk.reidx r3)) hx) (rep_sigma (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_smk {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j A aA)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak)
    {x : A k} {ax : (i : Sample) → (aA i) (ak i)} (hx : Rep j x ax) :
    Rep j (ISigma.mk k x) (fun i => @Sigma.mk (aI i) (aA i) (ak i) (ax i)) :=
  rep_read ((ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (ρ.1.2 ρ.2)) (fun ρ => Sigma ρ.1.1.2) (fun ρ => @Sigma.mk ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (A k) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) k) x) (ISigma A) _ _ (models_push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (A k) _ x _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I _ k _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := j)) hI) hA) hk) hx)

def ISigma.fst {I : Obj.{u}} {A : Arr I (fixed (Type v))} (z : ISigma A) : I :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Sigma ρ.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) z) I (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
    obtain ⟨r2, az, hz⟩ := (rep_sigma (hI.reidx r1) hA).exists_rep z
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hA.reidx r2)) hz) ((hI.reidx r1).reidx r2))

set_option maxHeartbeats 1500000 in
theorem rep_sfst {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j A aA)
    {z : ISigma A} {az : (i : Sample) → Sigma (aA i)} (hz : Rep j z az) :
    Rep j (ISigma.fst z) (fun i => (az i).1) :=
  rep_read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Sigma ρ.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) z) I _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := j)) hI) hA) hz)

def ISigma.snd {I : Obj.{u}} {A : Arr I (fixed (Type v))} (z : ISigma A) : A (ISigma.fst z) :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Sigma ρ.2)) (fun ρ => ρ.1.2 ρ.2.1) (fun ρ => ρ.2.2) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) z) (A (ISigma.fst z)) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
    obtain ⟨r2, az, hz⟩ := (rep_sigma (hI.reidx r1) hA).exists_rep z
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hA.reidx r2)) hz) (rep_ieval ((hI.reidx r1).reidx r2) (rep_std r2.stage (Type v)) (hA.reidx r2) (rep_sfst ((hI.reidx r1).reidx r2) (hA.reidx r2) hz)))

set_option maxHeartbeats 1500000 in
theorem rep_ssnd {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j A aA)
    {z : ISigma A} {az : (i : Sample) → Sigma (aA i)} (hz : Rep j z az) :
    Rep j (ISigma.snd z) (fun i => (az i).2) :=
  rep_read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (Sigma ρ.2)) (fun ρ => ρ.1.2 ρ.2.1) (fun ρ => ρ.2.2) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) z) (A (ISigma.fst z)) _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma A) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := j)) hI) hA) hz)

namespace ISigma
variable {I : Obj.{u}} {A : Arr I (fixed (Type v))}

@[simp] theorem fst_mk (k : I) (x : A k) : fst (mk k x) = k := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
  obtain ⟨r3, ax, hx⟩ := (rep_ieval ((hI.reidx r1).reidx r2) (rep_std r2.stage (Type v)) (hA.reidx r2) hk).exists_rep x
  exact ((rep_sfst (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3) (rep_smk (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3) (hk.reidx r3) hx)).eq_iff (hk.reidx r3)).mpr (Eventually.of_forall fun _ => rfl)

@[simp] theorem eta (z : ISigma A) : mk (fst z) (snd z) = z := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
  obtain ⟨r2, az, hz⟩ := (rep_sigma (hI.reidx r1) hA).exists_rep z
  exact ((rep_smk ((hI.reidx r1).reidx r2) (hA.reidx r2) (rep_sfst ((hI.reidx r1).reidx r2) (hA.reidx r2) hz) (rep_ssnd ((hI.reidx r1).reidx r2) (hA.reidx r2) hz)).eq_iff hz).mpr (Eventually.of_forall fun _ => rfl)

theorem mk_inj {i j : I} {x : A i} {y : A j} (h : mk i x = mk j y) :
    (⟨i,x⟩ : Σ k, Obj.El (A k)) = ⟨j,y⟩ := by
  have hij : i = j := by simpa using congrArg fst h
  subst j
  suffices hx : x = y by rw [hx]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep i
  obtain ⟨r3, ax, hx⟩ := (rep_ieval ((hI.reidx r1).reidx r2) (rep_std r2.stage (Type v)) (hA.reidx r2) hk).exists_rep x
  obtain ⟨r4, ay, hy⟩ := (rep_ieval (((hI.reidx r1).reidx r2).reidx r3) (rep_std r3.stage (Type v)) ((hA.reidx r2).reidx r3) (hk.reidx r3)).exists_rep y
  apply ((hx.reidx r4).eq_iff hy).mpr
  exact (((rep_smk ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hA.reidx r2).reidx r3).reidx r4) ((hk.reidx r3).reidx r4) (hx.reidx r4)).eq_iff (rep_smk ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hA.reidx r2).reidx r3).reidx r4) ((hk.reidx r3).reidx r4) hy)).mp h).mono fun _ e => eq_of_heq (Sigma.mk.inj e).2

theorem apply_mk {β : Sort w} (f : (i : I) → A i → β) (i : I) (x : A i) :
    f (fst (mk i x)) (snd (mk i x)) = f i x :=
  congrArg (fun p : Σ k, Obj.El (A k) => f p.1 p.2) (mk_inj (eta _))

end ISigma

section
variable {A : Obj.{u}} {B : Obj.{v}}

theorem arr_nonempty (f : A → B) : Nonempty (Arr A B) := by
  by_cases h : Nonempty A
  · exact ⟨iconst _ (f h.some)⟩
  · obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy A B
    apply (tr_nonempty _ _ (rep_arr ha hb)).mpr
    exact ((tr_not _ _ (tr_nonempty _ _ ha)).mp h).mono fun _ e => ⟨fun x => (e ⟨x⟩).elim⟩

def ipack (f : A → B) : (Arr A B) := by
  classical
  exact if h : IsInternal f then h.choose else (arr_nonempty f).some

theorem ipack_apply_of_internal {f : A → B} (h : IsInternal f) (a : A) :
    ipack f a = f a := by
  unfold ipack
  rw [dite_eq_left h]
  exact (congrFun h.choose_spec a).symm

theorem ipack_apply [Testable A] {f : A → B} (h : Legal f) (a : A) :
    ipack f a = f a :=
  ipack_apply_of_internal h.internal _

end


theorem tr_unbox {j : Stage} {I : Obj.{u}} {aI : Sample → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : ∀ i, aI i → Type v} (hA : Rep j A aA)
    {k : I} {ak : ∀ i, aI i} (hk : Rep j k ak)
    {B : Obj.{w}} {aB : Sample → Type w} (hB : Rep j B aB)
    {g : Arr (ISigma A) Dyn.{w}} {ag : ∀ i, Sigma (aA i) → GermKit.D.{w}} (hg : Rep j g ag) :
    Tr j (∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y)
      (fun i => ∀ x : aA i (ak i), ∃ y : aB i, ag i ⟨ak i,x⟩ = GermKit.D.mk (aB i) y) := by
  apply tr_all _ _ _ _ (rep_ieval hI (rep_std j (Type v)) hA hk)
  intro x r ax hx
  apply tr_ex _ _ _ _ (hB.reidx r)
  intro y t ay hy
  have hi := (hI.reidx r).reidx t
  have ha := (hA.reidx r).reidx t
  exact (rep_ieval (rep_sigma hi ha) (rep_std t.stage GermKit.D.{w}) ((hg.reidx r).reidx t)
    (rep_smk hi ha ((hk.reidx r).reidx t) (hx.reidx t))).eq_iff (rep_ibox ((hB.reidx r).reidx t) hy)

set_option maxHeartbeats 1500000 in
def readUnbox {I : Obj.{u}} {A : Arr I (fixed (Type v))} (g : Arr (ISigma A) Dyn.{w}) (k : I) (B : Obj.{w}) (h : ∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) : Arr (A k) B :=
  Prog.read { ρ : ((ρ : ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w))) × (Sigma ρ.1.1.2 → GermKit.D.{w})) // ∀ x : ρ.1.1.1.2 ρ.1.1.2, ∃ y : ρ.1.2, ρ.2 ⟨ρ.1.1.2,x⟩ = GermKit.D.mk ρ.1.2 y } (fun ρ => ρ.1.1.1.1.2 ρ.1.1.1.2 → ρ.1.1.2) (fun ρ => fun x => (ρ.2 x).choose) (assumeProof ((ρ : ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w))) × (Sigma ρ.1.1.2 → GermKit.D.{w})) (fun ρ => ∀ x : ρ.1.1.1.2 ρ.1.1.2, ∃ y : ρ.1.2, ρ.2 ⟨ρ.1.1.2,x⟩ = GermKit.D.mk ρ.1.2 y) (∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) (push ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w)) (fun ρ => Sigma ρ.1.1.2 → GermKit.D.{w}) (Arr (ISigma A) Dyn.{w}) (push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun _ => Type w) (fixed (Type w)) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) k) B) g) h) (Arr (A k) B) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
    obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
    obtain ⟨r3, aB, hB⟩ := (rep_std r2.stage (Type w)).exists_rep B
    obtain ⟨r4, ag, hg⟩ := (rep_arr (rep_sigma (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3)) (rep_std r3.stage GermKit.D.{w})).exists_rep g
    obtain ⟨r5, _, ah⟩ := reindex_of_eventually ((tr_unbox ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hA.reidx r2).reidx r3).reidx r4) ((hk.reidx r3).reidx r4) (hB.reidx r4) hg).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w))) × (Sigma ρ.1.1.2 → GermKit.D.{w})) (fun ρ => ∀ x : ρ.1.1.1.2 ρ.1.1.2, ∃ y : ρ.1.2, ρ.2 ⟨ρ.1.1.2,x⟩ = GermKit.D.mk ρ.1.2 y) (∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) _ h _ ah (models_push ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w)) (fun ρ => Sigma ρ.1.1.2 → GermKit.D.{w}) (Arr (ISigma A) Dyn.{w}) _ g _ _ (models_push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun _ => Type w) (fixed (Type w)) _ B _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I _ k _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := r5.stage)) (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hA.reidx r2).reidx r3).reidx r4).reidx r5)) (((hk.reidx r3).reidx r4).reidx r5)) ((hB.reidx r4).reidx r5)) (hg.reidx r5))) (rep_arr (rep_ieval (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (rep_std r5.stage (Type v)) ((((hA.reidx r2).reidx r3).reidx r4).reidx r5) (((hk.reidx r3).reidx r4).reidx r5)) ((hB.reidx r4).reidx r5)))

set_option maxHeartbeats 1500000 in
theorem rep_readUnbox {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j A aA)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak)
    {B : Obj.{w}} {aB : (i : Sample) → Type w} (hB : Rep j B aB)
    {g : Arr (ISigma A) Dyn.{w}} {ag : (i : Sample) → Sigma (aA i) → GermKit.D.{w}} (hg : Rep j g ag)
    (h : ∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) (ah : ∀ i, ∀ x : (aA i) (ak i), ∃ y : (aB i), (ag i) ⟨(ak i),x⟩ = GermKit.D.mk (aB i) y) :
    Rep j (readUnbox g k B h) (fun i => fun x => ((ah i) x).choose) :=
  rep_read { ρ : ((ρ : ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w))) × (Sigma ρ.1.1.2 → GermKit.D.{w})) // ∀ x : ρ.1.1.1.2 ρ.1.1.2, ∃ y : ρ.1.2, ρ.2 ⟨ρ.1.1.2,x⟩ = GermKit.D.mk ρ.1.2 y } (fun ρ => ρ.1.1.1.1.2 ρ.1.1.1.2 → ρ.1.1.2) (fun ρ => fun x => (ρ.2 x).choose) (assumeProof ((ρ : ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w))) × (Sigma ρ.1.1.2 → GermKit.D.{w})) (fun ρ => ∀ x : ρ.1.1.1.2 ρ.1.1.2, ∃ y : ρ.1.2, ρ.2 ⟨ρ.1.1.2,x⟩ = GermKit.D.mk ρ.1.2 y) (∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) (push ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w)) (fun ρ => Sigma ρ.1.1.2 → GermKit.D.{w}) (Arr (ISigma A) Dyn.{w}) (push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun _ => Type w) (fixed (Type w)) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) A) k) B) g) h) (Arr (A k) B) _ _ (models_assumeProof ((ρ : ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w))) × (Sigma ρ.1.1.2 → GermKit.D.{w})) (fun ρ => ∀ x : ρ.1.1.1.2 ρ.1.1.2, ∃ y : ρ.1.2, ρ.2 ⟨ρ.1.1.2,x⟩ = GermKit.D.mk ρ.1.2 y) (∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) _ h _ ah (models_push ((_ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2))) × (Type w)) (fun ρ => Sigma ρ.1.1.2 → GermKit.D.{w}) (Arr (ISigma A) Dyn.{w}) _ g _ _ (models_push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2)) (fun _ => Type w) (fixed (Type w)) _ B _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I _ k _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := j)) hI) hA) hk) hB) hg))

set_option maxHeartbeats 1500000 in
theorem readUnbox_spec {I : Obj.{u}} {A : Arr I (fixed (Type v))} (g : Arr (ISigma A) Dyn.{w}) (k : I) (B : Obj.{w}) (h : ∀ x : A k, ∃ y : B, g (ISigma.mk k x) = ibox y) (x : A k) :
    g (ISigma.mk k x) = ibox (readUnbox g k B h x) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep k
  obtain ⟨r3, aB, hB⟩ := (rep_std r2.stage (Type w)).exists_rep B
  obtain ⟨r4, ag, hg⟩ := (rep_arr (rep_sigma (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3)) (rep_std r3.stage GermKit.D.{w})).exists_rep g
  obtain ⟨r5, _, ah⟩ := reindex_of_eventually ((tr_unbox ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hA.reidx r2).reidx r3).reidx r4) ((hk.reidx r3).reidx r4) (hB.reidx r4) hg).mp h)
  have hu := rep_readUnbox (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((((hA.reidx r2).reidx r3).reidx r4).reidx r5) (((hk.reidx r3).reidx r4).reidx r5) ((hB.reidx r4).reidx r5) (hg.reidx r5) h ah
  have hi := (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have ha := ((((hA.reidx r2).reidx r3).reidx r4).reidx r5)
  have hb := ((hB.reidx r4).reidx r5)
  have hq := (((hk.reidx r3).reidx r4).reidx r5)
  have hG := (hg.reidx r5)
  obtain ⟨r,ax,hx⟩ := (rep_ieval hi (rep_std r5.stage (Type v)) ha hq).exists_rep x
  have hs := hi.reidx r
  have hd := ha.reidx r
  have ht := hq.reidx r
  apply ((rep_ieval (rep_sigma hs hd) (rep_std r.stage GermKit.D.{w}) (hG.reidx r)
    (rep_smk hs hd ht hx)).eq_iff (rep_ibox (hb.reidx r) (rep_ieval
      (rep_ieval hs (rep_std r.stage (Type v)) hd ht) (hb.reidx r) (hu.reidx r) hx))).mpr
  exact Eventually.of_forall fun j => (ah (r j) (ax j)).choose_spec

section
variable {I : Probe} {A : Arr I.obj (fixed (Type u))}

def unboxMap (g : Arr (ISigma A) Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : A i, ∃ y : B, g (ISigma.mk i x) = ibox y) :
    Arr (A i) B := readUnbox g i B h

theorem unboxMap_spec (g : Arr (ISigma A) Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : A i, ∃ y : B, g (ISigma.mk i x) = ibox y) (x : A i) :
    g (ISigma.mk i x) = ibox (unboxMap g i B h x) :=
  readUnbox_spec g i B h x

end

theorem rep_under {j : Stage} {δ b : Hy ℕ} {d a : Sample → ℕ}
    (hd : Rep j δ d) (ha : Rep j b a) (n : ℕ) :
    Tr j (underN δ b n) (fun i => a i ≤ d i ^ n) :=
  tr_readProp _ (fun ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ => ρ.1.2 ≤ ρ.2 ^ n) _ _
    (models_push _ (fun _ => ℕ) (fixed ℕ) _ δ _ _
      (models_push _ (fun _ => ℕ) (fixed ℕ) _ b _ _ models_empty ha) hd)

instance testable_prod (A : Obj) (B : Obj) [ha : Testable A] [hb : Testable B] :
    Testable (ProdObj A B) := by
  obtain ⟨_,m,h⟩ := ha
  obtain ⟨_,n,k⟩ := hb
  refine ⟨inferInstance,m+n,?_⟩
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy A B
  obtain ⟨r,d,hd⟩ := (rep_std j ℕ).exists_rep horizonN
  have u := ha.reidx r
  have v := hb.reidx r
  apply (rep_under hd (rep_hcard (rep_prod u v)) _).mpr
  filter_upwards [(rep_under hd (rep_hcard u) m).mp h, (rep_under hd (rep_hcard v) n).mp k] with i hi hj
  rw [Nat.card_prod,pow_add]
  exact Nat.mul_le_mul hi hj

instance testable_sub (A : Obj) (p : IPred A) [ha : Testable A] : Testable (ISub p) := by
  obtain ⟨fin,m,h⟩ := ha
  refine ⟨inferInstance,m,?_⟩
  obtain ⟨j,a,d,ha,hd⟩ := pair_rep_hy A horizonN
  obtain ⟨r,P,hp⟩ := (rep_arr ha (rep_std j Prop)).exists_rep p
  have u := ha.reidx r
  have v := hd.reidx r
  apply (rep_under v (rep_hcard (rep_isubtype u hp)) m).mpr
  filter_upwards [(rep_finite u).mp fin.out,(rep_under v (rep_hcard u) m).mp h] with i hi hj
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hj

set_option maxHeartbeats 1500000 in
instance testable_sigma (I : Obj.{u}) (A : Arr I (fixed (Type v)))
    [ha : Testable I] [hb : ∀ i, Testable (A i)] : Testable (ISigma A) := by
  obtain ⟨fin,m,h⟩ := ha
  obtain ⟨j,a,d,hi,hd⟩ := pair_rep_hy I horizonN
  obtain ⟨r,F,hF⟩ := (rep_arr hi (rep_std j (Type v))).exists_rep A
  have ha := hi.reidx r
  have hh := hd.reidx r
  have hf := (tr_all I _ (fun i => IsHFinite (A i)) (fun k i => Finite (F k i)) ha
    (fun i t y hy => rep_finite (rep_ieval (ha.reidx t) (rep_std t.stage (Type v)) (hF.reidx t) hy))).mp
      (fun i => (hb i).finite.out)
  have hfin := (rep_finite ha).mp fin.out
  constructor
  · refine ⟨(rep_finite (rep_sigma ha hF)).mpr ?_⟩
    filter_upwards [hfin,hf] with i hi hj
    infer_instance
  by_cases e : Nonempty I
  swap
  · refine ⟨0,(rep_under hh (rep_hcard (rep_sigma ha hF)) _).mpr ?_⟩
    filter_upwards [(tr_not _ _ (tr_nonempty _ _ ha)).mp e] with k hk
    have : IsEmpty (Sigma (F k)) := ⟨fun x => hk ⟨x.1⟩⟩
    simp
  have mx : ∀ᶠ k in base r.stage, ∃ x, Nat.card (Sigma (F k)) ≤ Nat.card (a (r k)) * Nat.card (F k x) := by
    filter_upwards [hfin,hf,(tr_nonempty _ _ ha).mp e] with k hi hj ne
    letI := Fintype.ofFinite (a (r k))
    obtain ⟨i,hi⟩ := Finite.exists_max (fun i => Nat.card (F k i))
    refine ⟨i, ?_⟩
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _j : a (r k), Nat.card (F k i) := Finset.sum_le_sum (fun j _ => hi j)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  obtain ⟨t,_,ht⟩ := reindex_of_eventually mx
  choose X hX using ht
  obtain ⟨i,hx⟩ := (ha.reidx t).exists_represented X
  obtain ⟨n,k⟩ := (hb i).card
  have u := ha.reidx t
  have v := hh.reidx t
  have w := hF.reidx t
  have wi := rep_ieval u (rep_std t.stage (Type v) ) w hx
  refine ⟨m+n,(rep_under v (rep_hcard (rep_sigma u w)) _).mpr ?_⟩
  filter_upwards [(rep_under v (rep_hcard u) m).mp h,(rep_under v (rep_hcard wi) n).mp k] with j hj hk
  rw [pow_add]
  exact (hX j).trans (Nat.mul_le_mul hj hk)

set_option maxHeartbeats 1800000 in
theorem plot_ipack {I : Probe} {A : I → Obj.{u}} {B : I → Obj.{v}} [∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => ipack (f i)) := by
  obtain ⟨A,rfl⟩ := hA.internal
  let z (i) (x) := ibox (f i x)
  have hz : Legal (fun p : ISigma A => z (ISigma.fst p) (ISigma.snd p)) := by
    unfold z
    exact fun I_1 =>
            plot_fun fun J r x a =>
              plot_ibox
                (Plot.app
                  (Plot.app (Plot.asLegal hf J)
                    (Transfer.Prog.plot_read
                      ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × Sigma ρ.2) (fun ρ => ρ.1.1.2)
                      (fun ρ => ρ.2.fst)
                      (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u))
                        (fun ρ => Sigma ρ.2)
                        (legal_auto
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u)
                            (Arr I.obj (fixed (Type u)))
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                              Transfer.Prog.empty I.obj)
                            A)
                          J)
                        ‹Plot x›)))
                  (Transfer.Prog.plot_read
                    ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × Sigma ρ.2)
                    (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd)
                    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u))
                      (fun ρ => Sigma ρ.2)
                      (legal_auto
                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u)
                          (Arr I.obj (fixed (Type u)))
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                            Transfer.Prog.empty I.obj)
                          A)
                        J)
                      ‹Plot x›)))
  obtain ⟨g,hg⟩ := hz.internal
  have spec (i : I) (x : ieval A i) : g (ISigma.mk i x) = ibox (f i x) :=
    (congrFun hg _).symm.trans (ISigma.apply_mk z i x)

  have hw (i : I) (x : ieval A i) : ∃ y : B i, g (ISigma.mk i x) = ibox y := ⟨_,spec i x⟩
  have e : (fun i => ipack (f i)) = fun i => unboxMap g i (B i) (hw i) := by
    funext i
    have eq : f i = unboxMap g i (B i) (hw i) :=
      funext fun x => ibox_inj ((spec i x).symm.trans (unboxMap_spec ..))
    exact arr_ext fun x => (ipack_apply_of_internal ⟨_,eq⟩ x).trans (congrFun eq x)
  rw [e]
  exact Transfer.Prog.plot_read
          { ρ :
            (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) ×
              (Sigma ρ.1.1.2 → GermKit.D) //
            ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } }
          (fun
              (ρ :
                { ρ :
                  (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) ×
                    (Sigma ρ.1.1.2 → GermKit.D) //
                  ∀ (x : ρ.1.1.1.2 ρ.1.1.2),
                    ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } }) =>
            ρ.1.1.1.1.2 ρ.1.1.1.2 → ρ.1.1.2)
          (fun
              (ρ :
                { ρ :
                  (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) ×
                    (Sigma ρ.1.1.2 → GermKit.D) //
                  ∀ (x : ρ.1.1.1.2 ρ.1.1.2),
                    ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } })
              (x : ρ.1.1.1.1.2 ρ.1.1.1.2) =>
            Exists.choose
              ((fun
                    (ρ :
                      { ρ :
                        (ρ :
                          (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) ×
                            Type v) ×
                          (Sigma ρ.1.1.2 → GermKit.D) //
                        ∀ (x : ρ.1.1.1.2 ρ.1.1.2),
                          ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } })
                    (x : ρ.1.1.1.1.2 ρ.1.1.1.2) =>
                  ρ.2 x)
                ρ x))
          (Transfer.Prog.plot_assumeProof
            ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) ×
              (Sigma ρ.1.1.2 → GermKit.D))
            (fun
                (ρ :
                  (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) ×
                    (Sigma ρ.1.1.2 → GermKit.D)) =>
              ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y })
            (Transfer.Prog.plot_push
              ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v)
              (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) =>
                Sigma ρ.1.1.2 → GermKit.D)
              (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2)
                (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) => Type v)
                (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u))
                  (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) => ρ.1.2)
                  (legal_auto
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3)
                      (fun (ρ : (_ : PUnit.{1}) × Type 3) => ρ.2 → Type u) (Arr I.obj (fixed (Type u)))
                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 3)
                        (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.1)
                      A)
                    I)
                  (plot_id I))
                hB)
              (legal_auto g I)))

set_option maxHeartbeats 1500000 in
def ppred {A : Obj} (p : A → Prop) : IPred A :=
  ipack (fun x => std (p x))

set_option maxHeartbeats 1500000 in
theorem mem_ppred {A : Obj} [Testable A] {p : A → Prop}
    (hp : Legal p) (a : A) : a ∈ ppred p ↔ p a := by
  unfold ppred
  change Truth _ ↔ _
  rw [ipack_apply (by exact fun I => plot_fun fun J r x a => Plot.app (legal_std_prop J) (Plot.app (hp J) ‹Plot x›)),truth_std]

set_option maxHeartbeats 1500000 in
theorem plot_ppred {I : Probe} {A : I → Obj} [∀ i, Testable (A i)]
    {p : ∀ i, A i → Prop} (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ppred (p i)) := by unfold ppred; exact plot_ipack hA (legal_auto (fixed Prop) I) (plot_fun fun J r x a => Plot.app (legal_std_prop J) (Plot.app (Plot.app (Plot.asLegal hp J) (Plot.app (legal_ieval_const r J)
      (plot_id J))) ‹Plot x›))

section


def iAll {A : Obj.{u}} (p : IPred A) : Prop :=
  readProp ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => ∀ x, ρ.2 x) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p)

set_option maxHeartbeats 1500000 in
theorem rep_iAll {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {p : IPred A} {ap : (i : Sample) → (aA i) → Prop} (hp : Rep j p ap) :
    Tr j (iAll p) (fun i => ∀ x, (ap i) x) :=
  tr_readProp ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => ∀ x, ρ.2 x) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hp)

theorem iAll_iff {A : Obj} (p : IPred A) : iAll p ↔ ∀ x, x ∈ p := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy A
  obtain ⟨r,P,hp⟩ := (rep_arr ha (rep_std j Prop)).exists_rep p
  have h := ha.reidx r
  exact (rep_iAll h hp).trans (tr_all A _ (fun x => x ∈ p) (fun k x => P k x) h
    (fun x s X hx => rep_truth (rep_ieval (h.reidx s) (rep_std s.stage Prop) (hp.reidx s) hx))).symm

variable {I : Probe} {A : I → Obj.{u}} [∀ i, Testable (A i)] {p : ∀ i, A i → Prop}

set_option maxHeartbeats 1500000 in
theorem plot_internal_forall (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∀ x, p i x) := by
  have e : (fun i => ∀ x, p i x) = fun i => iAll (ppred (p i)) :=
    funext fun i => propext ((iAll_iff _).trans
      (forall_congr' fun _ => mem_ppred (hp.legal i) _)).symm
  rw [e]
  exact Transfer.Prog.plot_readProp ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop))
          (fun ρ => ∀ (x : ρ.1.2), ρ.2 x)
          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop)
            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u) (legal_auto Transfer.Prog.empty I) hA)
            (plot_ppred hA hp))

set_option maxHeartbeats 1500000 in
theorem plot_internal_exists (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∃ x, p i x) := by
  have e : (fun i => ∃ x, p i x) = (fun i => ¬ ∀ x, ¬p i x) := by simp
  rw [e]
  exact Plot.app (legal_not I)
          (plot_internal_forall hA
            (plot_fun fun J r x a =>
              Plot.app (legal_not J)
                (Plot.app (Plot.app (Plot.asLegal hp J) (Plot.app (legal_ieval_const r J) (plot_id J)))
                  ‹Plot x›)))

end
set_option maxHeartbeats 1500000 in
theorem legal_truthData : Legal truthData := by
  unfold truthData
  exact fun I => plot_fun fun J r x a => Plot.app (legal_std_prop J) ‹Plot x›

end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.NSA.Present
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

section
variable {I : Obj} {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop)

set_option maxHeartbeats 1500000 in
theorem legal_family_present (b : ∀ i, β i) (a : ∀ i, α i)
    (ha : Legal a) (h : ∀ i, R i (a i) (b i)) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  exact legal_fun fun _ r hr =>
    (plot_present (fun j => R (r j)) _).mpr ⟨_, ha.map hr, fun j => h _⟩

set_option maxHeartbeats 1500000 in
theorem legal_family_present_iff [Testable I] (b : ∀ i, β i) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b ↔ ∃ a : ∀ i, α i, Legal a ∧ ∀ i, R i (a i) (b i) := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  refine ⟨?_, fun ⟨_,ha,h⟩ => legal_family_present R _ _ ha h⟩
  intro hb
  obtain ⟨J,r,s,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨a,ha,h⟩ := (plot_present (fun j => R (r j)) _).mp (hb.map (plot_arr r))
  let P (k : I → I) := ∃ f : ∀ i, α (k i), Legal f ∧ ∀ i, R (k i) (f i) (b (k i))
  have p : P (fun i => r (s i)) :=
    ⟨fun i => a (s i), by exact fun I_1 => plot_fun fun J_1 r_1 x a_1 => Plot.app (Plot.asLegal ha J_1) (Plot.app (legal_ieval_const s J_1) ‹Plot x›), fun i => h _⟩
  rw [funext e] at p
  exact p

end
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Algebra

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w

open Lift
variable {α : Type u} {β : Type v} {γ : Type w}
variable {j : Stage} {x y : Hy α} {a b : Sample → α}

theorem reps3 (x y z : Hy α) : ∃ j, ∃ a b c : Sample → α, Rep j x a ∧ Rep j y b ∧ Rep j z c := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  obtain ⟨r,c,hz⟩ := (rep_std j α).exists_rep z
  exact ⟨r.stage,_,_,c,hx.reidx r,hy.reidx r,hz⟩

instance [Zero α] : Zero (Hy α) := ⟨std 0⟩
instance [One α] : One (Hy α) := ⟨std 1⟩
instance [Add α] : Add (Hy α) := ⟨map₂ (fun x y => x+y)⟩
theorem pa [Add α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (x+y) (fun i => (a i)+(b i)) :=
  rep_map₂ (fun x y => x+y) h g
instance [Sub α] : Sub (Hy α) := ⟨map₂ (fun x y => x-y)⟩
theorem ps [Sub α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (x-y) (fun i => (a i)-(b i)) :=
  rep_map₂ (fun x y => x-y) h g
instance [Mul α] : Mul (Hy α) := ⟨map₂ (fun x y => x*y)⟩
theorem pm [Mul α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (x*y) (fun i => (a i)*(b i)) :=
  rep_map₂ (fun x y => x*y) h g
instance [Div α] : Div (Hy α) := ⟨map₂ (fun x y => x/y)⟩
theorem pd [Div α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (x/y) (fun i => (a i)/(b i)) :=
  rep_map₂ (fun x y => x/y) h g
instance [Mod α] : Mod (Hy α) := ⟨map₂ (fun x y => x % y)⟩
theorem pmod [Mod α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (x % y) (fun i => (a i) % (b i)) :=
  rep_map₂ (fun x y => x % y) h g
instance [Neg α] : Neg (Hy α) := ⟨map (fun x => -x)⟩
theorem pn [Neg α] (h : Rep j x a) :
    Rep j (-x) (fun i => -(a i)) :=
  rep_map (fun x => -x) h
instance [Inv α] : Inv (Hy α) := ⟨map (fun x => x⁻¹)⟩
theorem pii [Inv α] (h : Rep j x a) :
    Rep j (x⁻¹) (fun i => (a i)⁻¹) :=
  rep_map (fun x => x⁻¹) h
instance [LE α] : LE (Hy α) := ⟨fun x y => Truth (map₂ (fun x y => x ≤ y) x y)⟩
theorem ple [LE α] (h : Rep j x a) (g : Rep j y b) :
    Tr j (x ≤ y) (fun i => (a i) ≤ (b i)) :=
  rep_truth (rep_map₂ (fun x y => x ≤ y) h g)
instance [LT α] : LT (Hy α) := ⟨fun x y => Truth (map₂ (fun x y => x < y) x y)⟩
theorem plt [LT α] (h : Rep j x a) (g : Rep j y b) :
    Tr j (x < y) (fun i => (a i) < (b i)) :=
  rep_truth (rep_map₂ (fun x y => x < y) h g)
instance [Min α] : Min (Hy α) := ⟨map₂ (fun x y => min x y)⟩
theorem pmin [Min α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (min x y) (fun i => min (a i) (b i)) :=
  rep_map₂ (fun x y => min x y) h g
instance [Max α] : Max (Hy α) := ⟨map₂ (fun x y => max x y)⟩
theorem pmax [Max α] (h : Rep j x a) (g : Rep j y b) :
    Rep j (max x y) (fun i => max (a i) (b i)) :=
  rep_map₂ (fun x y => max x y) h g

instance [NatCast α] : NatCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [IntCast α] : IntCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [RatCast α] : RatCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [NNRatCast α] : NNRatCast (Hy α) := ⟨fun n => std (n : α)⟩

instance [NSMul α] : NSMul (Hy α) := ⟨fun n => map (fun x => n • x)⟩
theorem pns [NSMul α] (n : ℕ) (h : Rep j x a) :
    Rep j (n • x) (fun i => n • (a i)) := rep_map (fun x => n • x) h
instance [ZSMul α] : ZSMul (Hy α) := ⟨fun n => map (fun x => n • x)⟩
theorem pzs [ZSMul α] (n : ℤ) (h : Rep j x a) :
    Rep j (n • x) (fun i => n • (a i)) := rep_map (fun x => n • x) h
instance [NPow α] : NPow (Hy α) := ⟨fun n => map (fun x => x ^ n)⟩
theorem pnp [NPow α] (n : ℕ) (h : Rep j x a) :
    Rep j (x ^ n) (fun i => (a i) ^ n) := rep_map (fun x => x ^ n) h
instance [ZPow α] : ZPow (Hy α) := ⟨fun n => map (fun x => x ^ n)⟩
theorem pzp [ZPow α] (n : ℤ) (h : Rep j x a) :
    Rep j (x ^ n) (fun i => (a i) ^ n) := rep_map (fun x => x ^ n) h

theorem pz [Zero α] (j : Stage) : Rep j (0 : Hy α) (fun _ => (0 : α)) := rep_std j 0
theorem po [One α] (j : Stage) : Rep j (1 : Hy α) (fun _ => (1 : α)) := rep_std j 1

@[simp] theorem std_inj {x y : α} : std x = std y ↔ x = y :=
  ((rep_std .first x).eq_iff (rep_std .first y)).trans eventually_const

theorem std_injective : Function.Injective (@std α) := fun _ _ => std_inj.mp

@[simp] theorem std_le [LE α] {x y : α} : std x ≤ std y ↔ x ≤ y :=
  (ple (rep_std .first x) (rep_std .first y)).trans eventually_const

@[simp] theorem std_lt [LT α] {x y : α} : std x < std y ↔ x < y :=
  (plt (rep_std .first x) (rep_std .first y)).trans eventually_const

instance [AddMonoid α] : AddMonoid (Hy α) :=
  { add_assoc := by
      intro x y z
      obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
      exact ((pa (pa hx hy) hz).eq_iff (pa hx (pa hy hz))).mpr (Eventually.of_forall fun _ => add_assoc _ _ _)
  , zero_add := by
      intro x
      obtain ⟨j,a,hx⟩ := exists_rep_hy x
      exact ((pa (pz j) hx).eq_iff (hx)).mpr (Eventually.of_forall fun _ => zero_add _)
  , add_zero := by
      intro x
      obtain ⟨j,a,hx⟩ := exists_rep_hy x
      exact ((pa hx (pz j)).eq_iff (hx)).mpr (Eventually.of_forall fun _ => add_zero _)
  , nsmul := NSMul.nsmul
  , nsmul_zero := by
      intro x
      obtain ⟨j,a,hx⟩ := exists_rep_hy x
      exact ((pns 0 hx).eq_iff (pz j)).mpr (Eventually.of_forall fun _ => AddMonoid.nsmul_zero _)
  , nsmul_succ := by
      intro n x
      obtain ⟨j,a,hx⟩ := exists_rep_hy x
      exact ((pns (n+1) hx).eq_iff (pa (pns n hx) hx)).mpr (Eventually.of_forall fun _ => AddMonoid.nsmul_succ n _) }

instance [AddCommMonoid α] : AddCommMonoid (Hy α) :=
  { add_comm := by
      intro x y
      obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
      exact ((pa hx hy).eq_iff (pa hy hx)).mpr (Eventually.of_forall fun _ => add_comm _ _) }

instance [AddGroup α] : AddGroup (Hy α) where
  sub := (· - ·)
  zsmul := ZSMul.zsmul
  sub_eq_add_neg := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((ps hx hy).eq_iff (pa hx (pn hy))).mpr (Eventually.of_forall fun _ => sub_eq_add_neg _ _)
  zsmul_zero' := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pzs 0 hx).eq_iff (pz j)).mpr (Eventually.of_forall fun _ => SubNegMonoid.zsmul_zero' _)
  zsmul_succ' := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pzs (↑(n+1 : ℕ)) hx).eq_iff (pa (pzs (↑n) hx) hx)).mpr (Eventually.of_forall fun _ => SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pzs (Int.negSucc n) hx).eq_iff (pn (pzs (↑(n+1 : ℕ)) hx))).mpr (Eventually.of_forall fun _ => SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pa (pn hx) hx).eq_iff (pz j)).mpr (Eventually.of_forall fun _ => AddGroup.neg_add_cancel _)

instance [AddCommGroup α] : AddCommGroup (Hy α) :=
  { add_comm := by
      intro x y
      obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
      exact ((pa hx hy).eq_iff (pa hy hx)).mpr (Eventually.of_forall fun _ => add_comm _ _) }

instance [Monoid α] : Monoid (Hy α) where
  mul_assoc := by
    intro x y z
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact ((pm (pm hx hy) hz).eq_iff (pm hx (pm hy hz))).mpr (Eventually.of_forall fun _ => mul_assoc _ _ _)
  one_mul := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pm (po j) hx).eq_iff (hx)).mpr (Eventually.of_forall fun _ => one_mul _)
  mul_one := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pm hx (po j)).eq_iff (hx)).mpr (Eventually.of_forall fun _ => mul_one _)
  npow := NPow.npow
  npow_zero := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pnp 0 hx).eq_iff (po j)).mpr (Eventually.of_forall fun _ => Monoid.npow_zero _)
  npow_succ := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pnp (n+1) hx).eq_iff (pm (pnp n hx) hx)).mpr (Eventually.of_forall fun _ => Monoid.npow_succ n _)

instance [CommMonoid α] : CommMonoid (Hy α) where
  mul_comm := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((pm hx hy).eq_iff (pm hy hx)).mpr (Eventually.of_forall fun _ => mul_comm _ _)

instance [AddMonoidWithOne α] : AddMonoidWithOne (Hy α) where
  natCast := Nat.cast
  natCast_zero := by
    exact ((rep_std .first ((↑(0:ℕ)):α)).eq_iff (pz .first)).mpr (Eventually.of_forall fun _ => AddMonoidWithOne.natCast_zero)
  natCast_succ := by
    intro n 
    exact ((rep_std .first ((↑(n+1:ℕ)):α)).eq_iff (pa (rep_std .first (↑n:α)) (po .first))).mpr (Eventually.of_forall fun _ => AddMonoidWithOne.natCast_succ n)

instance [AddGroupWithOne α] : AddGroupWithOne (Hy α) where
  intCast := Int.cast
  intCast_ofNat := by
    intro n 
    exact ((rep_std .first ((↑(n:ℤ)):α)).eq_iff (rep_std .first (↑n:α))).mpr (Eventually.of_forall fun _ => AddGroupWithOne.intCast_ofNat n)
  intCast_negSucc := by
    intro n 
    exact ((rep_std .first (↑(Int.negSucc n):α)).eq_iff (pn (rep_std .first (↑(n+1:ℕ):α)))).mpr (Eventually.of_forall fun _ => AddGroupWithOne.intCast_negSucc n)

instance [MonoidWithZero α] : MonoidWithZero (Hy α) where
  zero_mul := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pm (pz j) hx).eq_iff (pz j)).mpr (Eventually.of_forall fun _ => zero_mul _)
  mul_zero := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pm hx (pz j)).eq_iff (pz j)).mpr (Eventually.of_forall fun _ => mul_zero _)

instance [CommMonoidWithZero α] : CommMonoidWithZero (Hy α) where
  mul_comm := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((pm hx hy).eq_iff (pm hy hx)).mpr (Eventually.of_forall fun _ => mul_comm _ _)

instance [Semiring α] : Semiring (Hy α) where
  left_distrib := by
    intro x y z
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact ((pm hx (pa hy hz)).eq_iff (pa (pm hx hy) (pm hx hz))).mpr (Eventually.of_forall fun _ => Distrib.left_distrib _ _ _)
  right_distrib := by
    intro x y z
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact ((pm (pa hx hy) hz).eq_iff (pa (pm hx hz) (pm hy hz))).mpr (Eventually.of_forall fun _ => Distrib.right_distrib _ _ _)

instance [CommSemiring α] : CommSemiring (Hy α) where
  mul_comm := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((pm hx hy).eq_iff (pm hy hx)).mpr (Eventually.of_forall fun _ => mul_comm _ _)

instance [Ring α] : Ring (Hy α) :=
  { (inferInstance : Semiring (Hy α)), (inferInstance : AddGroupWithOne (Hy α)) with }

instance [CommRing α] : CommRing (Hy α) where
  mul_comm := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((pm hx hy).eq_iff (pm hy hx)).mpr (Eventually.of_forall fun _ => mul_comm _ _)

instance [DivInvMonoid α] : DivInvMonoid (Hy α) where
  div := (· / ·)
  div_eq_mul_inv := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((pd hx hy).eq_iff (pm hx (pii hy))).mpr (Eventually.of_forall fun _ => DivInvMonoid.div_eq_mul_inv _ _)
  zpow := ZPow.zpow
  zpow_zero' := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pzp 0 hx).eq_iff (po j)).mpr (Eventually.of_forall fun _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pzp (↑(n+1 : ℕ)) hx).eq_iff (pm (pzp (↑n) hx) hx)).mpr (Eventually.of_forall fun _ => DivInvMonoid.zpow_succ' n _)
  zpow_neg' := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pzp (Int.negSucc n) hx).eq_iff (pii (pzp (↑(n+1 : ℕ)) hx))).mpr (Eventually.of_forall fun _ => DivInvMonoid.zpow_neg' n _)

instance [Group α] : Group (Hy α) where
  inv_mul_cancel := by
    intro x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((pm (pii hx) hx).eq_iff (po j)).mpr (Eventually.of_forall fun _ => Group.inv_mul_cancel _)

instance [CommGroup α] : CommGroup (Hy α) where
  mul_comm := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact ((pm hx hy).eq_iff (pm hy hx)).mpr (Eventually.of_forall fun _ => mul_comm _ _)

instance [Nontrivial α] : Nontrivial (Hy α) where
  exists_pair_ne := by
    obtain ⟨a,b,h⟩ := exists_pair_ne α
    exact ⟨std a,std b,fun e => h (std_inj.mp e)⟩

instance [DivisionRing α] : DivisionRing (Hy α) where
  mul_inv_cancel := by
    intro x h
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    apply ((pm hx (pii hx)).eq_iff (po j)).mpr
    exact ((tr_not _ _ (hx.eq_iff (pz j))).mp h).mono fun _ => DivisionRing.mul_inv_cancel _
  inv_zero := by
    exact ((pii (pz .first)).eq_iff (pz .first)).mpr (Eventually.of_forall fun _ => DivisionRing.inv_zero)
  nnratCast := NNRat.cast
  ratCast := Rat.cast
  nnratCast_def := by
    intro n 
    exact ((rep_std .first (↑n:α)).eq_iff (pd (rep_std .first (↑n.num:α)) (rep_std .first (↑n.den:α)))).mpr (Eventually.of_forall fun _ => DivisionRing.nnratCast_def n)
  ratCast_def := by
    intro n 
    exact ((rep_std .first (↑n:α)).eq_iff (pd (rep_std .first (↑n.num:α)) (rep_std .first (↑n.den:α)))).mpr (Eventually.of_forall fun _ => DivisionRing.ratCast_def n)
  nnqsmul q x := map (fun y => q • y) x
  qsmul q x := map (fun y => q • y) x
  nnqsmul_def := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((rep_map (fun x => n • x) hx).eq_iff (pm (rep_std j (↑n:α)) hx)).mpr (Eventually.of_forall fun _ => DivisionRing.nnqsmul_def n _)
  qsmul_def := by
    intro n x
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact ((rep_map (fun x => n • x) hx).eq_iff (pm (rep_std j (↑n:α)) hx)).mpr (Eventually.of_forall fun _ => DivisionRing.qsmul_def n _)

instance [Field α] : Field (Hy α) :=
  { (inferInstance : DivisionRing (Hy α)), (inferInstance : CommRing (Hy α)) with }


instance [Preorder α] : Preorder (Hy α) where
  le_refl x := by
    obtain ⟨j,a,hx⟩ := exists_rep_hy x
    exact (ple hx hx).mpr (Eventually.of_forall fun _ => le_rfl)
  le_trans x y z h k := by
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact (ple hx hz).mpr (((ple hx hy).mp h).and ((ple hy hz).mp k) |>.mono fun _ e => e.1.trans e.2)
  lt := (· < ·)
  lt_iff_le_not_ge x y := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    apply (plt hx hy).trans
    apply Iff.trans _ (tr_and _ _ _ _ (ple hx hy) (tr_not _ _ (ple hy hx))).symm
    exact eventually_congr (Eventually.of_forall fun _ => lt_iff_le_not_ge)

instance [PartialOrder α] : PartialOrder (Hy α) where
  le_antisymm x y h k := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (hx.eq_iff hy).mpr (((ple hx hy).mp h).and ((ple hy hx).mp k) |>.mono fun _ e => le_antisymm e.1 e.2)

instance [LinearOrder α] : LinearOrder (Hy α) where
  le_total x y := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (tr_or _ _ _ _ (ple hx hy) (ple hy hx)).mpr (Eventually.of_forall fun _ => le_total _ _)
  min := Min.min
  max := Max.max
  toDecidableLE := fun _ _ => Classical.propDecidable _
  min_def x y := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    split
    · exact ((pmin hx hy).eq_iff hx).mpr (((ple hx hy).mp ‹x ≤ y›).mono fun _ => min_eq_left)
    · exact ((pmin hx hy).eq_iff hy).mpr (((tr_not _ _ (ple hx hy)).mp ‹¬x ≤ y›).mono
        fun _ h => min_eq_right (le_of_not_ge h))
  max_def x y := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    split
    · exact ((pmax hx hy).eq_iff hy).mpr (((ple hx hy).mp ‹x ≤ y›).mono fun _ => max_eq_right)
    · exact ((pmax hx hy).eq_iff hx).mpr (((tr_not _ _ (ple hx hy)).mp ‹¬x ≤ y›).mono
        fun _ h => max_eq_left (le_of_not_ge h))

instance [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] : IsOrderedAddMonoid (Hy α) :=
  { add_le_add_left := by
      intro x y h z
      obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
      exact (ple (pa hx hz) (pa hy hz)).mpr
        (((ple hx hy).mp h).mono fun _ hi => IsOrderedAddMonoid.add_le_add_left _ _ hi _) }

instance [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α] : IsOrderedCancelAddMonoid (Hy α) where
  le_of_add_le_add_left x y z h := by
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact (ple hy hz).mpr (((ple (pa hx hy) (pa hx hz)).mp h).mono
      fun _ => IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _)

instance [Zero α] [One α] [LE α] [ZeroLEOneClass α] : ZeroLEOneClass (Hy α) where
  zero_le_one := std_le.mpr zero_le_one

instance [Semiring α] [PartialOrder α] [IsStrictOrderedRing α] : IsStrictOrderedRing (Hy α) where
  mul_lt_mul_of_pos_left := by
    intro x h y z k
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact (plt (pm hx hy) (pm hx hz)).mpr ((((plt (pz j) hx).mp h).and ((plt hy hz).mp k)).mono
      fun _ e => mul_lt_mul_of_pos_left e.2 e.1)
  mul_lt_mul_of_pos_right := by
    intro x h y z k
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact (plt (pm hy hx) (pm hz hx)).mpr ((((plt (pz j) hx).mp h).and ((plt hy hz).mp k)).mono
      fun _ e => mul_lt_mul_of_pos_right e.2 e.1)

instance [Add α] [LE α] [ExistsAddOfLE α] : ExistsAddOfLE (Hy α) where
  exists_add_of_le := by
    intro x y h
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    apply (tr_ex (fixed α) _ (fun z => y = x + z) (fun i z => b i = a i + z) (rep_std j α)
      (fun z t v hv => (hy.reidx t).eq_iff (pa (hx.reidx t) hv))).mpr
    exact ((ple hx hy).mp h).mono fun _ => exists_add_of_le

instance [Add α] [LE α] [CanonicallyOrderedAdd α] : CanonicallyOrderedAdd (Hy α) where
  le_add_self x y := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (ple hx (pa hy hx)).mpr (Eventually.of_forall fun _ => CanonicallyOrderedAdd.le_add_self _ _)
  le_self_add x y := by
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (ple hx (pa hx hy)).mpr (Eventually.of_forall fun _ => CanonicallyOrderedAdd.le_self_add _ _)

instance [Add α] [LE α] [Sub α] [OrderedSub α] : OrderedSub (Hy α) where
  tsub_le_iff_right x y z := by
    obtain ⟨j,a,b,c,hx,hy,hz⟩ := reps3 x y z
    exact (ple (ps hx hy) hz).trans ((eventually_congr
      (Eventually.of_forall fun _ => OrderedSub.tsub_le_iff_right _ _ _)).trans (ple hx (pa hz hy)).symm)

instance [Mul α] [Zero α] [NoZeroDivisors α] : NoZeroDivisors (Hy α) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    apply (tr_or _ _ _ _ (hx.eq_iff (pz j)) (hy.eq_iff (pz j))).mpr
    exact (((pm hx hy).eq_iff (pz j)).mp h).mono fun _ => eq_zero_or_eq_zero_of_mul_eq_zero

theorem internal_abs [LinearOrder α] [AddGroup α] (x : Hy α) :
    |x| = Lift.map (fun a : α => |a|) x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact (pmax hx (pn hx)).unique (rep_map (fun a => |a|) hx)

theorem legal_abs [LinearOrder α] [AddGroup α] : Legal (abs : Hy α → _) := by
  have e : (abs : Hy α → _) = Lift.map (fun a : α => |a|) := funext internal_abs
  rw [e]
  exact fun _ => plot_fun fun _ _ _ h => plot_map _ h

theorem internal_dvd [Monoid α] (x y : Hy α) :
    (x ∣ y) = Truth (map₂ (· ∣ ·) x y) := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  apply propext
  exact (tr_ex (fixed α) _ (fun z => y = x * z) (fun i z => b i = a i * z) (rep_std j α)
      (fun z t v hv => (hy.reidx t).eq_iff (pm (hx.reidx t) hv))).trans
        (rep_truth (rep_map₂ (· ∣ ·) hx hy)).symm

instance {β : Type v} [Pow α β] : Pow (Hy α) (Hy β) := ⟨map₂ (· ^ ·)⟩

theorem ppow {n : Hy β} {N : Sample → β} [Pow α β] (hx : Rep j x a) (hn : Rep j n N) :
    Rep j (x^n) (fun i => a i ^ N i) := rep_map₂ (· ^ ·) hx hn
theorem std_strictMono [Preorder α] : StrictMono (@std α) := fun _ _ => std_lt.mpr

instance [AddMonoidWithOne α] [CharZero α] : CharZero (Hy α) where
  cast_injective := std_injective.comp (Nat.cast_injective (R:=α))

@[simp] theorem std_zero [Zero α] : std (0:α) = 0 := rfl
@[simp] theorem std_one [One α] : std (1:α) = 1 := rfl
@[simp] theorem std_natCast [NatCast α] (n : ℕ) : std (n:α) = n := rfl
@[simp] theorem std_intCast [IntCast α] (n : ℤ) : std (n:α) = n := rfl
@[simp] theorem std_ofNat [NatCast α] (n : ℕ) [n.AtLeastTwo] : std (ofNat(n):α) = ofNat(n) := rfl

theorem std_add [Add α] (x y : α) :
    std (x+y) = std x+std y := (rep_std .first _).unique (pa (rep_std .first x) (rep_std .first y))
theorem std_sub [Sub α] (x y : α) :
    std (x-y) = std x-std y := (rep_std .first _).unique (ps (rep_std .first x) (rep_std .first y))
theorem std_mul [Mul α] (x y : α) :
    std (x*y) = std x*std y := (rep_std .first _).unique (pm (rep_std .first x) (rep_std .first y))
theorem std_div [Div α] (x y : α) :
    std (x/y) = std x/std y := (rep_std .first _).unique (pd (rep_std .first x) (rep_std .first y))
theorem std_neg [Neg α] (x : α) :
    std (-x) = -std x := (rep_std .first _).unique (pn (rep_std .first x))
theorem std_inv [Inv α] (x : α) :
    std (x⁻¹) = (std x)⁻¹ := (rep_std .first _).unique (pii (rep_std .first x))
theorem std_pow [NPow α] (x : α) (n : ℕ) :
    std (x^n) = std x^n := (rep_std .first _).unique (pnp n (rep_std .first x))
theorem std_zpow [ZPow α] (x : α) (n : ℤ) :
    std (x^n) = std x^n := (rep_std .first _).unique (pzp n (rep_std .first x))
theorem std_abs [LinearOrder α] [AddGroup α] (x : α) :
    std (|x|) = |std x| := (rep_std .first _).unique (pmax (rep_std .first x) (pn (rep_std .first x)))

abbrev stdRingHom (α : Type u) [Semiring α] : α →+* Hy α where
  toFun := std
  map_zero' := rfl
  map_one' := rfl
  map_add' := std_add
  map_mul' := std_mul

@[simp] theorem stdRingHom_apply [Semiring α] (x : α) : stdRingHom _ x = std x := rfl

def hnatCast [NatCast α] (x : fixed Nat) : Hy α := Lift.map (fun n : Nat => (n:α)) x
instance [NatCast α] : CoeHTCT (fixed Nat) (Hy α) := ⟨hnatCast⟩
theorem phnat [NatCast α] {z : Hy Nat} {c : Sample → Nat} (h : Rep j z c) :
    Rep j (hnatCast z : Hy α) (fun i => (↑(c i):α)) := rep_map (fun n : Nat => (n:α)) h

def hintCast [IntCast α] (x : fixed Int) : Hy α := Lift.map (fun n : Int => (n:α)) x
instance [IntCast α] : CoeHTCT (fixed Int) (Hy α) := ⟨hintCast⟩
theorem phint [IntCast α] {z : Hy Int} {c : Sample → Int} (h : Rep j z c) :
    Rep j (hintCast z : Hy α) (fun i => (↑(c i):α)) := rep_map (fun n : Int => (n:α)) h

def hratCast [RatCast α] (x : fixed Rat) : Hy α := Lift.map (fun n : Rat => (n:α)) x
instance [RatCast α] : CoeHTCT (fixed Rat) (Hy α) := ⟨hratCast⟩
theorem phrat [RatCast α] {z : Hy Rat} {c : Sample → Rat} (h : Rep j z c) :
    Rep j (hratCast z : Hy α) (fun i => (↑(c i):α)) := rep_map (fun n : Rat => (n:α)) h


end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.NSA.Cast

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
section
variable {α : Type u}

@[simp] theorem hnatCast_id (x : (Hy Nat)) :
    (hnatCast x : (Hy Nat)) = x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact ((phnat (α := Nat) hx).eq_iff hx).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hnatCast_std [NatCast α] (x : ℕ) :
    (hnatCast (std x) : (Hy α)) = ↑x := (phnat (α := α) (rep_std .first x)).unique (rep_std .first (↑x:α))

variable [Semiring α]

abbrev hnatCastHom (α : Type u) [Semiring α] : (Hy Nat) →+* Hy α where
  toFun := hnatCast
  map_zero' := by
    exact ((phnat (α := α) (pz (α := Nat) .first)).eq_iff (pz .first)).mpr (Eventually.of_forall fun _ => by simp)
  map_one' := by
    exact ((phnat (α := α) (po (α := Nat) .first)).eq_iff (po .first)).mpr (Eventually.of_forall fun _ => by simp)
  map_add' := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (((phnat (α := α) (pa hx hy))).eq_iff (pa (phnat (α := α) hx) (phnat (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)
  map_mul' := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (((phnat (α := α) (pm hx hy))).eq_iff (pm (phnat (α := α) hx) (phnat (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hnatCastHom_apply (x : (Hy Nat)) : hnatCastHom α x = hnatCast x := rfl

@[simp] theorem hnatCast_zero :
    (hnatCast 0 : (Hy α)) = 0 :=
  map_zero (hnatCastHom α)

@[simp] theorem hnatCast_one :
    (hnatCast 1 : (Hy α)) = 1 :=
  map_one (hnatCastHom α)

@[simp] theorem hnatCast_natCast (n : ℕ) :
    (hnatCast ↑n : (Hy α)) = ↑n :=
  map_natCast (hnatCastHom α) _

@[simp] theorem hnatCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n)) : (Hy α)) = ofNat(n) :=
  map_ofNat (hnatCastHom α) _

theorem hnatCast_add (x y : (Hy Nat)) :
    (hnatCast (x+y) : (Hy α)) = (↑x : (Hy α)) + ↑y :=
  map_add (hnatCastHom α) _ _

theorem hnatCast_mul (x y : (Hy Nat)) :
    (hnatCast (x*y) : (Hy α)) = (↑x : (Hy α)) * ↑y :=
  map_mul (hnatCastHom α) _ _

theorem hnatCast_pow (x : (Hy Nat)) (n : ℕ) :
    (hnatCast (x^n) : (Hy α)) = (↑x : (Hy α))^n :=
  map_pow (hnatCastHom α) _ _

theorem hnatCast_hpow (x : (Hy Nat)) (n : (fixed Nat)) :
    (hnatCast (x^n) : (Hy α)) = (↑x : (Hy α))^n := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x n
  exact ((phnat (α := α) (ppow hx hy)).eq_iff (ppow (phnat (α := α) hx) hy)).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hnatCast_inj [CharZero α] {x y : (Hy Nat)} :
    (x : (Hy α)) = ↑y ↔ x = y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  exact ((phnat (α := α) hx).eq_iff (phnat (α := α) hy)).trans ((eventually_congr (Eventually.of_forall fun _ => Nat.cast_inj)).trans (hx.eq_iff hy).symm)

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem hnatCast_strictMono : StrictMono (hnatCast : (Hy Nat) → (Hy α)) := by
  intro x y
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  intro hh
  exact (plt (phnat (α := α) hx) (phnat (α := α) hy)).mpr (((plt hx hy).mp hh).mono fun _ => Nat.cast_lt.mpr)

@[simp] theorem hnatCast_le {x y : (Hy Nat)} :
    (x : (Hy α)) ≤ ↑y ↔ x ≤ y := hnatCast_strictMono.le_iff_le

@[simp] theorem hnatCast_lt {x y : (Hy Nat)} :
    (x : (Hy α)) < ↑y ↔ x < y := hnatCast_strictMono.lt_iff_lt

end

section
variable {α : Type u}

@[simp] theorem hintCast_id (x : (Hy Int)) :
    (hintCast x : (Hy Int)) = x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact ((phint (α := Int) hx).eq_iff hx).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hintCast_std [IntCast α] (x : ℤ) :
    (hintCast (std x) : (Hy α)) = ↑x := (phint (α := α) (rep_std .first x)).unique (rep_std .first (↑x:α))

variable [Ring α]

abbrev hintCastHom (α : Type u) [Ring α] : (Hy Int) →+* Hy α where
  toFun := hintCast
  map_zero' := by
    exact ((phint (α := α) (pz (α := Int) .first)).eq_iff (pz .first)).mpr (Eventually.of_forall fun _ => by simp)
  map_one' := by
    exact ((phint (α := α) (po (α := Int) .first)).eq_iff (po .first)).mpr (Eventually.of_forall fun _ => by simp)
  map_add' := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (((phint (α := α) (pa hx hy))).eq_iff (pa (phint (α := α) hx) (phint (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)
  map_mul' := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (((phint (α := α) (pm hx hy))).eq_iff (pm (phint (α := α) hx) (phint (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hintCastHom_apply (x : (Hy Int)) : hintCastHom α x = hintCast x := rfl

@[simp] theorem hintCast_zero :
    (hintCast 0 : (Hy α)) = 0 :=
  map_zero (hintCastHom α)

@[simp] theorem hintCast_one :
    (hintCast 1 : (Hy α)) = 1 :=
  map_one (hintCastHom α)

@[simp] theorem hintCast_natCast (n : ℕ) :
    (hintCast ↑n : (Hy α)) = ↑n :=
  map_natCast (hintCastHom α) _

@[simp] theorem hintCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n)) : (Hy α)) = ofNat(n) :=
  map_ofNat (hintCastHom α) _

@[simp] theorem hintCast_intCast (n : ℤ) :
    (hintCast ↑n : (Hy α)) = ↑n :=
  map_intCast (hintCastHom α) _

@[simp] theorem hintCast_hnatCast (x : (fixed Nat)) :
    (hintCast ↑x : (Hy α)) = ↑x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact ((phint (α := α) (phnat (α := Int) hx)).eq_iff (phnat (α := α) hx)).mpr (Eventually.of_forall fun _ => by simp)

theorem hintCast_add (x y : (Hy Int)) :
    (hintCast (x+y) : (Hy α)) = (↑x : (Hy α)) + ↑y :=
  map_add (hintCastHom α) _ _

theorem hintCast_mul (x y : (Hy Int)) :
    (hintCast (x*y) : (Hy α)) = (↑x : (Hy α)) * ↑y :=
  map_mul (hintCastHom α) _ _

theorem hintCast_sub (x y : (Hy Int)) :
    (hintCast (x-y) : (Hy α)) = (↑x : (Hy α)) - ↑y :=
  map_sub (hintCastHom α) _ _

@[simp] theorem hintCast_neg (x : (Hy Int)) :
    (hintCast (-x) : (Hy α)) = -(↑x : (Hy α)) :=
  map_neg (hintCastHom α) _

theorem hintCast_pow (x : (Hy Int)) (n : ℕ) :
    (hintCast (x^n) : (Hy α)) = (↑x : (Hy α))^n :=
  map_pow (hintCastHom α) _ _

theorem hintCast_hpow (x : (Hy Int)) (n : (fixed Nat)) :
    (hintCast (x^n) : (Hy α)) = (↑x : (Hy α))^n := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x n
  exact ((phint (α := α) (ppow hx hy)).eq_iff (ppow (phint (α := α) hx) hy)).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hintCast_inj [CharZero α] {x y : (Hy Int)} :
    (x : (Hy α)) = ↑y ↔ x = y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  exact ((phint (α := α) hx).eq_iff (phint (α := α) hy)).trans ((eventually_congr (Eventually.of_forall fun _ => Int.cast_inj)).trans (hx.eq_iff hy).symm)

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem hintCast_strictMono : StrictMono (hintCast : (Hy Int) → (Hy α)) := by
  intro x y
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  intro hh
  exact (plt (phint (α := α) hx) (phint (α := α) hy)).mpr (((plt hx hy).mp hh).mono fun _ => Int.cast_lt.mpr)

@[simp] theorem hintCast_le {x y : (Hy Int)} :
    (x : (Hy α)) ≤ ↑y ↔ x ≤ y := hintCast_strictMono.le_iff_le

@[simp] theorem hintCast_lt {x y : (Hy Int)} :
    (x : (Hy α)) < ↑y ↔ x < y := hintCast_strictMono.lt_iff_lt

end

section
variable {α : Type u}

@[simp] theorem hratCast_id (x : (Hy Rat)) :
    (hratCast x : (Hy Rat)) = x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact ((phrat (α := Rat) hx).eq_iff hx).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hratCast_std [RatCast α] (x : ℚ) :
    (hratCast (std x) : (Hy α)) = ↑x := (phrat (α := α) (rep_std .first x)).unique (rep_std .first (↑x:α))

variable [Field α] [CharZero α]

abbrev hratCastHom (α : Type u) [Field α] [CharZero α] : (Hy Rat) →+* Hy α where
  toFun := hratCast
  map_zero' := by
    exact ((phrat (α := α) (pz (α := Rat) .first)).eq_iff (pz .first)).mpr (Eventually.of_forall fun _ => by simp)
  map_one' := by
    exact ((phrat (α := α) (po (α := Rat) .first)).eq_iff (po .first)).mpr (Eventually.of_forall fun _ => by simp)
  map_add' := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (((phrat (α := α) (pa hx hy))).eq_iff (pa (phrat (α := α) hx) (phrat (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)
  map_mul' := by
    intro x y
    obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
    exact (((phrat (α := α) (pm hx hy))).eq_iff (pm (phrat (α := α) hx) (phrat (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hratCastHom_apply (x : (Hy Rat)) : hratCastHom α x = hratCast x := rfl

@[simp] theorem hratCast_zero :
    (hratCast 0 : (Hy α)) = 0 :=
  map_zero (hratCastHom α)

@[simp] theorem hratCast_one :
    (hratCast 1 : (Hy α)) = 1 :=
  map_one (hratCastHom α)

@[simp] theorem hratCast_natCast (n : ℕ) :
    (hratCast ↑n : (Hy α)) = ↑n :=
  map_natCast (hratCastHom α) _

@[simp] theorem hratCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hratCast (ofNat(n)) : (Hy α)) = ofNat(n) :=
  map_ofNat (hratCastHom α) _

@[simp] theorem hratCast_intCast (n : ℤ) :
    (hratCast ↑n : (Hy α)) = ↑n :=
  map_intCast (hratCastHom α) _

omit [CharZero α] in
@[simp] theorem hratCast_hnatCast (x : (fixed Nat)) :
    (hratCast ↑x : (Hy α)) = ↑x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact ((phrat (α := α) (phnat (α := Rat) hx)).eq_iff (phnat (α := α) hx)).mpr (Eventually.of_forall fun _ => by simp)

omit [CharZero α] in
@[simp] theorem hratCast_hintCast (x : (fixed Int)) :
    (hratCast ↑x : (Hy α)) = ↑x := by
  obtain ⟨j,a,hx⟩ := exists_rep_hy x
  exact ((phrat (α := α) (phint (α := Rat) hx)).eq_iff (phint (α := α) hx)).mpr (Eventually.of_forall fun _ => by simp)

theorem hratCast_add (x y : (Hy Rat)) :
    (hratCast (x+y) : (Hy α)) = (↑x : (Hy α)) + ↑y :=
  map_add (hratCastHom α) _ _

theorem hratCast_mul (x y : (Hy Rat)) :
    (hratCast (x*y) : (Hy α)) = (↑x : (Hy α)) * ↑y :=
  map_mul (hratCastHom α) _ _

theorem hratCast_sub (x y : (Hy Rat)) :
    (hratCast (x-y) : (Hy α)) = (↑x : (Hy α)) - ↑y :=
  map_sub (hratCastHom α) _ _

theorem hratCast_div (x y : (Hy Rat)) :
    (hratCast (x/y) : (Hy α)) = (↑x : (Hy α)) / ↑y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  exact ((phrat (α := α) (pd hx hy)).eq_iff (pd (phrat (α := α) hx) (phrat (α := α) hy))).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hratCast_neg (x : (Hy Rat)) :
    (hratCast (-x) : (Hy α)) = -(↑x : (Hy α)) :=
  map_neg (hratCastHom α) _

theorem hratCast_pow (x : (Hy Rat)) (n : ℕ) :
    (hratCast (x^n) : (Hy α)) = (↑x : (Hy α))^n :=
  map_pow (hratCastHom α) _ _

theorem hratCast_hpow (x : (Hy Rat)) (n : (fixed Nat)) :
    (hratCast (x^n) : (Hy α)) = (↑x : (Hy α))^n := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x n
  exact ((phrat (α := α) (ppow hx hy)).eq_iff (ppow (phrat (α := α) hx) hy)).mpr (Eventually.of_forall fun _ => by simp)

@[simp] theorem hratCast_inj {x y : (Hy Rat)} :
    (x : (Hy α)) = ↑y ↔ x = y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  exact ((phrat (α := α) hx).eq_iff (phrat (α := α) hy)).trans ((eventually_congr (Eventually.of_forall fun _ => Rat.cast_inj)).trans (hx.eq_iff hy).symm)

variable [LinearOrder α] [IsStrictOrderedRing α]

omit [CharZero α]
theorem hratCast_strictMono : StrictMono (hratCast : (Hy Rat) → (Hy α)) := by
  intro x y
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  intro hh
  exact (plt (phrat (α := α) hx) (phrat (α := α) hy)).mpr (((plt hx hy).mp hh).mono fun _ => Rat.cast_lt.mpr)

@[simp] theorem hratCast_le {x y : (Hy Rat)} :
    (x : (Hy α)) ≤ ↑y ↔ x ≤ y := hratCast_strictMono.le_iff_le

@[simp] theorem hratCast_lt {x y : (Hy Rat)} :
    (x : (Hy α)) < ↑y ↔ x < y := hratCast_strictMono.lt_iff_lt

end

theorem hnat_lt {x y : fixed Nat} : x < y ↔ x + 1 ≤ y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  exact (plt hx hy).trans ((eventually_congr (Eventually.of_forall fun _ => Nat.lt_iff_add_one_le)).trans
    (ple (pa hx (po j)) hy).symm)

theorem hint_lt {x y : fixed Int} : x < y ↔ x + 1 ≤ y := by
  obtain ⟨j,a,b,hx,hy⟩ := pair_rep_hy x y
  exact (plt hx hy).trans ((eventually_congr (Eventually.of_forall fun _ => Int.lt_iff_add_one_le)).trans
    (ple (pa hx (po j)) hy).symm)

theorem hnat_std {m : fixed Nat} {n : ℕ} (h : m ≤ n) : ∃ k : ℕ, m = ↑k := by
  induction n with
  | zero =>
    obtain ⟨j,a,hx⟩ := exists_rep_hy m
    exact ⟨0,(hx.eq_iff (pz j)).mpr (((ple hx (pz j)).mp h).mono fun _ => Nat.eq_zero_of_le_zero)⟩
  | succ n ih =>
    rcases h.eq_or_lt with e|l
    · exact ⟨_,e⟩
    · apply ih
      obtain ⟨j,a,hx⟩ := exists_rep_hy m
      exact (ple hx (rep_std j n)).mpr (((plt hx (rep_std j (n+1))).mp l).mono fun _ => Nat.le_of_lt_succ)

theorem std_lt_idx (n : ℕ) : std n < idx := by
  exact (plt (rep_std .first n) (rep_germ .first Sample.idx)).mpr (ShelfModel.idx_ge (fun _ => n+1))

end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.NSA.Real
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

set_option maxHeartbeats 1500000 in
def hsqrt (x : (fixed Real)) : (fixed Real) := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => √(ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℝ) (by
                               (
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => √ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                exact Transfer.doneClose _ _ q8))

set_option maxHeartbeats 1500000 in
def hfloor (x : (fixed Real)) : (fixed Int) := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊(ρ.2)⌋) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℤ) (by
                                (
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) _ (fixed ℤ) _ q4 (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                 exact Transfer.doneClose _ _ q8))
set_option maxHeartbeats 1500000 in
def hceil (x : (fixed Real)) : (fixed Int) := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌈(ρ.2)⌉) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℤ) (by
                               (
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ⌈ρ.2⌉) _ (fixed ℤ) _ q4 (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                exact Transfer.doneClose _ _ q8))
set_option maxHeartbeats 1500000 in
def hnfloor (x : (fixed Real)) : (fixed Nat) := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fun ρ => ⌊(ρ.2)⌋₊) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℕ) (by
                                 (
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌊ρ.2⌋₊) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                  exact Transfer.doneClose _ _ q8))
set_option maxHeartbeats 1500000 in
def hnceil (x : (fixed Real)) : (fixed Nat) := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fun ρ => ⌈(ρ.2)⌉₊) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℕ) (by
                                (
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈ρ.2⌉₊) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                 exact Transfer.doneClose _ _ q8))

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Saturation

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w

theorem extend_fixed {α : Type u} (x : ℕ → Hy α) :
    ∃ f : Arr (fixed ℕ) (fixed α), ∀ n, f (std n) = x n := by
  obtain ⟨j,hj⟩ := Stage.sequence_bound (fun n => support (germEquiv _ (x n)))
  choose a ha using (fun n => support_le (hj n))
  have h := rep_arr (rep_std j ℕ) (rep_std j α)
  obtain ⟨f,hf⟩ := h.exists_represented (fun i n => a n i)
  refine ⟨f, fun n => ?_⟩
  exact (rep_ieval (rep_std j ℕ) (rep_std j α) hf (rep_std j n)).unique (rep_hy.mpr (ha n).symm)

theorem extend_seq {I : Obj.{u}} (x : ℕ → I) :
    ∃ f : Arr (fixed ℕ) I, ∀ n, f (std n) = x n := by
  classical
  obtain ⟨g,hg⟩ := extend_fixed fun n => ibox (x n)
  obtain ⟨j,a,ha⟩ := exists_rep_hy I
  obtain ⟨r,G,hG⟩ := (rep_arr (rep_std j ℕ) (rep_std j GermKit.D.{u})).exists_rep g
  obtain ⟨s,d,hd⟩ := (ha.reidx r).exists_rep (x 0)
  have hi := (ha.reidx r).reidx s
  let F (k : Sample) (n : ℕ) : a (r (s k)) :=
    if e : (G (s k) n).type = a (r (s k)) then cast e (G (s k) n).val else d k
  obtain ⟨f,hf⟩ := (rep_arr (rep_std s.stage ℕ) hi).exists_represented F
  refine ⟨f,fun n => ?_⟩
  obtain ⟨t,X,hX⟩ := hi.exists_rep (x n)
  have H := rep_ieval (rep_std t.stage ℕ) (rep_std t.stage GermKit.D.{u})
    ((hG.reidx s).reidx t) (rep_std t.stage n)
  apply ((rep_ieval (rep_std t.stage ℕ) (hi.reidx t) (hf.reidx t) (rep_std t.stage n)).eq_iff hX).mpr
  filter_upwards [(H.eq_iff (rep_ibox (hi.reidx t) hX)).mp (hg n)] with k e
  change G (s (t k)) n = GermKit.D.mk _ (X k) at e
  change F (t k) n = X k
  unfold F
  rw [e,dite_eq_left rfl]
  rfl

theorem idx_large (n : ℕ) : std n ≤ idx := (std_lt_idx n).le

theorem horizonN_gt (n : ℕ) : std n < horizonN := by
  apply (std_lt_idx n).trans_le
  have hi : Rep .first idx Sample.idx := rep_germ _ _
  have hd : Rep .first horizonN (fun i => max i.idx (horizonCount i.idx)) :=
    rep_read _ (fun _ : (_ : PUnit.{1}) × ℕ => ℕ) (fun ρ => max ρ.2 (horizonCount ρ.2)) _
      (fixed ℕ) _ _ (models_push _ (fun _ => ℕ) (fixed ℕ) _ idx _ _ models_empty hi)
  exact (ple hi hd).mpr (Eventually.of_forall fun _ => le_max_left ..)

instance : Testable (HFin horizonN) := by
  refine ⟨inferInstance,1,?_⟩
  rw [hcard_hFin]
  obtain ⟨j,d,hd⟩ := exists_rep_hy horizonN
  exact (rep_under hd hd 1).mpr (Eventually.of_forall fun _ => by simp)

private theorem idx_std (n : ℕ) : ∃ i : HFin horizonN, hval i = std n := by
  obtain ⟨j,d,hd⟩ := exists_rep_hy horizonN
  obtain ⟨r,_,hr⟩ := reindex_of_eventually ((plt (rep_std j n) hd).mp (horizonN_gt n))
  obtain ⟨i,hi⟩ := (rep_hfin (hd.reidx r)).exists_represented (fun k => ⟨n,hr k⟩)
  exact ⟨i,(rep_hval (hd.reidx r) hi).unique (rep_std r.stage n)⟩

theorem overspill {p : (fixed Nat) → Prop} (hp : Legal p) (h : ∀ n, p (std n)) :
    ∃ k, p k ∧ ∀ n, std n ≤ k := by
  obtain ⟨P,e⟩ := (show Legal (fun i : HFin horizonN => p (hval i)) by exact fun I => plot_fun fun J r x a => Plot.app (hp J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›))).predicate
  have b n : ∃ i, i ∈ P ∧ hval i = std n := by
    obtain ⟨i,a⟩ := idx_std n
    exact ⟨i,(e _).mp (show p (hval i) from a.symm ▸ h n),a⟩
  obtain ⟨i,hi,m⟩ : ∃ i, i ∈ P ∧ ∀ j, j ∈ P → hval j ≤ hval i := by

    obtain ⟨k,hk,_⟩ := b 0
    obtain ⟨t,d,hd⟩ := exists_rep_hy horizonN
    obtain ⟨r,U,hu⟩ := (rep_arr (rep_hfin hd) (rep_std t Prop)).exists_rep P
    obtain ⟨s,K,hK⟩ := (rep_hfin (hd.reidx r)).exists_rep k
    have hd' := (hd.reidx r).reidx s
    have H := (rep_truth (rep_ieval (rep_hfin hd') (rep_std s.stage Prop) (hu.reidx s) hK)).mp hk
    obtain ⟨q,_,hQ⟩ := reindex_of_eventually H
    have mx (j : Sample) : ∃ i, U (s (q j)) i ∧
        ∀ y, U (s (q j)) y → y.val ≤ i.val := by
      have : Nonempty (Subtype (U (s (q j)))) := ⟨K (q j),hQ j⟩
      obtain ⟨i,h⟩ := Finite.exists_max (fun i : Subtype (U (s (q j))) => i.val.val)
      exact ⟨i,i.property,fun j hj => h ⟨j,hj⟩⟩
    choose X hX hm using mx
    have hd'' := hd'.reidx q
    have hU := (hu.reidx s).reidx q
    obtain ⟨i,hi⟩ := (rep_hfin hd'').exists_represented X
    refine ⟨i,(rep_truth (rep_ieval (rep_hfin hd'') (rep_std q.stage Prop) hU hi)).mpr
      (Eventually.of_forall hX),fun j hj => ?_⟩
    obtain ⟨l,Y,hy⟩ := (rep_hfin hd'').exists_rep j
    have hd3 := hd''.reidx l
    apply (ple (rep_hval hd3 hy) (rep_hval hd3 (hi.reidx l))).mpr
    exact ((rep_truth (rep_ieval (rep_hfin hd3) (rep_std l.stage Prop) (hU.reidx l) hy)).mp hj).mono
      fun k => hm (l k) (Y k)
  refine ⟨hval i,(e _).mpr hi, fun n => ?_⟩
  obtain ⟨j,hj,a⟩ := b n
  exact a ▸ m j hj

theorem initial_std {n : ℕ} {k : fixed ℕ} (h : k ≤ std n) :
    ∃ m ≤ n, k = std m := by
  obtain ⟨m,e⟩ := hnat_std (n := n) h
  have em : k = std m := e
  exact ⟨m,std_le.mp (em ▸ h),em⟩


def upto {I : Obj.{u}} (p : Arr (fixed ℕ) (IPred I)) (n : Hy ℕ) : Prop :=
  readProp ((_ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ℕ → ρ.2 → Prop))) × (ℕ)) (fun ρ => ∃ x, ∀ m ≤ ρ.2, ρ.1.2 m x) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ℕ → ρ.2 → Prop)) (fun _ => ℕ) (fixed ℕ) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ℕ → ρ.2 → Prop) (Arr (fixed ℕ) (IPred I)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) p) n)

set_option maxHeartbeats 1500000 in
theorem rep_upto {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {p : Arr (fixed ℕ) (IPred I)} {ap : (i : Sample) → ℕ → (aI i) → Prop} (hp : Rep j p ap)
    {n : Hy ℕ} {an : (i : Sample) → ℕ} (hn : Rep j n an) :
    Tr j (upto p n) (fun i => ∃ x, ∀ m ≤ (an i), (ap i) m x) :=
  tr_readProp ((_ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ℕ → ρ.2 → Prop))) × (ℕ)) (fun ρ => ∃ x, ∀ m ≤ ρ.2, ρ.1.2 m x) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ℕ → ρ.2 → Prop)) (fun _ => ℕ) (fixed ℕ) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ℕ → ρ.2 → Prop) (Arr (fixed ℕ) (IPred I)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) p) n) _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ℕ → ρ.2 → Prop)) (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ℕ → ρ.2 → Prop) (Arr (fixed ℕ) (IPred I)) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_empty (j := j)) hI) hp) hn)

theorem upto_iff {I : Obj.{u}} (p : Arr (fixed ℕ) (IPred I)) (n : Hy ℕ) :
    upto p n ↔ ∃ x, ∀ m ≤ n, x ∈ p m := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy I n
  obtain ⟨r,F,hF⟩ := (rep_arr (rep_std j ℕ) (rep_arr ha (rep_std j Prop))).exists_rep p
  have hi := ha.reidx r
  have hn := hb.reidx r
  apply (rep_upto hi hF hn).trans
  symm
  apply tr_ex _ _ _ _ hi
  intro x s y hy
  apply tr_all _ _ _ _ (rep_std s.stage ℕ)
  intro m t M hM
  apply tr_imp _ _ _ _ (ple hM ((hn.reidx s).reidx t))
  intro _ q _
  have h := ((hi.reidx s).reidx t).reidx q
  exact rep_truth (rep_ieval h (rep_std q.stage Prop)
    (rep_ieval (rep_std q.stage ℕ) (rep_arr h (rep_std q.stage Prop))
      (((hF.reidx s).reidx t).reidx q) (hM.reidx q)) ((hy.reidx t).reidx q))

theorem saturation_ipred {I : Obj.{u}} (P : ℕ → IPred I)
    (h : ∀ n, ∃ x, ∀ m ≤ n, x ∈ P m) :
    ∃ x, ∀ m, x ∈ P m := by
  obtain ⟨p,e⟩ := extend_seq P
  have hq : Legal (upto p) := by
    exact fun _ => plot_fun fun J r x a =>
      plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ℕ → ρ.2 → Prop)) × ℕ)
        (fun ρ => ∃ x, ∀ m ≤ ρ.2, ρ.1.2 m x)
        (plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ℕ → ρ.2 → Prop)) (fun _ => ℕ)
          (legal_auto (push ((_ : PUnit.{1}) × Type u) (fun ρ => ℕ → ρ.2 → Prop)
            (Arr (fixed ℕ) (IPred I)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty I) p) J) a)
  have h₁ (n) : upto p (std n) := by
    obtain ⟨x,hx⟩ := h n
    refine (upto_iff _ _).mpr ⟨x,fun m hm => ?_⟩
    obtain ⟨m,hm',rfl⟩ := initial_std hm
    rw [e]; exact hx _ hm'
  obtain ⟨k,H,hk⟩ := overspill hq h₁
  obtain ⟨x,hx⟩ := (upto_iff _ _).mp H
  exact ⟨x,fun m => e m ▸ hx _ (hk m)⟩

private theorem sat_small {I : Obj} [Testable I]
    (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) :
    ∃ x, ∀ m, P m x := by
  simpa only [mem_ppred (hp _)] using saturation_ipred (fun m => ppred (P m))
    (by simpa only [mem_ppred (hp _)])

set_option maxHeartbeats 1500000 in
theorem saturation {I : Obj}
    (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) :
    ∃ x, ∀ m, P m x := by
  choose a ha using h
  obtain ⟨f,hf⟩ := extend_seq a
  obtain ⟨i,hi⟩ := sat_small (fun n (i : HFin horizonN) => P n (f (hval i)))
    (fun n => by exact fun I_1 => plot_fun fun J r x a => Plot.app (hp n J) (Plot.app (legal_ieval_const f J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›)))) (fun n => by
      obtain ⟨i,e⟩ := idx_std n
      exact ⟨i,fun m hm => by rw [e,hf]; exact ha n m hm⟩)
  exact ⟨_,hi⟩


end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.Trop.Basic and certificate comparisons
namespace OAI_S2Pin.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Growth (scale scale_pos two_le_scale)
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z w g g' : K}

namespace Grow

omit [IsStrictOrderedRing K] in
theorem of_abs_le (h : |x| ≤ |y|) : OAI.NumberTheory.RankCircuits.Growth.Grow g x y := ⟨0, by simpa using h⟩

omit [IsStrictOrderedRing K] in
theorem refl (x : K) : OAI.NumberTheory.RankCircuits.Growth.Grow g x x := of_abs_le le_rfl

omit [IsStrictOrderedRing K] in
theorem rfl : OAI.NumberTheory.RankCircuits.Growth.Grow g x x := refl x

theorem trans (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x y) (h' : OAI.NumberTheory.RankCircuits.Growth.Grow g y z) : OAI.NumberTheory.RankCircuits.Growth.Grow g x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, hm.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)

theorem zero (y : K) : OAI.NumberTheory.RankCircuits.Growth.Grow g 0 y := of_abs_le <| by simp

theorem eq_zero (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x 0) : x = 0 := by
  obtain ⟨_, h⟩ := h; simpa using h

theorem nonzero (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro e; subst y; exact hx h.eq_zero

theorem mul (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x y) (h' : OAI.NumberTheory.RankCircuits.Growth.Grow g z w) : OAI.NumberTheory.RankCircuits.Growth.Grow g (x*z) (y*w) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [abs_mul, abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hm hn (abs_nonneg z) ((abs_nonneg x).trans hm)

theorem pow (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x y) (n : ℕ) : OAI.NumberTheory.RankCircuits.Growth.Grow g (x^n) (y^n) := by
  induction n with
  | zero => simpa using (refl (g := g) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h


theorem scale_self (g : K) : OAI.NumberTheory.RankCircuits.Growth.Grow g (scale g) 1 :=
  ⟨1, by rw [abs_of_pos (scale_pos g), pow_one, abs_one, mul_one]; exact le_refl _⟩

theorem mono_scale (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x y) (hs : OAI.NumberTheory.RankCircuits.Growth.Grow g' (scale g) 1) : OAI.NumberTheory.RankCircuits.Growth.Grow g' x y := by
  obtain ⟨n, hn⟩ := h
  have : |x| ≤ |scale g ^ n * y| := by
    rwa [abs_mul, abs_of_pos (pow_pos (scale_pos g) n)]
  exact (of_abs_le this).trans (by simpa using (hs.pow n).mul (refl y))

theorem weaken (h : OAI.NumberTheory.RankCircuits.Growth.Grow 2 x y) : OAI.NumberTheory.RankCircuits.Growth.Grow g x y :=
  h.mono_scale (by
    have : |scale 2| ≤ |scale g| := by
      rw [abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)]
      simp [scale]
    exact (of_abs_le this).trans (scale_self g))

theorem add_of_abs_le (h : |x| ≤ |y|) : OAI.NumberTheory.RankCircuits.Growth.Grow g (x+y) y := by
  refine ⟨1, ?_⟩; rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)

theorem add (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x z) (h' : OAI.NumberTheory.RankCircuits.Growth.Grow g y z) : OAI.NumberTheory.RankCircuits.Growth.Grow g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (add_of_abs_le e).trans h'
  · rw [add_comm]; exact (add_of_abs_le e).trans h

theorem nsmul (x : K) (n : ℕ) : OAI.NumberTheory.RankCircuits.Growth.Grow g (n • x) x := by
  induction n with
  | zero => simpa using (zero (g := g) x)
  | succ n ih => simpa only [succ_nsmul] using ih.add rfl

end Grow

omit [IsStrictOrderedRing K] in
theorem Much.abs_lt (h : Much g x y) : |x| < |y| := lt_of_not_ge fun e => h (.of_abs_le e)

omit [IsStrictOrderedRing K] in
theorem Much.grow (h : Much g x y) : OAI.NumberTheory.RankCircuits.Growth.Grow g x y := .of_abs_le (Much.abs_lt h).le

theorem Much.nonzero (h : Much g x y) : y ≠ 0 := fun e => h (e ▸ Grow.zero x)

theorem Grow.trans_much (h : OAI.NumberTheory.RankCircuits.Growth.Grow g x y) (h' : Much g y z) : Much g x z :=
  fun e => h' (e.trans h)

theorem Much.trans_grow (h : Much g x y) (h' : OAI.NumberTheory.RankCircuits.Growth.Grow g y z) : Much g x z :=
  fun e => h (h'.trans e)

theorem Much.trans (h : Much g x y) (h' : Much g y z) : Much g x z := Much.trans_grow h (Much.grow h')

theorem Much.add (h : Much g x z) (h' : Much g y z) : Much g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (Grow.add_of_abs_le e).trans_much h'
  · rw [add_comm]; exact (Grow.add_of_abs_le e).trans_much h

end OAI_S2Pin.NumberTheory.RankCircuits.Growth

namespace OAI_S2Pin.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Tropic
variable (k : Kit)

def Cmp (g x y : k.K) : Prop := Growth.Grow g x y
def Promo (minus : Bool) (t x : k.K) : Prop := (Growth.Grow 2 t x) ∧ ¬ Good k true minus x

namespace Lin
open OAI.NumberTheory.RankCircuits.Tropic.Lin
variable (b : Basis k) (signed : Bool) (t : k.K) (minus : Bool)
def Ok (x : k.K) : Prop := Good k signed false x ∨ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 x t
theorem ofSmall (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Cmp k 2 t x) :
    NN k b signed t (cond minus c.swap c) :=
  OAI.NumberTheory.RankCircuits.Tropic.Lin.ofSmall k b signed t minus x c h hx
end Lin

namespace Mag
open OAI.NumberTheory.RankCircuits.Tropic.Mag OAI.NumberTheory.RankCircuits.Growth
def Mark (G g : k.K) : Prop := Grow G (scale g) 1
def LB (b : Basis k) (G : k.K) (c : Pack) : Prop := ∃ x : k.K, Val k b c x ∧ Grow G 1 x
end Mag
end OAI_S2Pin.NumberTheory.RankCircuits.Tropic

-- OAI.NumberTheory.RankCircuits.NSA.Select
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

set_option maxHeartbeats 1500000 in
theorem select2 {I : Obj.{u}} [Testable I] {J : I → Obj.{v}}
    [∀ i, Testable (J i)] {α : ∀ i, J i → Type w} {S : Space} [∀ i j, Law (α i j) S]
    (hJ : Legal J) (P : ∀ i j, α i j → Prop)
    (select : ∀ (K : Obj.{max u v}) [Testable K] (i : K → I), Legal i →
      ∀ j : ∀ k, J (i k), Legal j →
      ∃ z : ∀ k, α (i k) (j k), Legal z ∧ ∀ k, P (i k) (j k) (z k)) :
    ∃ t : ∀ i j, α i j, Legal t ∧ ∀ i j, P i j (t i j) := by
  obtain ⟨J,rfl⟩ := hJ.internal
  obtain ⟨z,hz,h⟩ := select (ISigma J) ISigma.fst (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst)
                                                        (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v)
    ((Arr I (fixed (Type v)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›)) ISigma.snd
    (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) ((Arr I (fixed (Type v)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
    (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))
  let Goal (r : ∀ i : I, ieval J i → Σ j, Obj.El (ieval J j)) :=
    ∃ t : ∀ i j, α (r i j).1 (r i j).2,
      Legal t ∧ ∀ i j, P (r i j).1 (r i j).2 (t i j)
  let r (i : I) (j : ieval J i) : Σ i, Obj.El (ieval J i) :=
    ⟨ISigma.fst (ISigma.mk i j), ISigma.snd (ISigma.mk i j)⟩
  have g : Goal r := ⟨fun i j => z (ISigma.mk i j),by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (hz J_2) (Transfer.Prog.plot_read
                                                        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.plot_push
                                                        ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2)
                                                        (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) ((Arr I (fixed (Type v)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                        (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)),fun _ _ => h _⟩
  have e : r = fun i j => ⟨i,j⟩ := by
    funext i j
    exact ISigma.mk_inj (ISigma.eta _)
  rw [e] at g
  exact g

end OAI.NumberTheory.RankCircuits.NSA
end
end

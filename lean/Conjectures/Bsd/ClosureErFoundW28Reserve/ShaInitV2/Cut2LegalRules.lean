import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1InternalLaw

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.{LegalRules,Present},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v w

instance instLawObj : Law Obj.{u} (internalSpace Dyn.{u+1}) :=
  inferInstanceAs (Law (Hy (Type u)) _)

theorem germEquiv_ibox {A : Obj.{u}} (x : A) :
    germEquiv _ (ibox x) = payload x := (germEquiv _).apply_symm_apply _

namespace Lift

variable {α : Type u} {β : Type v} {γ : Type w}

def map (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv _).symm (G.map f (germEquiv _ x))

def map₂ (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv _).symm (G.map₂ f (germEquiv _ x) (germEquiv _ y))



theorem rep_map {j : Stage} (f : α → β) {x : Hy α} {v : Sample → α}
    (h : Rep j x v) : Rep j (map f x) (fun k => f (v k)) := by
  rw [rep_hy, map, Equiv.apply_symm_apply, rep_hy.mp h]
  rfl

theorem rep_map₂ {j : Stage} (f : α → β → γ) {x : Hy α} {y : Hy β}
    {v : Sample → α} {w : Sample → β} (h : Rep j x v) (k : Rep j y w) :
    Rep j (map₂ f x y) (fun i => f (v i) (w i)) := by
  rw [rep_hy, map₂, Equiv.apply_symm_apply, rep_hy.mp h, rep_hy.mp k]
  rfl

theorem plot_map (f : α → β) {I : Probe} {x : I → Hy α} (hx : Plot x) :
    Plot (fun i => map f (x i)) := by
  apply (plot_internalU _).mpr
  refine InternalMap.comp (f := map f) ?_ hx.internalU
  exact InternalMap.of_rep (rep_std .first α) (rep_std .first β) (fun _ => f)
    (fun _ _ _ h => rep_map f h)

theorem plot_map₂ (f : α → β → γ) {I : Probe} {x : I → Hy α} {y : I → Hy β}
    (hx : Plot x) (hy : Plot y) : Plot (fun i => map₂ f (x i) (y i)) := by
  obtain ⟨a,rfl⟩ := hx.internalU
  obtain ⟨b,rfl⟩ := hy.internalU
  obtain ⟨s,ι,hi⟩ := exists_rep_hy I.obj
  obtain ⟨r,av,ha⟩ := (hi.arrU (rep_std s α)).exists_rep a
  obtain ⟨t,bv,hb⟩ := ((hi.reidx r).arrU (rep_std r.stage β)).exists_rep b
  have hi' := (hi.reidx r).reidx t
  apply (plot_internalU _).mpr
  refine InternalMap.of_rep hi' (rep_std t.stage γ)
    (fun i z => f (av (t i) z) (bv i z)) ?_
  intro z e zv hz
  exact rep_map₂ f
    (Rep.evalU (hi'.reidx e) (rep_std e.stage α) ((ha.reidx t).reidx e) hz)
    (Rep.evalU (hi'.reidx e) (rep_std e.stage β) (hb.reidx e) hz)

theorem legal_map (f : α → β) : Legal (map f) :=
  legal_fun fun _ _ h => plot_map f h

theorem legal_map₂ (f : α → β → γ) : Legal (map₂ f) :=
  legal_fun fun _ _ hx => plot_fun fun _ r _ hy => plot_map₂ f (hx.reindex r) hy

theorem liftPred_eq (p : α → Prop) (x : Hy α) :
    Germ.LiftPred p (germEquiv _ x).1 = Truth (map p x) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  apply propext
  rw [rep_hy.mp h]
  exact (rep_truth (rep_map p h)).symm

end Lift
end Conjectures.Bsd.ShaInitialV2.W2

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2
open Filter ShelfModel GermKit
universe u v w
namespace Transfer.Prog

variable {I : Probe}

theorem plot_push (Γ : Type u) (α : Γ → Type v)
    {A : I → Obj} {e : I → Env Γ} {x : ∀ i, A i} (he : Plot e) (hx : Plot x) :
    Plot (fun i => push Γ α (A i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using
    Lift.plot_map₂ (pushDyn α) he (plot_ibox hx)


theorem plot_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : Plot e) :
    Plot (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact Lift.plot_map (assertDyn P) he

theorem plot_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact Lift.plot_map (fun γ => Option.elim γ PEmpty F) he

theorem plot_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact legal_truth.map (Lift.plot_map _ he)

theorem plot_read (Γ : Type u) (α : Γ → Type v) (f : ∀ γ, α γ)
    {e : I → Env Γ} {A : I → Obj} {h : ∀ i, Fits Γ α f (e i) (A i)} (he : Plot e) :
    Plot (fun i => read Γ α f (e i) (A i) (h i)) := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  change InternalMap (fun i => ibox (read Γ α f (e i) (A i) (h i)))
  have eq : (fun i => ibox (read Γ α f (e i) (A i) (h i))) =
      (fun i => Lift.map g (e i)) := by
    funext i
    apply (germEquiv _).injective
    rw [germEquiv_ibox, Lift.map, Equiv.apply_symm_apply]
    exact payload_fromPayload (A i) (result f (e i)) (h i)
  rw [eq]
  exact (Lift.plot_map g he).internalU
end Transfer.Prog
end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
universe u v w

theorem legal_ieval_const {A B : Obj.{0}} (f : Arr A B) :
    Legal (ieval f) := (isInternal_arr f).legal

section
variable {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

theorem plot_ite {c : I → Prop} [∀ i, Decidable (c i)]
    {x y : ∀ i, α i} (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if c i then x i else y i) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  exact S.patch p hx hy
    (fun i h => congrArg Law.code (ite_eq_left ((hp i).mpr h)))
    (fun i h => congrArg Law.code (ite_eq_right (mt (hp i).mp h)))

theorem plot_dite {c : I → Prop} [∀ i, Decidable (c i)]
    {x : ∀ i, c i → α i} {y : ∀ i, ¬ c i → α i}
    (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if h : c i then x i h else y i h) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  apply plot_locality p
  · intro r hr
    let h i := (hp _).mpr (hr i)
    simpa only [dite_eq_left (h _)] using (hx.reindex r).app (plot_proof h)
  · intro r hr
    let h i := mt (hp _).mp (hr i)
    simpa only [dite_eq_right (h _)] using (hy.reindex r).app (plot_proof h)

end


section
variable {I : Probe} {α : I → Type u} {β : I → Type v}
  {S : Space} {T : Space} [∀ i, Law (α i) S] [∀ i, Law (β i) T]

theorem plot_pair {x : ∀ i, α i} {y : ∀ i, β i}
    (hx : Plot x) (hy : Plot y) : Plot (fun i => (x i, y i)) :=
  ⟨hx,hy⟩

theorem plot_fst {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

theorem plot_snd {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

variable {γ : ∀ i, α i → Type v} [∀ i a, Law (γ i a) T]

theorem plot_sigma_mk {x : ∀ i, α i} {y : ∀ i, γ i (x i)}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => (⟨x i,y i⟩ : Sigma (γ i))) := ⟨hx,hy⟩

theorem plot_sigma_fst {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

theorem plot_sigma_snd {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

end


section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]
variable {p : ∀ i, α i → Prop}

theorem plot_subtype_mk {x : ∀ i, α i} {h : ∀ i, p i (x i)}
    (hx : Plot x) :
    Plot (fun i => (⟨x i,h i⟩ : Subtype (p i))) := hx

theorem plot_val {x : ∀ i, Subtype (p i)}
    (hx : Plot x) : Plot (fun i => (x i).val) := hx

end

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

theorem legal_truth_unary (f : Prop → Prop) : Legal f :=
  legal_prop_cases (legal_auto _) (legal_auto _)

theorem legal_truth_binary (f : Prop → Prop → Prop) : Legal f :=
  legal_prop_cases (legal_truth_unary _) (legal_truth_unary _)


theorem legal_and : Legal And := legal_truth_binary _
theorem legal_or : Legal Or := legal_truth_binary _
theorem legal_not : Legal Not := legal_truth_unary _
theorem legal_iff : Legal Iff := legal_truth_binary _
theorem legal_fact : Legal Fact := legal_truth_unary _
theorem legal_prop_eq : Legal (@Eq Prop) := legal_truth_binary _


theorem legal_forall_proof :
    Legal (fun (p : Prop) (q : p → Prop) => ∀ h, q h) := by
  apply legal_fun
  intro I p hp
  apply plot_fun
  intro J r q hq
  classical
  have eq : (fun i => ∀ h, q i h) = fun i => if h : p (r i) then q i h else True := by
    funext i
    split
    · exact propext (forall_prop_of_true _)
    · rename_i h; simp [h]
  rw [eq]
  exact plot_dite (hp.reindex r) hq (plot_fun fun _ _ _ _ => (legal_auto True).plot)

theorem legal_truthData : Legal truthData := legal_std_prop

section
variable {I : Obj.{0}} {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop)

/-- Showing a family legal by presenting a legal witness. -/
theorem legal_family_present (b : ∀ i, β i) (a : ∀ i, α i)
    (ha : Legal a) (h : ∀ i, R i (a i) (b i)) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  exact legal_fun fun _ r hr =>
    (plot_present (fun j => R (r j)) _).mpr ⟨_, ha.map hr, fun j => h _⟩

/-- Characterizing legal families over a testable probe. -/
theorem legal_family_present_iff [Testable I] (b : ∀ i, β i) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b ↔ ∃ a : ∀ i, α i, Legal a ∧ ∀ i, R i (a i) (b i) := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  refine ⟨?_, fun ⟨_,ha,h⟩ => legal_family_present R _ _ ha h⟩
  intro hb
  let J : Probe := ⟨I, inferInstance⟩
  obtain ⟨a,ha,h⟩ := (plot_present (I:=J) R b).mp (hb.map (plot_id J))
  exact ⟨a,ha.asLegal,h⟩

end
end Conjectures.Bsd.ShaInitialV2.W2

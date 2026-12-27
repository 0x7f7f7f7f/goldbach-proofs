import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
/- Adapted from openai/math, OAI.NumberTheory.RankCircuits.NSA.{Boot,Runtime,Sequences}
   at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
universe u v w
open Filter ShelfModel GermKit
variable {j : Stage}

theorem payload_fromPayload (I : Obj.{u}) (d : G D) (h : tok d = I.token) :
    payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d,h⟩)

/-- Basic relation of an internal value represented by a dependent sequence
of standard values. -/
def Rep (j : Stage) {I : Obj.{u}} {α : Sample → Type u} (x : I) (y : ∀ i, α i) : Prop :=
  payload x = pay j y

theorem rep_hy {α : Type u} {x : Hy α} {y : Sample → α} :
    Rep j x y ↔ germEquiv _ x = g j y :=
  ⟨fun h => (payCEquiv _).injective (Subtype.ext h),
   fun h => congrArg (payC _) h⟩

theorem rep_std (j : Stage) {α : Type u} (x : α) : Rep j (std x) (fun _ => x) :=
  rfl

theorem rep_obj {I : Obj.{u}} {α : Sample → Type u} :
    Rep j I α ↔ I.token = g j α := rep_hy

section
variable {I : Obj.{u}} {α : Sample → Type u} {x : I} {y : ∀ i, α i}

theorem Rep.reidx (h : Rep j x y) (r : Reidx j) :
    Rep r.stage x (fun i => y (r i)) := h.trans (pay_reidx r y).symm

theorem Rep.exists_rep (h : Rep j I α) (x : I) :
    ∃ r : Reidx j, ∃ y : ∀ i, α (r i), Rep r.stage x y := by
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans (rep_obj.mp h))
  exact ⟨r,y,e.symm⟩

theorem Rep.exists_represented (h : Rep j I α) (y : ∀ i, α i) :
    ∃ x : I, Rep j x y :=
  ⟨_,payload_fromPayload I (pay j y) ((tok_pay j y).trans (rep_obj.mp h).symm)⟩

theorem Rep.eq_iff {x' : I} {y' : ∀ i, α i} (h : Rep j x y) (h' : Rep j x' y') :
    x = x' ↔ ∀ᶠ i in base j, y i = y' i := by
  rw [← payload_inj.eq_iff, h, h', pay_eq]

end
end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaAvArenaV2.NSA

universe u v w
open Filter ShelfModel
variable {j : Stage}

/-- Like `std (α:=Prop)` but transfers the proposition. -/
def truthData (p : Prop) := std p

namespace Transfer

/-- Proposition transfers with the indicated meaning. -/
def Tr (j : Stage) (p : Prop) (q : Sample → Prop) := p ↔ ∀ᶠ i in base j, q i

theorem tr_const (p : Prop) : Tr j p (fun _ => p) :=
  eventually_const.symm

theorem tr_not (p : Prop) (p' : Sample → Prop) (h : Tr j p p') :
    Tr j (¬ p) (fun i => ¬ p' i) :=
  (not_congr h).trans Ultrafilter.eventually_not.symm

theorem tr_iff (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :

    Tr j (p ↔ q) (fun i => p' i ↔ q' i) := by
  have u : ∀ᶠ i in base j, (p ↔ p' i) := by
    by_cases hp : p
    · exact (h.mp hp).mono fun _ hi => iff_of_true hp hi
    · exact ((tr_not _ _ h).mp hp).mono fun _ hi => iff_of_false hp hi
  have v : ∀ᶠ i in base j, (q ↔ q' i) := by
    by_cases hq : q
    · exact (g.mp hq).mono fun _ hi => iff_of_true hq hi
    · exact ((tr_not _ _ g).mp hq).mono fun _ hi => iff_of_false hq hi
  exact eventually_const.symm.trans
    (eventually_congr ((u.and v).mono fun _ h => iff_congr h.1 h.2))

private theorem reidx_ev (r : Reidx j) {p : Sample → Prop} :
    (∀ᶠ i in base r.stage, p (r i)) ↔ ∀ᶠ i in base j, p i :=
  eventually_congr (r.eqv.mono fun _ h => iff_of_eq (congrArg p h))

theorem tr_ex (I : Obj.{u}) (a : Sample → Type u) (p : I → Prop) (q : ∀ i, a i → Prop)
    (h : Rep j I a)
    (f : ∀ (x : I) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Tr r.stage (p x) (fun i => q (r i) (y i))) :
    Tr j (∃ x, p x) (fun i => ∃ y, q i y) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨r,y,e⟩ := h.exists_rep x
    apply (reidx_ev r).mp
    exact ((f x r y e).mp hx).mono fun i hi => ⟨y i,hi⟩

  · intro he
    obtain ⟨r,_,hr⟩ := reindex_of_eventually he
    let y := fun i => (hr i).choose
    obtain ⟨x,hxy⟩ := (h.reidx r).exists_represented y
    exact ⟨x,(f x r y hxy).mpr (Filter.Eventually.of_forall fun i => (hr i).choose_spec)⟩

theorem tr_nonempty (I : Obj.{u}) (a : Sample → Type u) (h : Rep j I a) :
    Tr j (Nonempty I) (fun i => Nonempty (a i)) := by
  simpa using tr_ex I a (fun _ => True) (fun _ _ => True) h
    (fun _ _ _ _ => tr_const True)

theorem rep_truthData (p : Prop) (q : Sample → Prop) (h : Tr j p q) :
    Rep j (truthData p) q := by
  apply rep_hy.mpr
  change GermKit.g j (fun _ => p) = GermKit.g j q
  apply GermKit.geq.mpr
  change ∀ᶠ i in base j, p = q i
  simpa [eq_iff_iff] using (tr_iff _ _ _ _ (tr_const p) h).mp Iff.rfl

end Transfer
end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
universe u v
open Filter ShelfModel
open Transfer GermKit

theorem exists_rep_hy {α : Type u} (x : Hy α) :
    ∃ j, ∃ y : Sample → α, Rep j x y :=
  let ⟨_,_,h⟩ := g_surj _ (germEquiv _ x)
  ⟨_,_,rep_hy.mpr h.symm⟩

theorem pair_rep_hy {α : Type u} {β : Type v} (x : Hy α) (y : Hy β) :
    ∃ j, ∃ a : Sample → α, ∃ b : Sample → β, Rep j x a ∧ Rep j y b :=
  let ⟨_,_,_,h,g⟩ := pair_surj (germEquiv _ x) (germEquiv _ y)
  ⟨_,_,_,rep_hy.mpr h.symm,rep_hy.mpr g.symm⟩

theorem Rep.unique {j : Stage} {I : Obj.{u}} {x z : I} {α : Sample → Type u} {y : ∀ i, α i}
    (hx : Rep j x y) (hz : Rep j z y) :
    x = z :=
  payload_inj (hx.trans hz.symm)

end Conjectures.Bsd.ShaAvArenaV2.NSA

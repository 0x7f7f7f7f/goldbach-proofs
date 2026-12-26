import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Labels

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.SubTransfer -/
noncomputable section FromCatSubTransfer

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob

variable {C D : Sheet} (F : C.Map D)

structure SubData where
  sub : C.Ob → D.Cut → C.Ob
  incl : C.Ob → D.Cut → D.Arr
  on_incl {X U} : U ≤ (F.ob X).full → (Conjectures.Bsd.SeedC03.Sheet.Arr.On (incl X U) (F.ob (sub X U)) (F.ob X))
  mono_incl {X U} : U ≤ (F.ob X).full → (incl X U).Mono
  im_incl {X U} : U ≤ (F.ob X).full → (incl X U).im = U

structure QuotData where
  quot : C.Ob → D.Cut → C.Ob
  proj : C.Ob → D.Cut → D.Arr
  on_proj {X U} : U ≤ (F.ob X).full → (Conjectures.Bsd.SeedC03.Sheet.Arr.On (proj X U) (F.ob X) (F.ob (quot X U)))
  epi_proj {X U} : U ≤ (F.ob X).full → (proj X U).Epi
  ker_proj {X U} : U ≤ (F.ob X).full → (proj X U).ker = U

def SubData.ofStrict [D.Reg] (s : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (s X U) = (F.ob X).sub U) :
    F.SubData where
  sub := s
  incl X U := (F.ob X).incl U
  on_incl {X U} hu :=
    ⟨(Ob.src_incl (F.ob X) U).trans (h X U hu).symm, Ob.tgt_incl _ _⟩
  mono_incl {X U} _ := Ob.mono_incl (F.ob X) U
  im_incl hu := Ob.im_incl hu

def QuotData.ofStrict [D.Coker] (q : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (q X U) = (F.ob X).quot U) :
    F.QuotData where
  quot := q
  proj X U := (F.ob X).proj U
  on_proj {X U} hu :=
    ⟨Ob.src_proj _ _, (Ob.tgt_proj (F.ob X) U).trans (h X U hu).symm⟩
  epi_proj {X U} _ := Ob.epi_proj (F.ob X) U
  ker_proj hu := Ob.ker_proj hu

theorem exists_normal_subData [D.Reg] [F.EssSurj] :
    ∃ d : F.SubData, ∀ X, d.sub X (F.ob X).full = X ∧
      d.incl X (F.ob X).full = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ (Y : C.Ob) (i : D.Arr),
      (U ≤ (F.ob X).full → i.On (F.ob Y) (F.ob X) ∧ i.Mono ∧ i.im = U) ∧
      (U = (F.ob X).full → Y = X ∧ i = (F.ob X).id) := by
    by_cases e : U = (F.ob X).full
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨⟨rfl, rfl⟩, Ob.mono_id _, Ob.im_id _⟩,
        fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨l, hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).sub U)
    have hi : l.iso.On (F.ob l.src) ((F.ob X).sub U) :=
      ⟨l.iso_on.src, l.iso_on.tgt.trans hl⟩
    have inc := Ob.incl_on (F.ob X) U
    have mid := hi.tgt.trans inc.src.symm
    exact ⟨l.src, ((F.ob X).incl U).comp l.iso, fun hu =>
      ⟨inc.comp hi, (Ob.mono_incl (F.ob X) U).comp l.isIso.mono mid,
        (l.isIso.epi.im_comp (g := (F.ob X).incl U) mid).trans (Ob.im_incl hu)⟩,
      fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s, i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

theorem exists_normal_quotData [D.Coker] [F.EssSurj] :
    ∃ d : F.QuotData, ∀ X, d.quot X ⊥ = X ∧ d.proj X ⊥ = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ (Y : C.Ob) (i : D.Arr),
      (U ≤ (F.ob X).full → i.On (F.ob X) (F.ob Y) ∧ i.Epi ∧ i.ker = U) ∧
      (U = ⊥ → Y = X ∧ i = (F.ob X).id) := by
    by_cases e : U = ⊥
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨⟨rfl, rfl⟩, Ob.epi_id _, Ob.ker_id _⟩,
        fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨l, hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).quot U)
    have hi : l.iso.inv.On ((F.ob X).quot U) (F.ob l.src) :=
      ⟨(Arr.src_inv l.iso).trans (l.iso_on.tgt.trans hl),
       (Arr.tgt_inv l.iso).trans l.iso_on.src⟩
    have pr := Ob.proj_on (F.ob X) U
    have mid := pr.tgt.trans hi.src.symm
    exact ⟨l.src, l.iso.inv.comp ((F.ob X).proj U), fun hu =>
      ⟨hi.comp pr, l.isIso.inv.epi.comp (Ob.epi_proj (F.ob X) U) mid,
        (l.isIso.inv.mono.ker_comp (f := (F.ob X).proj U) mid).trans (Ob.ker_proj hu)⟩,
      fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s, i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

variable {F} [F.PP] [F.Total] [F.Reflects] [F.Full]

namespace SubData

variable (d : F.SubData)

theorem exists_incl {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.On (d.sub X (F.cut U)) X ∧ F.arr f = d.incl X (F.cut U) ∧
      f.Mono ∧ f.im = U := by
  have hv := F.cut_le_fullT hu
  obtain ⟨f, hf, e⟩ := F.arr_surjT (d.on_incl hv)
  have him : f.im ≤ X.full := by
    rw [← hf.tgt]
    exact f.im_le_full
  refine ⟨f, hf, e, (F.mono_arr_iffT f).mp ?_, (F.cut_injT him hu).mp ?_⟩
  · rw [e]
    exact d.mono_incl hv
  · rw [F.cut_imT, e, d.im_incl hv]

abbrev reg : C.Reg where
  incl _ _ hu := (d.exists_incl hu).choose
  incl_tgt _ _ hu := (d.exists_incl hu).choose_spec.1.tgt
  incl_mono _ _ hu := (d.exists_incl hu).choose_spec.2.2.1
  incl_im _ _ hu := (d.exists_incl hu).choose_spec.2.2.2

theorem sub_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; X.sub U = d.sub X (F.cut U) :=
  ((d.exists_incl (X := X) (U := U ⊓ X.full) inf_le_right).choose_spec.1.src).trans
    (congrArg (fun W => d.sub X (F.cut W)) (inf_of_le_left hu))

theorem incl_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; F.arr (X.incl U) = d.incl X (F.cut U) :=
  ((d.exists_incl (X := X) (U := U ⊓ X.full) inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.incl X (F.cut W)) (inf_of_le_left hu))

theorem strictSub [D.Reg]
    (h : ∀ X V, V ≤ (F.ob X).full → d.incl X V = (F.ob X).incl V) :
    letI := d.reg; F.StrictSub := by
  letI := d.reg
  exact ⟨fun _ _ _ _ hu => (d.incl_eq hu).trans (h _ _ (F.cut_le_fullT hu))⟩

theorem incl_full [F.Faithful] (X : C.Ob)
    (h : d.sub X (F.ob X).full = X) (g : d.incl X (F.ob X).full = (F.ob X).id) :
    letI := d.reg; X.incl X.full = X.id := by
  letI := d.reg
  have s : X.sub X.full = X := by
    rw [d.sub_eq (X := X) le_rfl, F.cut_fullT, h]
  have par : (X.incl X.full).Par X.id := ⟨s, Ob.tgt_incl X X.full⟩
  apply (F.arr_injT par).mp
  rw [d.incl_eq (X := X) le_rfl, F.cut_fullT, g, F.arr_idT]

end SubData

namespace QuotData

variable (d : F.QuotData)

theorem exists_proj {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.On X (d.quot X (F.cut U)) ∧ F.arr f = d.proj X (F.cut U) ∧
      f.Epi ∧ f.ker = U := by
  have hv := F.cut_le_fullT hu
  obtain ⟨f, hf, e⟩ := F.arr_surjT (d.on_proj hv)
  have hker : f.ker ≤ X.full := by
    rw [← hf.src]
    exact f.ker_le_full
  refine ⟨f, hf, e, (F.epi_arr_iffT f).mp ?_, (F.cut_injT hker hu).mp ?_⟩
  · rw [e]
    exact d.epi_proj hv
  · rw [F.cut_kerT, e, d.ker_proj hv]

abbrev coker : C.Coker where
  proj _ _ hu := (d.exists_proj hu).choose
  proj_src _ _ hu := (d.exists_proj hu).choose_spec.1.src
  proj_epi _ _ hu := (d.exists_proj hu).choose_spec.2.2.1
  proj_ker _ _ hu := (d.exists_proj hu).choose_spec.2.2.2

theorem quot_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; X.quot U = d.quot X (F.cut U) :=
  ((d.exists_proj (X := X) (U := U ⊓ X.full) inf_le_right).choose_spec.1.tgt).trans
    (congrArg (fun W => d.quot X (F.cut W)) (inf_of_le_left hu))

theorem proj_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; F.arr (X.proj U) = d.proj X (F.cut U) :=
  ((d.exists_proj (X := X) (U := U ⊓ X.full) inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.proj X (F.cut W)) (inf_of_le_left hu))

theorem strictQuot [D.Coker]
    (h : ∀ X V, V ≤ (F.ob X).full → d.proj X V = (F.ob X).proj V) :
    letI := d.coker; F.StrictQuot := by
  letI := d.coker
  exact ⟨fun _ _ _ _ hu => (d.proj_eq hu).trans (h _ _ (F.cut_le_fullT hu))⟩

theorem proj_bot [F.Faithful] (X : C.Ob)
    (h : d.quot X ⊥ = X) (g : d.proj X ⊥ = (F.ob X).id) :
    letI := d.coker; X.proj ⊥ = X.id := by
  letI := d.coker
  have s : X.quot ⊥ = X := by
    rw [d.quot_eq (X := X) bot_le, F.cut_bot, h]
  have par : (X.proj ⊥).Par X.id := ⟨Ob.src_proj X ⊥, s⟩
  apply (F.arr_injT par).mp
  rw [d.proj_eq (X := X) bot_le, F.cut_bot, g, F.arr_idT]

end QuotData

end Conjectures.Bsd.SeedC03.Sheet.Map

end
end
end FromCatSubTransfer

/- Cat.Tensor.TagLift -/
noncomputable section FromCatTensorTagLift

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {D : Sheet} [D.Tensor]

structure TagData {ι : Type 1} [Monoid ι] (obj : ι → D.Ob) (split : ι → ι → D.Arr) where
  tag : ι → ℝ → ι
  enter : ι → ℝ → D.Arr
  enter_on (a r) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (enter a r) (obj a) (obj (tag a r)))
  enter_iso (a r) : (enter a r).Iso
  comm (a b) {r s} : r ≠ s → tag a r * tag b s = tag b s * tag a r
  swap (a b) {r s} : r ≠ s →
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((obj (tag a r)).swap (obj (tag b s))) (split (tag a r) (tag b s))) = split (tag b s) (tag a r)

namespace Map

variable {C : Sheet} [C.Tensor] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Embeds]
variable (t : TagData F.ob F.split)

abbrev liftTag (t : TagData F.ob F.split) : C.Tag where
  tagged := t.tag
  enter X r := F.liftArr X (t.tag X r) (t.enter X r)
  enter_on X r :=
    ⟨F.src_liftArr X (t.tag X r) (t.enter X r), F.tgt_liftArr X (t.tag X r) (t.enter X r)⟩
  enter_iso X r := by
    apply (F.iso_arr_iffT (F.liftArr X (t.tag X r) (t.enter X r))).mp
    rw [F.arr_liftArrT (t.enter_on X r)]
    exact t.enter_iso X r
  apart X Y {r s} h := by
    let A := t.tag X r
    let B := t.tag Y s
    have c : A * B = B * A := t.comm X Y h
    have par : (A.swap B).Par (A * B).id :=
      ⟨Ob.src_swap A B, (Ob.tgt_swap A B).trans c.symm⟩
    change A.swap B = (A * B).id
    apply (F.arr_injT par).mp
    rw [F.arr_idT]
    have src : (F.split B A).src = F.ob (A * B) :=
      (F.src_split B A).trans (congrArg F.ob c.symm)
    have mid : (F.arr (A.swap B)).tgt = (F.split B A).src :=
      (F.tgt_arr _).trans ((congrArg F.ob (Ob.tgt_swap A B)).trans (F.src_split B A).symm)
    have midId : (F.ob (A * B)).id.tgt = (F.split B A).src := src.symm
    apply (F.iso_splitT B A).mono.cancel mid midId
    rw [← F.split_swapT A B, Arr.comp_id src]
    exact t.swap X Y h

theorem liftTag_enter (X r) : let := F.liftTag t; F.arr (X.enter r) = t.enter X r :=
  F.arr_liftArrT (t.enter_on X r)

end Map

theorem exists_tagged_of_labels [D.Ab]
    {ι : Type 1} [Monoid ι] (obj : ι → D.Ob)
    (s : Map.Splits (fun _ => True) obj)
    (t : TagData obj s.split)
    (ess : ∀ X : D.Ob, ∃ i f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f (obj i) X)) ∧ f.Iso)
    (z : ι) (hz : (obj z).full = ⊥) :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (_ : F.IsEquiv),
      (∀ i, (obj i).full = ⊥ → i = z) → C.StrictZero := by
  choose idx f hf using ess
  let r : D.Relabel ι := {
    ob := obj, zero := z, full_zero := hz
    plus i j := idx ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (obj i) (obj j)))
    split i j := f ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (obj i) (obj j)))
    on_split i j := (hf (HasPlus.plus (obj i) (obj j))).1
    iso_split i j := (hf (HasPlus.plus (obj i) (obj j))).2
  }
  letI he : r.F.IsEquiv := r.isEquiv (fun X => ⟨idx X, f X, hf X⟩)
  obtain ⟨d, hd⟩ := r.F.exists_normal_subData
  obtain ⟨q, hq⟩ := r.F.exists_normal_quotData
  letI : r.sheet.Ab := { toReg := d.reg, toCoker := q.coker }
  letI : Monoid r.sheet.Ob := inferInstanceAs (Monoid ι)
  let S : Map.Splits r.F.Dom r.F.ob := s
  letI : r.sheet.Tensor := S.liftTensor
  letI : r.F.Sym := S.liftSym

  refine ⟨r.sheet, inferInstance, inferInstance, r.F.liftTag t, r.F,
    inferInstance, inferInstance, inferInstance, he, fun h => ?_⟩
  exact {
    eq_zero X hX := h X ((r.F.cut_fullT X).symm.trans
      ((congrArg r.F.cut hX).trans r.F.cut_bot))
    incl_full X := d.incl_full X (hd X).1 (hd X).2
    proj_bot X := q.proj_bot X (hq X).1 (hq X).2
  }

end Conjectures.Bsd.SeedC03.Sheet

end
end
end FromCatTensorTagLift

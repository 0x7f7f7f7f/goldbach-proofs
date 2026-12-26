import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetReflection
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Extension

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Abel.Existence -/
noncomputable section FromCatAbelExistence

namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

theorem abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ Function.Injective j.ob := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  exact ⟨D, d, j, t, m, e, w.spans, s, w.injective⟩

theorem tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      j.FlatImage ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact) := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  obtain ⟨ten,p⟩ := w.compatible_tensor
  let rex := p.rightExact
  let rect := regRectangle D
  have stamp := j.strictData p.ob_one p.arr_mul p.arr_swap
  let sym := stamp.sym
  have sm : j.StrictMul := stamp.strictMul
  refine ⟨D, d, ten, rect, rex, j, t, m, sym, e, w.spans, s, sm, ⟨?_⟩,
    p.flatImage, w.injective, p.biexact⟩
  intro X Y dx dy U V hu hv
  rw [Map.StrictMul.split_id X Y dx dy, p.cut_mul hu hv, map_id]
  exact inf_eq_left.mpr (Cut.mul_le_full (j.cut_le_full dx hu) (j.cut_le_full dy hv))

end Conjectures.Bsd.SeedC03.Sheet.Abel

end FromCatAbelExistence

/- Cat.LocLen.SES -/
noncomputable section FromCatLocLenSES

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut

variable {C : Sheet} [C.Ab]

structure AdditiveOn (P : C.Ob → Prop) (d : C.Ob → ℝ) : Prop where
  zero : P 0
  plus (X Y) : P X → P Y → P ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y))
  sub (f : C.Arr) : f.Mono → P f.tgt → P f.src
  quot (f : C.Arr) : f.Epi → P f.src → P f.tgt
  add (f g : C.Arr) : ShortExact f g → P g.src →
    d f.src + d g.tgt = d g.src

namespace AdditiveOn

variable {P : C.Ob → Prop} {d : C.Ob → ℝ} (h : AdditiveOn P d)
variable {X Y : C.Ob} {U V : C.Cut}

def On (P : C.Ob → Prop) (U : C.Cut) : Prop :=
  ∀ X : C.Ob, P (X.sub U)

def eval (d : C.Ob → ℝ) (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, d (X.sub U)

include h

lemma subObj {X} (U : C.Cut) (hx : P X) : P (X.sub U) := by
  simpa using h.sub _ (mono_incl X U) (by simpa)

lemma sub_le (hu : U ≤ V) (hv : P (X.sub V)) : P (X.sub U) := by
  simpa using h.sub _
    (X.mono_id.subMap (show X.id.map U ≤ V by
      rw [map_id]
      exact inf_le_left.trans hu))
    (by simpa)

lemma sub_map (f : C.Arr) (hu : P (f.src.sub U)) : P (f.tgt.sub (f.map U)) := by
  simpa using h.quot _ (epi_subMap (f := f) (U := U) rfl) (by simpa)

lemma on_bot : On P ⊥ := by
  intro X
  simpa using h.sub_map ((0 : C.Ob).zero X) (h.subObj ⊥ h.zero)

lemma on_single (hu : U ≤ X.full) : On P U ↔ P (X.sub U) := by
  refine ⟨fun h => h X, fun hx Y => ?_⟩
  by_cases he : X = Y
  · exact he ▸ hx
  rw [← Y.sub_inf, inf_full_ne hu he]
  exact h.on_bot _

lemma on_full : On P X.full ↔ P X := by
  rw [h.on_single le_rfl]
  exact ⟨fun hx => by simpa using h.quot _ X.iso_incl_full.epi hx, h.subObj _⟩

lemma on_map (f : C.Arr) (hu : On P U) : On P (f.map U) :=
  (h.on_single (map_le_full ..)).mpr (h.sub_map f (hu _))

lemma on_comap (f : C.Arr) (hf : f.Mono) (hu : On P U) : On P (f.comap U) := by
  rw [h.on_single (comap_le_full ..)]
  simpa using h.sub _
    (hf.subMap (show f.map (f.comap U) ≤ U from map_le_iff_inf_le_comap.mpr inf_le_left))
    (by simpa using hu f.tgt)

lemma sub_sup (hu : P (X.sub U)) (hv : P (X.sub V)) : P (X.sub (U ⊔ V)) := by
  let f := (X.incl U).copair (X.incl V)
  have a : On P f.src.full := h.on_full.mpr (h.plus _ _ hu hv)
  have e : f.map f.src.full = (U ⊔ V) ⊓ X.full := by
    change f.im = _
    simp [f, im_copair, im_incl_inf, sup_inf_full_distrib]
  simpa [e] using h.on_map f a X

lemma d_map (f : C.Arr) (hu : P (f.src.sub U)) :
    d (f.src.sub (U ⊓ f.ker)) + d (f.tgt.sub (f.map U)) = d (f.src.sub U) := by
  have le : f.src.id.map (U ⊓ f.ker) ≤ U := by
    rw [map_id]
    exact inf_le_left.trans inf_le_left
  have ses : ShortExact (f.src.id.subMap (U ⊓ f.ker) U) (f.subMap U (f.map U)) := by
    refine ⟨⟨by simp, ?_⟩, f.src.mono_id.subMap le, epi_subMap rfl⟩
    rw [im_subMap le, ker_subMap le_rfl, map_id]
    rw [inf_right_comm, ← im_incl_inf, comap_inf, tgt_id, comap_im]
    exact inf_of_le_right (comap_le_full ..)
  simpa using h.add _ _ ses (by simpa)

lemma d_bot (X : C.Ob) : d (X.sub ⊥) = 0 := by
  simpa using h.d_map X.id (h.on_bot _)

lemma d_proj (hu : P (X.sub U)) (V : C.Cut) :
    d (X.sub (U ⊓ V)) + d ((X.quot V).sub ((X.proj V).map U)) = d (X.sub U) := by
  simpa [ker_proj_inf, ← inf_assoc] using
    h.d_map (X.proj V) (U := U) (by simpa)

lemma d_val (hu : P (X.sub U)) (hv : P (X.sub V)) :
    d (X.sub (U ⊓ V)) + d (X.sub (U ⊔ V)) = d (X.sub U) + d (X.sub V) := by
  rw [← h.d_proj (h.sub_sup hu hv) V, ← h.d_proj hu V]
  rw [inf_of_le_right (show V ≤ U ⊔ V from le_sup_right), map_sup, map_proj_self, sup_bot_eq]
  rw [add_comm (d (X.sub V)), add_assoc]

lemma d_mono (hn : ∀ X, P X → 0 ≤ d X)
    (hv : P (X.sub V)) (hu : U ≤ V) : d (X.sub U) ≤ d (X.sub V) := by
  rw [← h.d_proj hv U, inf_of_le_right hu]
  refine le_add_of_nonneg_right (hn _ ?_)
  simpa using h.sub_map (X.proj U) (U := V) (by simpa)

omit [C.Ab] in
lemma d_zero : d 0 = 0 := by
  have s : ShortExact (0 : C.Ob).id (0 : C.Ob).id :=
    ⟨⟨rfl, by rw [Ob.im_id, Ob.ker_id, Ob.full_zero]⟩, mono_id _, epi_id _⟩
  simpa using h.add _ _ s h.zero

omit [C.Ab] in
lemma d_iso (f : C.Arr) (hf : f.Iso) (hx : P f.tgt) :
    d f.src = d f.tgt := by
  have s : ShortExact f (f.tgt.zero 0) :=
    ⟨⟨rfl, hf.epi.im.trans (Ob.ker_zero ..).symm⟩, hf.mono, by simp [Epi, Ob.im_zero]⟩
  simpa [h.d_zero] using h.add _ _ s hx

lemma eval_eq_sum {s : Finset C.Ob} (hs : U.support ⊆ s) :
    eval d U = ∑ X ∈ s, d (X.sub U) :=
  Finset.sum_subset hs fun X _ hX => by
    rw [← X.sub_inf, not_mem_support.mp hX, h.d_bot]

lemma eval_single (hu : U ≤ X.full) : eval d U = d (X.sub U) := by
  rw [h.eval_eq_sum (support_singleton hu), Finset.sum_singleton]

lemma eval_full (hx : P X) : eval d X.full = d X := by
  rw [h.eval_single le_rfl]
  simpa using h.d_iso _ X.iso_incl_full (by simpa)

omit h in
lemma eval_zero : eval d ⊥ = 0 := by simp [eval, Cut.support_bot]

lemma eval_mono (hn : ∀ X, P X → 0 ≤ d X) (hv : On P V) (hu : U ≤ V) :
    eval d U ≤ eval d V := by
  rw [h.eval_eq_sum (support_mono hu)]
  exact Finset.sum_le_sum fun X _ => h.d_mono hn (hv X) hu

lemma eval_val (hu : On P U) (hv : On P V) :
    eval d (U ⊓ V) + eval d (U ⊔ V) = eval d U + eval d V := by
  have hl : U ≤ U ⊔ V := le_sup_left
  have hr : V ≤ U ⊔ V := le_sup_right
  rw [h.eval_eq_sum (support_mono hl), h.eval_eq_sum (support_mono hr),
    h.eval_eq_sum (support_mono (inf_le_left.trans hl)), eval,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => h.d_val (hu X) (hv X)

lemma eval_map (f : C.Arr) (hu : On P U) (hu' : U ≤ f.src.full) :
    eval d (f.map U) + eval d (U ⊓ f.ker) = eval d U := by
  rw [h.eval_single hu', h.eval_single (inf_le_left.trans hu'),
    h.eval_single (map_le_full ..), add_comm]
  exact h.d_map f (hu _)

end AdditiveOn

namespace LocLen

variable (P : C.Ob → Prop) (d : C.Ob → ℝ)
variable (h : AdditiveOn P d) (hn : ∀ X, P X → 0 ≤ d X)

include h hn in

def ofSES : C.LocLen where
  eval := AdditiveOn.eval d
  Local := AdditiveOn.On P
  local_bot := h.on_bot
  local_mono hv hu X := h.sub_le hu (hv X)
  local_sup hu hv X := h.sub_sup (hu X) (hv X)
  local_map f _ := h.on_map f
  local_comap f _ := h.on_comap f
  zero := AdditiveOn.eval_zero
  mono := h.eval_mono hn
  val := h.eval_val
  map f _ := h.eval_map f

variable {P d} {X : C.Ob} {U : C.Cut}

lemma ofSES_local_iff :
    (ofSES P d h hn).Local U ↔ ∀ X : C.Ob, P (X.sub U) := .rfl

lemma ofSES_local (hu : U ≤ X.full) :
    (ofSES P d h hn).Local U ↔ P (X.sub U) := h.on_single hu

@[simp] lemma ofSES_local_full :
    (ofSES P d h hn).Local X.full ↔ P X := h.on_full

lemma ofSES_eval (hu : U ≤ X.full) :
    ofSES P d h hn U = d (X.sub U) := h.eval_single hu

@[simp] lemma ofSES_obj (hx : P X) :
    (ofSES P d h hn).obj X = d X := h.eval_full hx

lemma ofSES_eval_eq (U : C.Cut) :
    ofSES P d h hn U = AdditiveOn.eval d U := rfl

end LocLen

namespace Charge

variable (d : C.Ob → ℝ)
variable (h : ∀ f g : C.Arr, ShortExact f g → d f.src + d g.tgt = d g.src)

omit [C.Ab] in
include h in
lemma globalAdditiveOn : AdditiveOn (fun _ => True) d where
  zero := trivial
  plus _ _ _ _ := trivial
  sub _ _ _ := trivial
  quot _ _ _ := trivial
  add f g s _ := h f g s

def ofSES : C.Charge where
  eval := AdditiveOn.eval d
  zero := AdditiveOn.eval_zero
  val _ _ := (globalAdditiveOn d h).eval_val (fun _ => trivial) (fun _ => trivial)
  map f _ := (globalAdditiveOn d h).eval_map f (fun _ => trivial)

lemma ofSES_eval {U : C.Cut} {X : C.Ob} (hu : U ≤ X.full) :
    ofSES d h U = d (X.sub U) := (globalAdditiveOn d h).eval_single hu

@[simp] lemma ofSES_obj (X : C.Ob) : (ofSES d h).obj X = d X :=
  (globalAdditiveOn d h).eval_full trivial

lemma ofSES_mono (hn : ∀ X, 0 ≤ d X) : Monotone (ofSES d h).eval := fun _ _ =>
  (globalAdditiveOn d h).eval_mono (fun X _ => hn X) (fun _ => trivial)

end Charge
end Conjectures.Bsd.SeedC03.Sheet

end
end
end FromCatLocLenSES

/- Cat.Abel.Charge -/
noncomputable section FromCatAbelCharge

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

variable (q : C.Charge)

lemma Window.charge {r : D.Charge} (pres : j.Preserves q r) (A : Window j I) :
    r.obj A.obj = q I.hi - q I.lo := by
  rw [A.valid.charge_obj, A.eq_hi, A.eq_lo, pres A.dom I.bound, pres A.dom I.low]

lemma Test.balance [j.Reflects] (h : Test A B f T a b)
    (cov : a.map T.hi = I.hi) :
    q I.hi - q (kerCore T J a b) = q (imCore T J b) - q J.lo := by
  have ha : T.hi ≤ a.src.full := h.left.on.src ▸ T.bound
  have e : nullCut T J b ⊓ a.ker = T.hi ⊓ a.ker := by
    apply le_antisymm (inf_le_inf_right _ (null_hi ..))
    exact le_inf (le_trans (inf_le_inf_left _ (a.comap_mono bot_le)) h.compat) inf_le_right
  rw [imCore, ← q.gap_eq_sup, q.gap_map b (h.right.on.src ▸ T.bound),
    ← cov, kerCore, q.map_eq_gap ha, q.map_eq_gap ((null_hi ..).trans ha)]
  unfold Charge.gap
  rw [e, sub_sub_sub_cancel_right]
  rfl

variable [D.Ab] [j.Embeds]

lemma weight_eq (A : Window j I) (B : Window j J) (eq : A.obj = B.obj) :
    q I.hi - q I.lo = q J.hi - q J.lo := by
  obtain ⟨_,_,_,h,cov⟩ := has_test A B (f := A.obj.id) ⟨rfl,eq⟩
  have e := h.balance q cov
  rw [(h.mono_iff cov).mp (mono_id _), (h.epi_iff cov).mp (epi_id _)] at e
  exact e

lemma weight_add (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g B.obj L.obj)) (ex : ShortExact f g) :
    (q I.hi - q I.lo) + (q K.hi - q K.lo) = q J.hi - q J.lo := by
  obtain ⟨_,_,_,h,cov⟩ := has_test A B hf
  obtain ⟨_,_,_,k,cov'⟩ := has_test B L hg
  have u := h.balance q cov
  have v := k.balance q cov'
  rw [(h.mono_iff cov).mp ex.mono, h.exact_core cov k cov' ex.toExact] at u
  rw [(k.epi_iff cov').mp ex.epi] at v
  rw [u, ← v, add_comm, sub_add_sub_cancel]

variable [j.Spans]

variable (j)

lemma weight_charge :
    ∃ r : D.Charge, ∀ I, ∀ A : Window j I, r.obj A.obj = q I.hi - q I.lo := by
  choose i w hw using has_window j
  let d (X : D.Ob) := q (i X).hi - q (i X).lo
  have add (f g : D.Arr) (ex : ShortExact f g) :
      d f.src + d g.tgt = d g.src :=
    weight_add q (w f.src) (w g.src) (w g.tgt)
      ⟨(hw _).symm, ex.mid.trans (hw _).symm⟩ ⟨(hw _).symm, (hw _).symm⟩ ex
  refine ⟨Charge.ofSES d add, fun I A => ?_⟩
  rw [Charge.ofSES_obj]
  exact weight_eq q (w A.obj) A (hw A.obj)

lemma charge : ∃! r : D.Charge, j.Preserves q r := by
  obtain ⟨r,h⟩ := weight_charge j q
  refine ⟨r, ?_, ?_⟩
  · intro X U d hu
    let A : Window j (.sub X U hu) := .canon d
    have e := h _ A
    rw [A.valid.charge_obj, A.eq_hi, A.eq_lo] at e
    change r (j.cut U) - r (j.cut ⊥) = q U - q ⊥ at e
    simpa only [j.cut_bot, Charge.zero, sub_zero] using e
  · intro s hs
    apply Charge.ext_obj
    intro X
    obtain ⟨I,A,rfl⟩ := has_window j X
    exact (A.charge q hs).trans (h I A).symm

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable [C.Length]

lemma length : ∃ (_ : D.Length), j.LengthPreserving := by
  obtain ⟨r, hr⟩ := (charge j (Length.charge C)).exists
  have mono : Monotone r := by
    apply r.mono_of_nonneg
    intro X
    obtain ⟨I,A,rfl⟩ := has_window j X
    rw [A.charge _ hr]
    exact sub_nonneg.mpr (len_mono I.led)
  let := r.toLength mono
  exact ⟨inferInstance, Map.lengthPreserving_iff.mpr hr⟩

variable [D.Length] [j.LengthPreserving]

include j

lemma ranked [C.Ranked] : D.Ranked := by
  apply Ranked.ofPos
  intro X h
  obtain ⟨I,A,rfl⟩ := has_window j X
  rw [A.valid.rk_obj, A.eq_hi, A.eq_lo, j.len_cut A.dom I.bound, j.len_cut A.dom I.low]
  apply sub_pos.mpr
  apply Ranked.strict
  refine lt_of_le_of_ne I.led ?_
  intro eq
  apply h
  apply (A.valid.pull_inj le_rfl bot_le).mp
  rw [A.valid.pull_full, Slice.pull_bot, A.eq_hi, A.eq_lo, eq]

open Set

lemma complete [C.Complete] : D.Complete := by
  let := ranked j
  apply Complete.ofFiber
  intro X
  obtain ⟨I,A,rfl⟩ := has_window j X
  let p (U : Icc I.lo I.hi) := A.push (j.cut U.val)
  have back (U) : A.pull (p U) = j.cut U.val :=
    A.valid.pull_push (A.eq_lo ▸ j.cut_mono U.property.1) (A.eq_hi ▸ j.cut_mono U.property.2)
  have le (U) : p U ≤ A.obj.full := A.valid.push_le _
  have iso : Isometry p := by
    apply Isometry.of_dist_eq
    intro U V
    rw [← A.valid.dist_pull (le U) (le V), back, back]
    exact j.dist_cut A.dom (U.property.2.trans I.bound) (V.property.2.trans I.bound)
  have onto : range p = Iic A.obj.full := by
    ext Z
    constructor
    · rintro ⟨U,rfl⟩
      exact le U
    · intro hz
      obtain ⟨U,hu,e⟩ := Map.CutSurj.cut_surj _ A.dom _ (A.eq_host ▸ A.valid.pull_le Z)
      have lo := Map.Reflects.le_of A.dom I.low hu (e.symm ▸ A.pull_lo Z)
      have hi := Map.Reflects.le_of A.dom hu I.bound (e.symm ▸ A.pull_hi Z)
      exact ⟨⟨U,lo,hi⟩, (congrArg A.push e).trans (A.valid.push_pull hz)⟩
  let := (Cut.isComplete_Icc I.lo I.hi).completeSpace_coe
  rw [← onto]
  exact iso.isUniformInducing.isComplete_range

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelCharge

/- Cat.Abel.Product -/
noncomputable section FromCatAbelProduct

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C D : Sheet}

section
variable [D.Tensor] [D.Length]

private def MulRank (A B : D.Ob) : Prop := (A * B).rk = A.rk * B.rk

private lemma MulRank.flip {A B : D.Ob} (h : MulRank A B) : MulRank B A := by
  have e := (iso_swap B A).rk_eq
  rw [src_swap, tgt_swap] at e
  exact e.trans (h.trans (mul_comm ..))

variable [D.Biexact]

private lemma MulRank.seq {B : D.Ob} {f g : D.Arr} (ex : ShortExact f g)
    (h : MulRank f.src B) (k : MulRank f.tgt B) : MulRank g.tgt B := by
  unfold MulRank at *
  have e := (ex.mul_id B).rk_eq
  rw [src_mul, tgt_mul, tgt_mul, src_id, tgt_id, h, k, ex.rk_eq, add_mul] at e
  exact add_left_cancel e.symm

private lemma MulRank.span [D.Reg] (j : C.Map D) [j.Spans] (A B : D.Ob)
    (h : ∀ X, j.Dom X → ∀ i : D.Arr, i.tgt = j.ob X → i.Mono → MulRank i.src B) :
    MulRank A B := by
  obtain ⟨X,d,P,i,p,⟨rfl,t⟩,mi,⟨s,rfl⟩,ep⟩ := j.presents A
  let k := p.src.incl p.ker
  have tk : k.tgt = i.src := (tgt_incl ..).trans s
  have ex : ShortExact k p :=
    ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., ep⟩
  apply MulRank.seq ex
  · exact h X d ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp i k)) t (mi.comp ex.mono tk)
  · rw [tk]
    exact h X d i t mi

private lemma mulRank_src [D.Rectangle] {i k : D.Arr} (mi : i.Mono) (mk : k.Mono) :
    MulRank i.src k.src ↔ len (i.im * k.im) = len i.im * len k.im := by
  rw [← im_mul, len_im, len_im, len_im, mi.len_eq, mk.len_eq, (mi.mul mk).len_eq, src_mul]
  rfl

end

variable [D.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [D.Tensor] [D.Rectangle] [D.Length] [D.Biexact]
  (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.LengthPreserving]
include j

omit [D.Ab] [D.Biexact] [j.Embeds] [j.Spans] in
private lemma product_image {X Y} (d : j.Dom X) (e : j.Dom Y)
    {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (j.cut U * j.cut V) = len (j.cut U) * len (j.cut V) := by
  have m : (j.split X Y).Mono := (j.splits.split_iso _ _ d e).mono
  have s : (j.split X Y).src = j.ob (X * Y) := (j.splits.split_on X Y).src
  have dom := j.splits.dom_mul d e
  have le := Cut.mul_le_full hu hv
  rw [← Map.Rect.split_cut X Y d e U V hu hv, m.len_map (s ▸ j.cut_le_full dom le),
    j.len_cut dom le, Cut.len_mul hu hv, j.len_cut d hu, j.len_cut e hv]

private lemma product_rank (A B : D.Ob) : MulRank A B := by
  apply MulRank.span j
  intro X d i ti mi
  apply MulRank.flip
  apply MulRank.span j
  intro Y e k tk mk
  apply MulRank.flip
  obtain ⟨U,hu,u⟩ := Map.CutSurj.cut_surj X d i.im (ti ▸ i.im_le_full)
  obtain ⟨V,hv,v⟩ := Map.CutSurj.cut_surj Y e k.im (tk ▸ k.im_le_full)
  rw [mulRank_src mi mk, ← u, ← v]
  exact product_image j d e hu hv

lemma product_length : D.ProductLength where
  len_one := by
    have h := j.splits.unit_iso.rk_eq.symm
    rw [j.splits.unit_on.src, j.splits.unit_on.tgt, j.rk_ob j.splits.dom_one, rk_one (C := C)] at h
    rw [← Rectangle.full_one]
    exact h
  len_mul hu hv := by
    rw [← im_incl hu, ← im_incl hv, ← mulRank_src (mono_incl ..) (mono_incl ..)]
    exact product_rank j _ _

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelProduct

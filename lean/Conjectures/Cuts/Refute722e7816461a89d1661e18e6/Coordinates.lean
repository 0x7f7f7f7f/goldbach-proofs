import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.LitCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.C07PhaseV
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.CohNeutralInst
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM definitions from the frozen BSD spine and its verified dependencies. -/

noncomputable section
namespace Conjectures.Bsd.Front709.Labels

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR (len)

theorem full_zero (C : Sheet) : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective (C := C) C.fiber_zero

section Tensor
variable {C : Sheet} [C.Ab] [C.StrictZero] [C.Tensor] [C.Rectangle]

theorem zero_tensor (X : C.Ob) : (0 : C.Ob) * X = 0 := by
  apply StrictZero.eq_zero
  rw [Rectangle.full_mul, full_zero, Rectangle.bot_mul]

theorem tensor_zero (X : C.Ob) : X * (0 : C.Ob) = 0 := by
  apply StrictZero.eq_zero
  rw [Rectangle.full_mul, full_zero, Rectangle.mul_bot]

end Tensor

section Tag
variable {C : Sheet}

theorem tag_commute [C.Tensor] [C.Tag] (X Y : C.Ob) {r s : ℝ} (h : r ≠ s) :
    X.tag r * Y.tag s = Y.tag s * X.tag r := by
  have e : (X.tag r).swap (Y.tag s) = (X.tag r * Y.tag s).id :=
    Tag.apart X Y h
  exact (congrArg Arr.tgt e).symm.trans (Tensor.braid_on (X.tag r) (Y.tag s)).tgt

variable [C.Ab] [C.StrictZero] [C.Length] [C.Ranked]

theorem len_full_zero (X : C.Ob) : len X.full = 0 ↔ X = 0 := by
  constructor
  · intro e
    apply StrictZero.eq_zero
    symm
    exact (bot_le (a := X.full)).eq_or_lt.resolve_right fun h =>
      (Ranked.strict h).ne (Cut.len_bot.trans e.symm)
  · rintro rfl
    rw [full_zero, Cut.len_bot]

theorem tensor_zero_iff [C.Tensor] [C.Rectangle] [C.ProductLength] (X Y : C.Ob) :
    X * Y = 0 ↔ X = 0 ∨ Y = 0 := by
  rw [← len_full_zero (X * Y), Rectangle.full_mul,
    ProductLength.len_mul (X := X) (Y := Y) le_rfl le_rfl, mul_eq_zero,
    len_full_zero X, len_full_zero Y]

theorem tag_zero_iff [C.Tensor] [C.Tag] (X : C.Ob) (t : ℝ) : X.tag t = 0 ↔ X = 0 := by
  let f := X.enter t
  have onF : f.On X (X.tag t) := Tag.enter_on X t
  have isoF : f.Iso := Tag.enter_iso X t
  have hk : f.ker = ⊥ := isoF.1
  have hi : f.im = f.tgt.full := isoF.2
  have e : len f.im + len (f.src.full ⊓ f.ker) = len f.src.full :=
    f.len_map_add le_rfl
  rw [hi, hk, inf_bot_eq, Cut.len_bot, add_zero, onF.src, onF.tgt] at e
  rw [← len_full_zero (X.tag t), ← len_full_zero X, e]

end Tag

/-- Only the fibre over the zero object is forced to be a singleton. -/
structure Label (C : Sheet) where
  obj : C.Ob
  val : Multiset ℝ
  clean : obj = 0 → val = 0

namespace Label
variable {C : Sheet}

theorem same {a b : Label C} (ho : a.obj = b.obj) (hv : a.val = b.val) : a = b := by
  cases a
  cases b
  cases ho
  cases hv
  rfl

def pack (X : C.Ob) (m : Multiset ℝ) : Label C := by
  classical
  exact ⟨X, if X = 0 then 0 else m, fun h => if_pos h⟩

theorem read_pack {X : C.Ob} (h : X ≠ 0) (m : Multiset ℝ) : (pack X m).val = m := by
  classical
  exact if_neg h

theorem over_zero {a b : Label C} (ha : a.obj = 0) (hb : b.obj = 0) : a = b :=
  same (ha.trans hb.symm) ((a.clean ha).trans (b.clean hb).symm)

theorem pack_self (a : Label C) : pack a.obj a.val = a := by
  by_cases h : a.obj = 0
  · apply over_zero <;> exact h
  · apply same
    · rfl
    · exact read_pack h a.val

variable [C.Ab] [C.StrictZero] [C.Tensor] [C.Rectangle]

instance : Monoid (Label C) where
  one := ⟨1, 0, fun _ => rfl⟩
  mul a b := pack (a.obj * b.obj) (a.val + b.val)
  one_mul a := by
    change pack (1 * a.obj) (0 + a.val) = a
    rw [one_mul, zero_add, pack_self]
  mul_one a := by
    change pack (a.obj * 1) (a.val + 0) = a
    rw [mul_one, add_zero, pack_self]
  mul_assoc a b c := by
    change pack (a.obj * b.obj * c.obj) ((pack (a.obj * b.obj) (a.val + b.val)).val + c.val) =
      pack (a.obj * (b.obj * c.obj)) (a.val + (pack (b.obj * c.obj) (b.val + c.val)).val)
    rw [mul_assoc]
    by_cases h : a.obj * (b.obj * c.obj) = 0
    · apply over_zero <;> exact h
    have hab : a.obj * b.obj ≠ 0 := by
      intro e
      apply h
      rw [← mul_assoc, e, zero_tensor]
    have hbc : b.obj * c.obj ≠ 0 := by
      intro e
      apply h
      rw [e, tensor_zero]
    rw [read_pack hab, read_pack hbc, add_assoc]

theorem commute_of_obj {a b : Label C} (h : a.obj * b.obj = b.obj * a.obj) : Commute a b := by
  change pack (a.obj * b.obj) (a.val + b.val) = pack (b.obj * a.obj) (b.val + a.val)
  rw [h, add_comm]

end Label

open Label

def cover (C : Sheet) [C.Ab] [C.StrictZero] [C.Tensor] [C.Rectangle] [C.Tag] :
    C.Shape where
  Lab := Label C
  obj := Label.obj
  monoid := inferInstanceAs (Monoid (Label C))
  zero := pack (0 : C.Ob) 0
  plus a b := pack (HasPlus.plus a.obj b.obj) (a.val + b.val)
  tag a t := pack (a.obj.tag t) (a.val + {t})
  sub a u := pack (a.obj.sub u) a.val
  quot a u := pack (a.obj.quot u) a.val
  obj_one := rfl
  obj_mul _ _ := rfl
  obj_zero := rfl
  obj_plus _ _ := rfl
  obj_tag _ _ := rfl
  obj_sub _ _ := rfl
  obj_quot _ _ := rfl
  eq_zero a h := by
    apply over_zero
    · exact h
    · rfl
  commute_tag := by
    intro a b r s h
    apply commute_of_obj
    exact tag_commute a.obj b.obj h
  sub_inf a u := by
    change pack (a.obj.sub (u ⊓ a.obj.full)) a.val = pack (a.obj.sub u) a.val
    simp only [Ob.sub, Ob.incl, inf_assoc, inf_idem]
  quot_inf a u := by
    change pack (a.obj.quot (u ⊓ a.obj.full)) a.val = pack (a.obj.quot u) a.val
    simp only [Ob.quot, Ob.proj, inf_assoc, inf_idem]
  sub_full a := by
    change pack (a.obj.incl a.obj.full).src a.val = a
    rw [StrictZero.incl_full]
    exact pack_self a
  quot_bot a := by
    change pack (a.obj.proj ⊥).tgt a.val = a
    rw [StrictZero.proj_bot]
    exact pack_self a

structure Laws (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] (L : C.Ob → Multiset ℝ) : Prop where
  zero : L 0 = 0
  one : L 1 = 0
  mul (X Y : C.Ob) : X * Y ≠ 0 → L (X * Y) = L X + L Y
  tag (X : C.Ob) (t : ℝ) : X ≠ 0 → L (X.tag t) = L X + {t}
  plus (X Y : C.Ob) : HasPlus.plus X Y ≠ 0 → L (HasPlus.plus X Y) = L X + L Y
  sub (X : C.Ob) (u : C.Cut) : X.sub u ≠ 0 → L (X.sub u) = L X
  quot (X : C.Ob) (u : C.Cut) : X.quot u ≠ 0 → L (X.quot u) = L X

theorem exists_labels (W : Coh) [W.Core] : ∃ L : W.G.Ob → Multiset ℝ, Laws W.G L := by
  have surj : Function.Surjective (cover W.G).obj := fun X => ⟨pack X 0, rfl⟩
  obtain ⟨l, hs⟩ := FreeShape.split (cover W.G) surj
  let f : W.G.Ob → Label W.G := l
  have proj (X : W.G.Ob) : (f X).obj = X := hs.obj X
  have read (X : W.G.Ob) (h : X ≠ 0) (Y : W.G.Ob) (m : Multiset ℝ)
      (e : f X = pack Y m) : (f X).val = m := by
    have hy : Y = X := (congrArg Label.obj e).symm.trans (proj X)
    rw [e]
    exact read_pack (fun he => h (hy.symm.trans he)) m
  refine ⟨fun X => (f X).val, ?_⟩
  constructor
  · exact (f 0).clean (proj 0)
  · exact congrArg Label.val (show f 1 = (1 : Label W.G) from hs.one)
  · intro X Y h
    exact read (X * Y) h ((f X).obj * (f Y).obj) ((f X).val + (f Y).val) (hs.mul X Y)
  · intro X t h
    exact read (X.tag t) (mt (tag_zero_iff X t).mp h) ((f X).obj.tag t)
      ((f X).val + ({t} : Multiset ℝ)) (hs.tag X t)
  · intro X Y h
    exact read (HasPlus.plus X Y) h (HasPlus.plus (f X).obj (f Y).obj)
      ((f X).val + (f Y).val) (hs.plus X Y)
  · intro X u h
    exact read (X.sub u) h ((f X).obj.sub u) (f X).val (hs.sub X u)
  · intro X u h
    exact read (X.quot u) h ((f X).obj.quot u) (f X).val (hs.quot X u)

def L (W : Coh) [W.Core] : W.G.Ob → Multiset ℝ := Classical.choose (exists_labels W)

theorem laws (W : Coh) [W.Core] : Laws W.G (L W) := Classical.choose_spec (exists_labels W)

theorem Laws.prod {C : Sheet} [C.Ab] [C.StrictZero] [C.Tensor] [C.Rectangle] [C.Tag]
    {L : C.Ob → Multiset ℝ} (h : Laws C L) (xs : List C.Ob) (hn : xs.prod ≠ 0) :
    L xs.prod = (xs.map L).sum := by
  induction xs with
  | nil => exact h.one
  | cons X xs ih =>
    rw [List.prod_cons] at hn
    have ht : xs.prod ≠ 0 := by
      intro e
      apply hn
      rw [e, tensor_zero]
    rw [List.prod_cons, h.mul X xs.prod hn, ih ht, List.map_cons, List.sum_cons]

section Applications

/-- No restriction on the labels occurring in the common left factor. -/
theorem Laws.cancel_left {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]
    {l : C.Ob → Multiset ℝ} (h : Laws C l) {A X Y : C.Ob}
    (hn : A * X ≠ 0) (e : A * X = A * Y) : l X = l Y := by
  have hy : A * Y ≠ 0 := fun he => hn (e.trans he)
  have q := congrArg l e
  rw [h.mul A X hn, h.mul A Y hy] at q
  exact add_left_cancel q

theorem Laws.separate {C : Sheet} [C.Ab] [C.StrictZero] [C.Tensor] [C.Rectangle] [C.Tag]
    {l : C.Ob → Multiset ℝ} (h : Laws C l) {A B D Y : C.Ob} {t : ℝ}
    (hb : t ∈ l B) (hy : t ∉ l Y) (hn : A * B * D ≠ 0) : A * B * D ≠ A * Y := by
  intro he
  rw [mul_assoc] at hn he
  have hbd : B * D ≠ 0 := fun e => hn (by rw [e, tensor_zero])
  have q := h.cancel_left hn he
  apply hy
  rw [← q, h.mul B D hbd]
  exact Multiset.mem_add.mpr (Or.inl hb)

theorem eta_tag {W : Coh} [W.Core] (X : W.C.Ob) (t : ℝ) :
    W.η.ob (X.tag t) = (W.η.ob X).tag t := by
  have he : W.η.arr (X.enter t) = (W.η.ob X).enter t :=
    Sheet.Map.StrictTag.enter (F := W.η) X t (Sheet.Map.Total.all _)
  have onX : (X.enter t).On X (X.tag t) := Tag.enter_on X t
  calc
    W.η.ob (X.tag t) = W.η.ob (X.enter t).tgt := congrArg W.η.ob onX.tgt.symm
    _ = (W.η.arr (X.enter t)).tgt := (W.η.tgt_arr _).symm
    _ = ((W.η.ob X).enter t).tgt := congrArg Arr.tgt he
    _ = (W.η.ob X).tag t := (Tag.enter_on (W.η.ob X) t).tgt

theorem eta_mul {W : Coh} [W.Core] (X Y : W.C.Ob) :
    W.η.ob (X * Y) = W.η.ob X * W.η.ob Y := by
  have he := Sheet.Map.StrictMul.split_id (F := W.η) X Y
    (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)
  exact (W.η.splits.split_on X Y).src.symm.trans (congrArg Arr.src he)

/-- Apply this to the label multisets of any countable family fixed before retagging. -/
theorem fresh {ι : Type*} [Countable ι] (F : ι → Multiset ℝ) :
    ∃ t : ℝ, ∀ i, t ∉ F i := by
  classical
  let U (i : ι) : Set ℝ := (F i).toFinset
  have hc : (⋃ i, U i).Countable :=
    Set.countable_iUnion fun i => (F i).toFinset.finite_toSet.countable
  by_contra h
  apply Set.not_countable_univ (α := ℝ)
  apply hc.mono
  intro t _
  by_contra ht
  apply h
  refine ⟨t, fun i hi => ht (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
  exact Multiset.mem_toFinset.mpr hi

end Applications

end Conjectures.Bsd.Front709.Labels
end

noncomputable section
namespace Conjectures.Bsd.Front709
open SeedC03 SeedC03.Sheet RadcomMegaC07C08

structure Relit (W : Coh) [o : Coords W] (a : ℝ) where
  nextLit : Lit W ⊤
  agrees : LitAgrees nextLit
  atom (k : ℕ) (n : ℕ → ℕ)
      (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) SeedC03.KB) :
    nextLit.obj (.atom k n e) = ((lit W).obj (.atom k n e)).tag a
  f : Mold → W.G.Arr
  g : Mold → W.G.Arr
  fon (X) : Arr.On (f X) (W.η.ob ((lit W).obj X)) (W.η.ob (nextLit.obj X))
  gon (X) : Arr.On (g X) (W.η.ob (nextLit.obj X)) (W.η.ob ((lit W).obj X))
  gf (X) : Arr.comp (g X) (f X) = (W.η.ob ((lit W).obj X)).id
  fg (X) : Arr.comp (f X) (g X) = (W.η.ob (nextLit.obj X)).id
  commute {X Y : Mold} (A : X.Mat Y) :
    Arr.comp (nextLit.map A) (f X) = Arr.comp (f Y) ((lit W).map A)

def Relit.coords {W : Coh} [o : Coords W] {a : ℝ} (c : Relit W a) : Coords W where
  toZonal := o.toZonal
  toCohLinear := o.toCohLinear
  coords := c.nextLit
  agrees := c.agrees

end Conjectures.Bsd.Front709
end

noncomputable section
namespace Conjectures.Bsd.Front709.Separation

open SeedEcTower RadcomMegaC07C08 SeedC03.Sheet
open SeedC03 (Coh)
open Labels
open scoped Quaternion

abbrev WidthAt (s : Finset ℕ) := {D : HMat ℕ // D.Width s}

theorem width_countable (s : Finset ℕ) (hs : ∀ i ∈ s, color i = .E) :
    Countable (WidthAt s) := by
  classical
  have hq (D : WidthAt s) (i j : s) : ∃ q : ℚ, (q : ℍ) = D.val i.val j.val := by
    have hx := D.property.allowed.mem i.val j.val
    rw [hs i.val i.property, Color.coeff_E] at hx
    exact hx
  let encode (D : WidthAt s) (i j : s) : ℚ := (hq D i j).choose
  refine Function.Injective.countable (f := encode) ?_
  intro A B h
  apply Subtype.ext
  apply HMat.ext_apply
  intro i j
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · let a : s := ⟨i, hi⟩
      let b : s := ⟨j, hj⟩
      exact (hq A a b).choose_spec.symm.trans
        ((congrArg (fun f : s → s → ℚ => (f a b : ℍ)) h).trans (hq B a b).choose_spec)
    · have hz (D : WidthAt s) : D.val i j = 0 := by
        by_contra n
        exact hj (D.property.on.2 n)
      exact (hz A).trans (hz B).symm
  · have hz (D : WidthAt s) : D.val i j = 0 := by
      by_contra n
      exact hi (D.property.on.1 n)
    exact (hz A).trans (hz B).symm

theorem fresh_two {W : Coh} [W.Core] {s : Finset ℕ} (hs : ∀ i ∈ s, color i = .E)
    (X Z : HMat ℕ → W.G.Ob) :
    ∃ a : ℝ, ∀ D : HMat ℕ, D.Width s → a ∉ L W (X D) ∧ a ∉ L W (Z D) := by
  letI : Countable (WidthAt s) := width_countable s hs
  obtain ⟨a, ha⟩ := fresh (fun D : WidthAt s => L W (X D.val) + L W (Z D.val))
  exact ⟨a, fun D h => not_or.mp (fun hm => ha ⟨D, h⟩ (Multiset.mem_add.mpr hm))⟩

section
variable {W : Coh} [W.Core]

theorem eta_tag (X : W.C.Ob) (b : ℝ) : W.η.ob (X.tag b) = (W.η.ob X).tag b := by
  have h := congrArg Arr.tgt
    (Map.StrictTag.enter (F := W.η) X b (Map.Total.all _))
  have u : (X.enter b).On X (X.tag b) := Tag.enter_on X b
  have v : ((W.η.ob X).enter b).On (W.η.ob X) ((W.η.ob X).tag b) :=
    Tag.enter_on _ _
  rwa [W.η.tgt_arr, u.tgt, v.tgt] at h

def Has (W : Coh) [W.Core] (a : ℝ) (X : W.G.Ob) : Prop :=
  X ≠ 0 → a ∈ L W X

variable {a : ℝ}

theorem enter_has (X : W.G.Ob) : Has W a (X.tag a) := by
  intro hx
  have hn : X ≠ 0 := mt (tag_zero_iff X a).mpr hx
  rw [(laws W).tag X a hn]
  exact Multiset.mem_add.mpr (.inr (by simp))

theorem Has.tag {X : W.G.Ob} (h : Has W a X) (b : ℝ) : Has W a (X.tag b) := by
  intro hx
  have hn : X ≠ 0 := mt (tag_zero_iff X b).mpr hx
  rw [(laws W).tag X b hn]
  exact Multiset.mem_add.mpr (.inl (h hn))

theorem Has.left {X : W.G.Ob} (h : Has W a X) (Y : W.G.Ob) : Has W a (Y * X) := by
  intro hne
  rw [(laws W).mul Y X hne]
  exact Multiset.mem_add.mpr (.inr (h (fun hx => hne (by rw [hx, tensor_zero]))))

theorem Has.right {X : W.G.Ob} (h : Has W a X) (Y : W.G.Ob) : Has W a (X * Y) := by
  intro hne
  rw [(laws W).mul X Y hne]
  exact Multiset.mem_add.mpr (.inl (h (fun hx => hne (by rw [hx, zero_tensor]))))

theorem Has.separate {X Z : W.G.Ob} (h : Has W a X) (hz : a ∉ L W Z) :
    X = 0 ∨ Z ≠ X := by
  by_cases u : X = 0
  · exact .inl u
  exact .inr (fun eq => hz (eq.symm ▸ h u))

theorem Has.separate_mul {X Z : W.G.Ob} (h : Has W a X) (hz : a ∉ L W Z)
    (Y : W.G.Ob) : Y * X = 0 ∨ Y * Z ≠ Y * X := by
  by_cases u : Y * X = 0
  · exact .inl u
  refine .inr fun eq => hz ?_
  rw [← (laws W).cancel_left u eq.symm]
  exact h (fun e => u (by rw [e, tensor_zero]))

end

section
variable {W : Coh} [o : Coords W]

def MarkedAtoms (W : Coh) [Coords W] (a : ℝ) : Prop :=
  ∀ (k : ℕ) (n : ℕ → ℕ)
    (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) SeedC03.KB),
    Has W a (W.η.ob ((lit W).obj (.atom k n e)))

theorem marked_atoms {a : ℝ} (c : Relit W a) : @MarkedAtoms W c.coords a := by
  intro k n e
  change Has W a (W.η.ob (c.nextLit.obj (.atom k n e)))
  rw [c.atom, eta_tag]
  exact enter_has _

theorem unary_has {a : ℝ} (h : MarkedAtoms W a) (t w : ℝ) :
    Has W a (W.η.ob (CohExt.unary W t w)) := by
  rw [CohExt.unary, eta_tag]
  exact Has.tag (h _ _ _) t

def frames (E : Curve) : WidthFrames (curveWorld E) := ⟨curveFrame E⟩

def defaultNorm (W : Coh) [W.Core] : HMat ℕ → W.C.Arr :=
  letI : Nonempty W.C.Arr := ⟨1⟩
  Classical.epsilon fun _ : HMat ℕ → W.C.Arr => False

def NormalOK (W : Coh) [Coords W] (E : Curve) : Prop :=
  ∃ e, ((frames E).blocks W).Normal e

theorem horiz_fail {E : Curve} (h : ¬ NormalOK W E) (D : HMat ℕ) :
    CohExt.horiz W E D = (defaultNorm W D).tgt := by
  letI : Nonempty W.C.Arr := ⟨1⟩
  have e : ((frames E).blocks W).Normal = (fun _ => False) := by
    funext f
    exact propext ⟨fun hf => h ⟨f, hf⟩, False.elim⟩
  exact congrArg (fun p : (HMat ℕ → W.C.Arr) → Prop => (Classical.epsilon p D).tgt) e

theorem horiz_has {a : ℝ} {E : Curve} (ha : MarkedAtoms W a) (h : NormalOK W E)
    {D : HMat ℕ} {s : Finset ℕ} (hw : D.Width s) (hp : D.PosDefOn s)
    (hs : s.Nonempty) (he : WidthBlocks.Whole D) :
    Has W a (W.η.ob (CohExt.horiz W E D)) := by
  let B := (frames E).blocks W
  have hn : B.Normal B.normalizer := Classical.epsilon_spec h
  have heq : CohExt.horiz W E D = (B.obj D).tag ↑(s.min' hs) := by
    change (B.normalizer D).tgt = _
    rw [hn.whole hw hp hs he]
    exact (Tag.enter_on _ _).tgt
  rw [heq, eta_tag]
  apply Has.tag
  exact ha _ _ _

end
end Conjectures.Bsd.Front709.Separation
end

/-!
Dyadic points on y² = x³ - x for the C06 group law.
A point of exact level i + 1 is constructed for every natural i.
-/

noncomputable section
namespace Conjectures.Bsd.Front709.Torsion

open RadcomC06Faithful
open WeierstrassCurve.Affine

/-- This is also the auxiliary curve of the second colour. -/
def E : SeedEcTower.Curve := ⟨-1, 0, by decide⟩

private def auxModel (K : Type*) [Field K] : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, -1, 0⟩

/-- Invert the duplication formula using two successive quadratic equations.
The nonzero condition keeps the eventual point off the vertical tangent locus. -/
private theorem halfX {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (u : K) :
    ∃ x : K, x ^ 3 - x ≠ 0 ∧ (x ^ 2 + 1) ^ 2 / (4 * (x ^ 3 - x)) = u := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 1) zero_lt_two
  let t := u + r
  have ht : t ^ 2 + 1 = 2 * u * t := by
    dsimp [t]
    linear_combination hr
  have ht0 : t ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 + 1) zero_lt_two
  let x := t + s
  have hx : x ^ 2 - 1 = 2 * t * x := by
    dsimp [x]
    linear_combination hs
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx
    norm_num at hx
  have hc : x ^ 3 - x = 2 * t * x ^ 2 := by
    linear_combination x * hx
  have hc0 : x ^ 3 - x ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht0) (pow_ne_zero 2 hx0)
  refine ⟨x, hc0, (div_eq_iff (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hc0)).mpr ?_⟩
  calc
    (x ^ 2 + 1) ^ 2 = (x ^ 2 - 1) ^ 2 + 4 * x ^ 2 := by ring
    _ = 4 * x ^ 2 * (t ^ 2 + 1) := by rw [hx]; ring
    _ = u * (4 * (x ^ 3 - x)) := by rw [ht, hc]; ring

private theorem halfPoint {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] (P : (auxModel K).Point) :
    ∃ Q : (auxModel K).Point, Q + Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some u v huv =>
    obtain ⟨x, hc, hval⟩ := halfX u
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) zero_lt_two
    have hy0 : y ≠ 0 := by
      intro he
      apply hc
      rw [← hy, he]
      norm_num
    have hn : y ≠ (auxModel K).negY x y := by
      intro he
      apply hy0
      apply CharZero.eq_neg_self_iff.mp
      simpa only [negY, auxModel, zero_mul, sub_zero] using he
    have hxy : (auxModel K).Nonsingular x y := by
      rw [nonsingular_iff, equation_iff]
      refine ⟨?_, Or.inr hn⟩
      simpa [auxModel, sub_eq_add_neg] using hy
    have num : x ^ 4 - (auxModel K).b₄ * x ^ 2 - 2 * (auxModel K).b₆ * x -
        (auxModel K).b₈ = (x ^ 2 + 1) ^ 2 := by
      simp [auxModel, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
    have den : 4 * x ^ 3 + (auxModel K).b₂ * x ^ 2 + 2 * (auxModel K).b₄ * x +
        (auxModel K).b₆ = 4 * (x ^ 3 - x) := by
      simp [auxModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring
    have hrep : (Point.some x y hxy + Point.some x y hxy).xRep =
        (Point.some u v huv).xRep := by
      rw [Point.xRep_add_self_of_Y_ne hxy hn, Point.xRep_some, num, den, hval]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with he | he
    · exact ⟨Point.some x y hxy, he⟩
    · exact ⟨-Point.some x y hxy, by rw [← neg_add, he, neg_neg]⟩

/-- The only group-theoretic inputs are halving and a nonzero point killed by two. -/
private theorem levelsOfHalves {A : Type*} [AddCommGroup A]
    (half : ∀ P : A, ∃ Q : A, Q + Q = P) (T : A) (hT : T ≠ 0) (h2 : T + T = 0) :
    ∃ f : ℕ ↪ A, ∀ i k : ℕ, (2 ^ k : ℕ) • f i = 0 ↔ i < k := by
  have pre : ∀ i : ℕ, ∃ P : A, (2 ^ i : ℕ) • P = T := by
    intro i
    induction i with
    | zero => exact ⟨T, by simp⟩
    | succ i ih =>
      obtain ⟨P, hP⟩ := ih
      obtain ⟨Q, hQ⟩ := half P
      exact ⟨Q, by rw [pow_succ, mul_smul, two_smul, hQ, hP]⟩
  choose p hp using pre
  have up {i k : ℕ} (hik : i ≤ k) {P : A} (h : (2 ^ i : ℕ) • P = 0) :
      (2 ^ k : ℕ) • P = 0 := by
    rw [← Nat.sub_add_cancel hik, pow_add, mul_smul, h, smul_zero]
  have hlevel (i k : ℕ) : (2 ^ k : ℕ) • p i = 0 ↔ i < k := by
    constructor
    · intro h
      exact lt_of_not_ge fun hki => hT ((hp i).symm.trans (up hki h))
    · intro hik
      apply up (show i + 1 ≤ k from hik)
      rw [pow_succ', mul_smul, hp i, two_smul, h2]
  have sep {i j : ℕ} (hij : i < j) : p i ≠ p j := by
    intro h
    have hz := (hlevel i j).mpr hij
    rw [h, hp j] at hz
    exact hT hz
  have inj : Function.Injective p := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (sep h hij).elim
    · exact h
    · exact (sep h hij.symm).elim
  exact ⟨⟨p, inj⟩, hlevel⟩

private theorem modelPoints (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] :
    ∃ f : ℕ ↪ (auxModel K).Point, ∀ i k : ℕ, (2 ^ k : ℕ) • f i = 0 ↔ i < k := by
  have h0 : (auxModel K).Nonsingular 0 0 := by
    rw [nonsingular_zero]
    simp [auxModel]
  refine levelsOfHalves (halfPoint (K := K)) (Point.some 0 0 h0) (Point.some_ne_zero h0) ?_
  apply Point.add_self_of_Y_eq
  simp [auxModel, negY]

/-- The first k points lie in grid 2^k, and all later points lie outside it. -/
theorem grid_points :
    ∃ f : ℕ ↪ curvePoint E, ∀ i k : ℕ, f i ∈ curveGrid E (2 ^ k) ↔ i < k := by
  classical
  change ∃ f : ℕ ↪ (curveWeier E SeedC03.KB).toAffine.Point,
    ∀ i k : ℕ, (2 ^ k : ℕ) • f i = 0 ↔ i < k
  have hw : (curveWeier E SeedC03.KB).toAffine = auxModel SeedC03.KB := by
    unfold RadcomC06Faithful.curveWeier RadcomC06Faithful.curveIntegral
    simp [E, WeierstrassCurve.toAffine, WeierstrassCurve.map, auxModel]
  rw [hw]
  exact modelPoints SeedC03.KB

theorem infinite_curveDyadic : Infinite (curveDyadic E) := by
  letI : AddCommGroup (curvePoint E) := curvePointAdd E
  obtain ⟨f, hf⟩ := grid_points
  have hm (i : ℕ) : f i ∈ curveDyadic E :=
    AddSubgroup.mem_iSup_of_mem (S := fun k : ℕ => curveGrid E (2 ^ k)) (i + 1)
      ((hf i (i + 1)).mpr (Nat.lt_succ_self i))
  refine Infinite.of_injective (fun i : ℕ => (⟨f i, hm i⟩ : curveDyadic E)) ?_
  intro i j h
  exact f.injective (congrArg Subtype.val h)

/-- Ready for finite families of labels of any requested size. -/
theorem dyadic_finset (n : ℕ) : ∃ s : Finset (curveDyadic E), s.card = n := by
  letI : Infinite (curveDyadic E) := infinite_curveDyadic
  exact Infinite.exists_subset_card_eq (curveDyadic E) n

theorem exists_infinite_curveDyadic :
    ∃ C : SeedEcTower.Curve, Infinite (curveDyadic C) :=
  ⟨E, infinite_curveDyadic⟩

end Conjectures.Bsd.Front709.Torsion
end

/-! Implementation of Relit. Only the preceding interface is shared with other branches. -/
noncomputable section
namespace Conjectures.Bsd.Front709.RelitImpl

open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR RadcomMegaC07C08

section Arrows
variable {C : Sheet}

/-- The graph of the inverse is already the image of the pair (s, id). -/
theorem inverse_exists {s : C.Arr} (hs : s.Iso) :
    ∃ t : C.Arr, t.On s.tgt s.src ∧ t.comp s = s.src.id ∧ s.comp t = s.tgt.id := by
  classical
  have sur : ∀ y : C.El, ∃ x ∈ s.src.full, s x = s.tgt.id y :=
    fun y => hs.2.surj (s.tgt.id_mem y)
  choose t ht hr using sur
  have hl (x : C.El) : t (s x) = s.src.id x := by
    apply hs.1.inj (ht _) (s.src.id_mem _)
    rw [hr, Ob.id_apply (s.apply_mem x), Arr.apply_id (f := s) rfl]
  have hp (y : C.El) : t (s.tgt.id y) = t y := by
    apply hs.1.inj (ht _) (ht _)
    rw [hr, hr y, Ob.id_apply (s.tgt.id_mem y)]
  let u : C.El →+ C.El := {
    toFun := t
    map_zero' := by
      have h := hl 0
      rw [map_zero, map_zero] at h
      exact h
    map_add' := fun x y => by
      apply hs.1.inj (ht _) (Cut.add_mem _ (ht x) (ht y))
      rw [hr, map_add, map_add, hr x, hr y]
  }
  have hu : u ∈ C.arrows s.tgt s.src := by
    refine C.graph_rule _ _ u hp ht ?_
    have e : (C.fiber s.tgt).map (C.inl s.tgt s.src + (C.inr s.tgt s.src).comp u) =
        (s.pair s.src.id).im.sg := by
      apply AddSubgroup.ext
      intro z
      change (∃ y ∈ s.tgt.full, s.tgt.zip s.src y (t y) = z) ↔
        (∃ x ∈ s.src.full, (s.pair s.src.id) x = z)
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨t y, ht y, ?_⟩
        rw [Arr.pair_apply (f := s) (g := s.src.id) rfl, Ob.tgt_id,
          hr, Ob.id_apply hy, Ob.id_apply (ht y)]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨s x, s.apply_mem x, ?_⟩
        rw [Arr.pair_apply (f := s) (g := s.src.id) rfl, Ob.tgt_id, hl]
    rw [e]
    exact (s.pair s.src.id).im.adm
  let v : C.Arr := ⟨s.tgt, s.src, u, hu⟩
  exact ⟨v, ⟨rfl, rfl⟩, Arr.extA _ _ rfl rfl hl, Arr.extA _ _ rfl rfl hr⟩

/-- Keep the actual arrows as data, even for objects outside the good locus. -/
structure Change (A B : C.Ob) where
  f : C.Arr
  g : C.Arr
  fon : f.On A B
  gon : g.On B A
  gf : g.comp f = A.id
  fg : f.comp g = B.id

namespace Change

variable {A A' B B' D D' : C.Ob}

def same (X : C.Ob) : Change X X where
  f := X.id
  g := X.id
  fon := ⟨rfl, rfl⟩
  gon := ⟨rfl, rfl⟩
  gf := Arr.comp_id (f := X.id) rfl
  fg := Arr.comp_id (f := X.id) rfl

def tag [C.Tensor] [C.Tag] (X : C.Ob) (a : ℝ) : Change X (X.tag a) :=
  let h : (X.enter a).On X (X.tag a) := Tag.enter_on X a
  let r := inverse_exists (s := X.enter a) (Tag.enter_iso X a)
  { f := X.enter a
    g := r.choose
    fon := h
    gon := ⟨r.choose_spec.1.src.trans h.tgt, r.choose_spec.1.tgt.trans h.src⟩
    gf := r.choose_spec.2.1.trans (congrArg Ob.id h.src)
    fg := r.choose_spec.2.2.trans (congrArg Ob.id h.tgt) }

/-- Change the indicated source without casting the arrows themselves. -/
def source {X : C.Ob} (h : X = A) (p : Change A A') : Change X A' where
  f := p.f
  g := p.g
  fon := ⟨p.fon.src.trans h.symm, p.fon.tgt⟩
  gon := ⟨p.gon.src, p.gon.tgt.trans h.symm⟩
  gf := p.gf.trans (congrArg Ob.id h.symm)
  fg := p.fg

lemma iso (p : Change A A') : p.f.Iso :=
  ⟨Arr.mono_of_left_inv (g := p.g) (p.gf.trans (congrArg Ob.id p.fon.src.symm)),
   Arr.epi_of_right_inv (g := p.g) (p.fg.trans (congrArg Ob.id p.fon.tgt.symm))⟩

lemma plus_retract {f g i j : C.Arr} (hf : f.On A A') (hg : g.On B B')
    (hi : i.On A' A) (hj : j.On B' B) (hif : i.comp f = A.id) (hjg : j.comp g = B.id) :
    (i.plus j).comp (f.plus g) = (A.plus B).id := by
  refine Arr.extA _ _ ?_ ?_ ?_
  · rw [Arr.src_comp, Arr.src_plus, hf.src, hg.src, Ob.src_id]
  · rw [Arr.tgt_comp, Arr.tgt_plus, hi.tgt, hj.tgt, Ob.tgt_id]
  · intro z
    rw [Arr.comp_apply, Arr.plus_apply i j, hi.src, hj.src, hi.tgt, hj.tgt,
      Arr.fst_plus_apply hf.tgt hg.tgt, Arr.snd_plus_apply hf.tgt hg.tgt,
      hf.src, hg.src, ← Arr.comp_apply i f, ← Arr.comp_apply j g, hif, hjg,
      Ob.zip_id_left, Ob.zip_id_right, Ob.zip_fst_snd]

def sum (p : Change A A') (q : Change B B') : Change (A.plus B) (A'.plus B') where
  f := p.f.plus q.f
  g := p.g.plus q.g
  fon := ⟨congrArg₂ Ob.plus p.fon.src q.fon.src, congrArg₂ Ob.plus p.fon.tgt q.fon.tgt⟩
  gon := ⟨congrArg₂ Ob.plus p.gon.src q.gon.src, congrArg₂ Ob.plus p.gon.tgt q.gon.tgt⟩
  gf := plus_retract p.fon q.fon p.gon q.gon p.gf q.gf
  fg := plus_retract p.gon q.gon p.fon q.fon p.fg q.fg

lemma on_mul [C.Tensor] {f g : C.Arr} (hf : f.On A A') (hg : g.On B B') :
    (f * g).On (A * B) (A' * B') := by
  constructor
  · rw [Tensor.src_mul, hf.src, hg.src]
  · rw [Tensor.tgt_mul, hf.tgt, hg.tgt]

def tensor [C.Tensor] (p : Change A A') (q : Change B B') :
    Change (A * B) (A' * B') where
  f := p.f * q.f
  g := p.g * q.g
  fon := on_mul p.fon q.fon
  gon := on_mul p.gon q.gon
  gf := by
    rw [← Tensor.comp_mul_comp (p.fon.tgt.trans p.gon.src.symm)
      (q.fon.tgt.trans q.gon.src.symm), p.gf, q.gf, Tensor.id_mul]
  fg := by
    rw [← Tensor.comp_mul_comp (p.gon.tgt.trans p.fon.src.symm)
      (q.gon.tgt.trans q.fon.src.symm), p.fg, q.fg, Tensor.id_mul]

lemma map_comp {E : Sheet} (F : C.Map E) [F.Total] {f g : C.Arr} (h : f.tgt = g.src) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) :=
  F.arr_comp' g f h (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

def via {E : Sheet} (F : C.Map E) [F.Total] (p : Change A A') :
    Change (F.ob A) (F.ob A') where
  f := F.arr p.f
  g := F.arr p.g
  fon := ⟨(F.src_arr _).trans (congrArg F.ob p.fon.src),
          (F.tgt_arr _).trans (congrArg F.ob p.fon.tgt)⟩
  gon := ⟨(F.src_arr _).trans (congrArg F.ob p.gon.src),
          (F.tgt_arr _).trans (congrArg F.ob p.gon.tgt)⟩
  gf := by
    rw [← map_comp F (p.fon.tgt.trans p.gon.src.symm), p.gf,
      F.arr_id' A (Map.Total.all _)]
  fg := by
    rw [← map_comp F (p.gon.tgt.trans p.fon.src.symm), p.fg,
      F.arr_id' A' (Map.Total.all _)]

def send (p : Change A A') (q : Change B B') (m : C.Arr) : C.Arr :=
  q.f.comp (m.comp p.g)

lemma send_on (p : Change A A') (q : Change B B') {m : C.Arr} (h : m.On A B) :
    (p.send q m).On A' B' :=
  q.fon.comp (h.comp p.gon)

lemma commute (p : Change A A') (q : Change B B') {m : C.Arr} (h : m.On A B) :
    (p.send q m).comp p.f = q.f.comp m := by
  rw [send, Arr.comp_assoc, Arr.comp_assoc, p.gf, Arr.comp_id h.src]

lemma send_eq (p : Change A A') (q : Change B B') {m n : C.Arr}
    (hn : n.src = A') (e : n.comp p.f = q.f.comp m) : p.send q m = n := by
  rw [send, ← Arr.comp_assoc, ← e, Arr.comp_assoc, p.fg, Arr.comp_id hn]

lemma send_id (p : Change A A') : p.send p A.id = A'.id := by
  rw [send, Arr.id_comp p.gon.tgt, p.fg]

lemma send_add (p : Change A A') (q : Change B B') {m n : C.Arr} (h : m.Par n) :
    p.send q (m + n) = p.send q m + p.send q n := by
  unfold send
  rw [Arr.add_comp h, Arr.comp_add q.f
    (show (m.comp p.g).Par (n.comp p.g) from ⟨rfl, h.tgt⟩)]

lemma send_comp (p : Change A A') (q : Change B B') (r : Change D D')
    {n m : C.Arr} (hn : n.On B D) (hm : m.On A B) :
    p.send r (n.comp m) = (q.send r n).comp (p.send q m) := by
  apply send_eq
  · exact (p.send_on q hm).src
  · rw [Arr.comp_assoc, p.commute q hm, ← Arr.comp_assoc (q.send r n) q.f,
      q.commute r hn, Arr.comp_assoc]

lemma send_len [C.Length] (p : Change A A') (q : Change B B') {m : C.Arr}
    (h : m.On A B) : len (p.send q m) = len m := by
  have he : p.g.Epi := Arr.epi_of_right_inv (g := p.f)
    (p.gf.trans (congrArg Ob.id p.gon.tgt.symm))
  exact (q.iso.1.len_comp ((h.comp p.gon).tgt.trans q.fon.src.symm)).trans
    (he.len_comp (p.gon.tgt.trans h.src.symm))

end Change
end Arrows

section GenericFibre
variable (W : Coh) [W.Strict]

lemma eta_one : W.η.ob 1 = 1 := by
  have h : W.η.unit.On (W.η.ob 1) 1 := W.η.splits.unit_on
  rw [Map.StrictMul.unit_one (F := W.η), ← Tensor.id_one (C := W.G)] at h
  exact h.src.symm

lemma eta_mul (A B : W.C.Ob) : W.η.ob (A * B) = W.η.ob A * W.η.ob B := by
  have h : (W.η.split A B).On (W.η.ob (A * B)) (W.η.ob A * W.η.ob B) :=
    W.η.splits.split_on A B
  rw [Map.StrictMul.split_id (F := W.η) A B (Map.Total.all _) (Map.Total.all _)] at h
  exact h.src.symm

lemma eta_tensor (f g : W.C.Arr) : W.η.arr (f * g) = W.η.arr f * W.η.arr g := by
  have h := Map.Sym.natural (F := W.η) f g (Map.Total.all f.src) (Map.Total.all f.tgt)
    (Map.Total.all g.src) (Map.Total.all g.tgt)
  change (W.η.arr f * W.η.arr g).comp (W.η.split f.src g.src) =
    (W.η.split f.tgt g.tgt).comp (W.η.arr (f * g)) at h
  have hs : (W.η.arr f * W.η.arr g).src = W.η.ob f.src * W.η.ob g.src := by
    rw [Tensor.src_mul, W.η.src_arr, W.η.src_arr]
  have ht : (W.η.arr (f * g)).tgt = W.η.ob f.tgt * W.η.ob g.tgt := by
    rw [W.η.tgt_arr, Tensor.tgt_mul, eta_mul]
  rw [Map.StrictMul.split_id (F := W.η) f.src g.src (Map.Total.all _) (Map.Total.all _),
    Map.StrictMul.split_id (F := W.η) f.tgt g.tgt (Map.Total.all _) (Map.Total.all _),
    Arr.comp_id hs, Arr.id_comp ht] at h
  exact h.symm

lemma eta_fst (A B : W.C.Ob) : W.η.arr (A.fst B) = (W.η.ob A).fst (W.η.ob B) :=
  Map.StrictAdd.fst (F := W.η) A B (Map.Total.all _) (Map.Total.all _)

lemma eta_snd (A B : W.C.Ob) : W.η.arr (A.snd B) = (W.η.ob A).snd (W.η.ob B) :=
  Map.StrictAdd.snd (F := W.η) A B (Map.Total.all _) (Map.Total.all _)

lemma eta_plus (A B : W.C.Ob) : W.η.ob (A.plus B) = (W.η.ob A).plus (W.η.ob B) :=
  (W.η.src_arr (A.fst B)).symm.trans (congrArg Arr.src (eta_fst W A B))

end GenericFibre

section Construction

variable {W : Coh} [W.Strict] (L : Lit W ⊤) (a : ℝ)

def obj : Mold → W.C.Ob :=
  Mold.rec (L.obj 1) (L.obj .block) (fun k n e => (L.obj (.atom k n e)).tag a)
    (fun _ _ U V => U.plus V) (fun _ _ U V => U * V)

def path : (X : Mold) → Change (L.obj X) (obj L a X) :=
  Mold.rec (motive := fun X => Change (L.obj X) (obj L a X))
    (Change.same (L.obj 1)) (Change.same (L.obj .block))
    (fun k n e => Change.tag (L.obj (.atom k n e)) a)
    (fun X Y p q => Change.source (L.obj_add X Y) (p.sum q))
    (fun X Y p q => Change.source (L.obj_mul X Y) (p.tensor q))

def view (X : Mold) : Change (W.η.ob (L.obj X)) (W.η.ob (obj L a X)) :=
  Change.via W.η (path L a X)

lemma obj_one : obj L a 1 = 1 := L.obj_one

lemma obj_mul (X Y : Mold) : W.η.ob (obj L a (X * Y)) =
    W.η.ob (obj L a X) * W.η.ob (obj L a Y) :=
  eta_mul W (obj L a X) (obj L a Y)

lemma f_one : (view L a 1).f = 1 := by
  change W.η.arr (L.obj 1).id = 1
  rw [W.η.arr_id' (L.obj 1) (Map.Total.all _), L.obj_one, eta_one, Tensor.id_one]

lemma f_mul (X Y : Mold) : (view L a (X * Y)).f = (view L a X).f * (view L a Y).f :=
  eta_tensor W (path L a X).f (path L a Y).f

lemma g_mul (X Y : Mold) : (view L a (X * Y)).g = (view L a X).g * (view L a Y).g :=
  eta_tensor W (path L a X).g (path L a Y).g

lemma neutral {X : Mold} (h : X.Good ⊤) : W.Neutral (obj L a X) :=
  neutral_of_iso (path L a X).fon (path L a X).iso (L.neutral h)

/-- The formula is used even when A is not global. -/
def send {X Y : Mold} (A : X.Mat Y) : W.G.Arr :=
  (view L a X).send (view L a Y) (L.map A)

lemma send_on {X Y : Mold} (A : X.Mat Y) :
    (send L a A).On (W.η.ob (obj L a X)) (W.η.ob (obj L a Y)) :=
  (view L a X).send_on (view L a Y) (L.map_on A)

lemma send_ten {X Y Z T : Mold} {A : X.Mat Y} {B : Z.Mat T}
    (h : A.Global ⊤) (k : B.Global ⊤) :
    send L a (A.ten B) = send L a A * send L a B := by
  unfold send Change.send
  have u : ((L.map A).comp (view L a X).g).tgt = (view L a Y).f.src :=
    (L.map_on A).tgt.trans (view L a Y).fon.src.symm
  have v : ((L.map B).comp (view L a Z).g).tgt = (view L a T).f.src :=
    (L.map_on B).tgt.trans (view L a T).fon.src.symm
  rw [L.map_ten h k, f_mul, g_mul, Tensor.comp_mul_comp u v,
    Tensor.comp_mul_comp ((view L a X).gon.tgt.trans (L.map_on A).src.symm)
      ((view L a Z).gon.tgt.trans (L.map_on B).src.symm)]

lemma fst_square (X Y : Mold) :
    ((W.η.ob (obj L a X)).fst (W.η.ob (obj L a Y))).comp (view L a (X + Y)).f =
      (view L a X).f.comp ((W.η.ob (L.obj X)).fst (W.η.ob (L.obj Y))) := by
  let p := path L a X
  let q := path L a Y
  have hl : (p.f.plus q.f).tgt = ((obj L a X).fst (obj L a Y)).src :=
    congrArg₂ Ob.plus p.fon.tgt q.fon.tgt
  have hr : ((L.obj X).fst (L.obj Y)).tgt = p.f.src := p.fon.src.symm
  rw [← eta_fst W, ← eta_fst W]
  change (W.η.arr ((obj L a X).fst (obj L a Y))).comp (W.η.arr (p.f.plus q.f)) =
    (W.η.arr p.f).comp (W.η.arr ((L.obj X).fst (L.obj Y)))
  rw [← Change.map_comp W.η hl, ← Change.map_comp W.η hr, Arr.fst_plus p.fon.tgt q.fon.tgt,
    p.fon.src, q.fon.src]

lemma snd_square (X Y : Mold) :
    ((W.η.ob (obj L a X)).snd (W.η.ob (obj L a Y))).comp (view L a (X + Y)).f =
      (view L a Y).f.comp ((W.η.ob (L.obj X)).snd (W.η.ob (L.obj Y))) := by
  let p := path L a X
  let q := path L a Y
  have hl : (p.f.plus q.f).tgt = ((obj L a X).snd (obj L a Y)).src :=
    congrArg₂ Ob.plus p.fon.tgt q.fon.tgt
  have hr : ((L.obj X).snd (L.obj Y)).tgt = q.f.src := q.fon.src.symm
  rw [← eta_snd W, ← eta_snd W]
  change (W.η.arr ((obj L a X).snd (obj L a Y))).comp (W.η.arr (p.f.plus q.f)) =
    (W.η.arr q.f).comp (W.η.arr ((L.obj X).snd (L.obj Y)))
  rw [← Change.map_comp W.η hl, ← Change.map_comp W.η hr, Arr.snd_plus p.fon.tgt q.fon.tgt,
    p.fon.src, q.fon.src]

lemma send_swap {X Y : Mold} (h : X.Good ⊤) (k : Y.Good ⊤) :
    send L a (X.swap Y) = (W.η.ob (obj L a X)).swap (W.η.ob (obj L a Y)) := by
  unfold send
  rw [L.map_swap h k]
  apply Change.send_eq
  · exact (Tensor.braid_on (W.η.ob (obj L a X)) (W.η.ob (obj L a Y))).src.trans
      (obj_mul L a X Y).symm
  · rw [f_mul, f_mul]
    have e := Tensor.braid_nat (view L a X).f (view L a Y).f
    rw [(view L a X).fon.tgt, (view L a Y).fon.tgt,
        (view L a X).fon.src, (view L a Y).fon.src] at e
    exact e

lemma send_lunit {X : Mold} (h : X.Good ⊤) :
    send L a X.lunit = (W.η.ob (obj L a X)).id := by
  unfold send
  rw [L.map_lunit h]
  apply Change.send_eq
  · rw [Ob.src_id, obj_mul, obj_one, eta_one, one_mul]
  · rw [f_mul, f_one, one_mul, Arr.id_comp (view L a X).fon.tgt,
      Arr.comp_id (view L a X).fon.src]

lemma send_runit {X : Mold} (h : X.Good ⊤) :
    send L a X.runit = (W.η.ob (obj L a X)).id := by
  unfold send
  rw [L.map_runit h]
  apply Change.send_eq
  · rw [Ob.src_id, obj_mul, obj_one, eta_one, mul_one]
  · rw [f_mul, f_one, mul_one, Arr.id_comp (view L a X).fon.tgt,
      Arr.comp_id (view L a X).fon.src]

lemma send_assoc {X Y Z : Mold} (h : X.Good ⊤) (k : Y.Good ⊤) (l : Z.Good ⊤) :
    send L a (X.assoc Y Z) =
      (W.η.ob (obj L a X) * W.η.ob (obj L a Y) * W.η.ob (obj L a Z)).id := by
  unfold send
  rw [L.map_assoc h k l]
  apply Change.send_eq
  · rw [Ob.src_id, obj_mul, obj_mul]
  · have u := Change.on_mul (Change.on_mul (view L a X).fon (view L a Y).fon)
        (view L a Z).fon
    simp only [f_mul]
    rw [← mul_assoc (view L a X).f (view L a Y).f (view L a Z).f,
      Arr.id_comp u.tgt, Arr.comp_id u.src]

def reading : Reading W (Mold.Good ⊤) (fun A => A.Global ⊤) where
  obj := obj L a
  obj_one := obj_one L a
  obj_add _ _ := rfl
  obj_mul _ _ := rfl
  neutral := neutral L a
  map := send L a
  map_on := send_on L a
  map_id {X} h := by
    unfold send
    rw [L.map_id h, Change.send_id]
  map_add {X Y A B} h k := by
    unfold send
    rw [L.map_add h k]
    exact (view L a X).send_add (view L a Y) ((L.map_on A).par (L.map_on B))
  map_comp {X Y Z B A} h k := by
    unfold send
    rw [L.map_comp h k]
    exact Change.send_comp (view L a X) (view L a Y) (view L a Z) (L.map_on B) (L.map_on A)
  map_ten := send_ten L a
  map_fst {X Y} h k e := by
    unfold send
    rw [L.map_fst h k e]
    apply Change.send_eq
    · exact (eta_plus W (obj L a X) (obj L a Y)).symm
    · exact fst_square L a X Y
  map_snd {X Y} h k e := by
    unfold send
    rw [L.map_snd h k e]
    apply Change.send_eq
    · exact (eta_plus W (obj L a X) (obj L a Y)).symm
    · exact snd_square L a X Y
  map_swap := send_swap L a
  map_lunit := send_lunit L a
  map_runit := send_runit L a
  map_assoc := send_assoc L a
  ultra := L.ultra
  ultra_le := L.ultra_le
  rank {X Y A} h := by
    have e : len (send L a A) = len (L.map A) :=
      (view L a X).send_len (view L a Y) (L.map_on A)
    rw [e]
    exact L.rank h

lemma integral {X Y : Mold} {A : X.Mat Y} {d : Bill} (h : A.Good ⊤)
    (hd : d.Over ⊤) (hp : Budget.Pays d (Budget.entries A)) :
    W.Integral (obj L a X) (L.line d * obj L a Y) (send L a A) := by
  have line := L.isLine hd
  refine ⟨(neutral L a h.src).bundle, line.bundle.mul (neutral L a h.tgt).bundle, ?_, ?_⟩
  · rw [eta_mul, line.eta, one_mul]
    exact send_on L a A
  · obtain ⟨m, hm, e⟩ := (L.integral h hd hp).lift
    let p := path L a X
    let q := path L a Y
    have u : ((L.line d).id * q.f).On (L.line d * L.obj Y) (L.line d * obj L a Y) :=
      Change.on_mul (Arr.on_self (L.line d).id) q.fon
    refine ⟨((L.line d).id * q.f).comp (m.comp p.g), u.comp (hm.comp p.gon), ?_⟩
    have mid : (m.comp p.g).tgt = ((L.line d).id * q.f).src := hm.tgt.trans u.src.symm
    change W.η.arr (((L.line d).id * q.f).comp (m.comp p.g)) =
      (W.η.arr q.f).comp ((L.map A).comp (W.η.arr p.g))
    rw [Change.map_comp W.η mid, Change.map_comp W.η (p.gon.tgt.trans hm.src.symm),
      eta_tensor, W.η.arr_id' (L.line d) (Map.Total.all _), line.eta, Tensor.id_one, one_mul, e]

def nextLit : Lit W ⊤ where
  toReading := reading L a
  toTwist := L.toTwist
  integral := integral L a

lemma send_one (A : (1 : Mold).Mat 1) : send L a A = L.map A := by
  change (W.η.arr (L.obj 1).id).comp ((L.map A).comp (W.η.arr (L.obj 1).id)) = _
  rw [W.η.arr_id' (L.obj 1) (Map.Total.all _), Arr.comp_id (L.map_on A).src,
    Arr.id_comp (L.map_on A).tgt]

end Construction

section Coordinates

variable (W : Coh) [o : Coords W] (a : ℝ)

lemma agrees : LitAgrees (nextLit (lit W) a) where
  line := o.agrees.line
  project := o.agrees.project
  scalar x := (send_one (lit W) a (Mold.num (fun _ => x))).trans (o.agrees.scalar x)

def relit : Relit W a where
  nextLit := nextLit (lit W) a
  agrees := agrees W a
  atom _ _ _ := rfl
  f X := (view (lit W) a X).f
  g X := (view (lit W) a X).g
  fon X := (view (lit W) a X).fon
  gon X := (view (lit W) a X).gon
  gf X := (view (lit W) a X).gf
  fg X := (view (lit W) a X).fg
  commute {X Y} A := (view (lit W) a X).commute (view (lit W) a Y) ((lit W).map_on A)

theorem relit_nonempty : Nonempty (Relit W a) := ⟨relit W a⟩

end Coordinates
end Conjectures.Bsd.Front709.RelitImpl
end

noncomputable section
namespace Conjectures.Bsd.Front709.MoveDB

open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04
open RadcomC06Faithful RadcomMegaC07C08 RadcomMegaC07C08.PacketRFExt
open SpineP677

section Rectangles

variable {C : Sheet} {ι : Type*}

private theorem meet_ins [DecidableEq ι] (U : C.Cut) {S : Finset ι} {i : ι}
    (hi : i ∉ S) (H : ι → C.Cut) :
    fmeet U (insert i S) H = H i ⊓ fmeet U S H :=
  Finset.fold_insert hi

private theorem meet_le_start (U : C.Cut) (S : Finset ι) (H : ι → C.Cut) :
    fmeet U S H ≤ U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fmeet]
  | @insert i S hi ih =>
    rw [meet_ins U hi H]
    exact inf_le_right.trans ih

private theorem image_meet {d : C.Arr} (hd : d.Mono)
    (U : C.Cut) (S : Finset ι) (H : ι → C.Cut) :
    d.map (fmeet U S H) = fmeet (d.map U) S (fun i => d.map (H i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fmeet]
  | @insert i S hi ih =>
    rw [meet_ins U hi H, meet_ins (d.map U) hi (fun k => d.map (H k)),
      Arr.Mono.map_inf hd, ih]

variable [C.Tensor] [C.Rectangle]

/-- The first projection is an identity only on cuts supported on X. -/
private theorem map_piece (X : C.Ob) (j : C.Arr) {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ j.src.full) :
    (X.id * j).map (U * V) = U * j.map V := by
  rw [Rectangle.map_mul (f := X.id) (g := j) (show U ≤ X.id.src.full from hu) hv,
    Ob.map_id, inf_eq_left.mpr hu]

variable [C.Length]

private def cost (X Y : C.Ob) (U : C.Cut) (S : Finset ι) (V H : ι → C.Cut) : ℝ :=
  (X * Y).rk - len (fmeet (U * Y.full) S (fun i => obCross X Y (V i) (H i)))

variable [C.ProductLength]

private theorem rank_tensor (X Y : C.Ob) : (X * Y).rk = X.rk * Y.rk := by
  change len (X * Y).full = len X.full * len Y.full
  rw [Rectangle.full_mul]
  exact ProductLength.len_mul le_rfl le_rfl

variable [C.Ranked]

/-- Surjectivity follows on the full rectangle. Product length gives injectivity. -/
private theorem left_iso (X : C.Ob) {j : C.Arr} (hj : j.Iso) : (X.id * j).Iso := by
  have he : (X.id * j).Epi := by
    change (X.id * j).map (X.id * j).src.full = (X.id * j).tgt.full
    rw [Tensor.src_mul, Tensor.tgt_mul, Ob.src_id, Ob.tgt_id,
      Rectangle.full_mul X j.src, Rectangle.full_mul X j.tgt,
      map_piece X j (U := X.full) (V := j.src.full) le_rfl le_rfl]
    exact congrArg (fun V : C.Cut => X.full * V) (Arr.Epi.im hj.2)
  apply Arr.Epi.iso_of_le he
  exact le_of_eq (by
    rw [Tensor.src_mul, Tensor.tgt_mul, Ob.src_id, Ob.tgt_id,
      rank_tensor X j.src, rank_tensor X j.tgt, hj.rk_eq])

private theorem cost_map (X : C.Ob) {Y Z : C.Ob} {j : C.Arr}
    (onJ : Arr.On j Y Z) (hj : j.Iso) (U : C.Cut) (S : Finset ι)
    (V H : ι → C.Cut) (hu : U ≤ X.full) (hv : ∀ i, V i ≤ X.full)
    (hh : ∀ i, H i ≤ Y.full) :
    cost X Z U S V (fun i => j.map (H i)) = cost X Y U S V H := by
  have dIso := left_iso X hj
  have ds : (X.id * j).src = X * Y := by rw [Tensor.src_mul, Ob.src_id, onJ.src]
  have dt : (X.id * j).tgt = X * Z := by rw [Tensor.tgt_mul, Ob.tgt_id, onJ.tgt]
  have dr := dIso.rk_eq
  rw [ds, dt] at dr
  have allY : Y.full ≤ j.src.full := le_of_eq (congrArg Ob.full onJ.src.symm)
  have fullJ : j.map Y.full = Z.full := by
    rw [Arr.map_full onJ.src, Arr.Epi.im hj.2, onJ.tgt]
  have pre : (X.id * j).map (U * Y.full) = U * Z.full := by
    rw [map_piece X j hu allY, fullJ]
  have rect (i : ι) :
      (X.id * j).map (obCross X Y (V i) (H i)) = obCross X Z (V i) (j.map (H i)) := by
    unfold obCross
    rw [Arr.map_sup, map_piece X j (hv i) allY, fullJ,
      map_piece X j (U := X.full) le_rfl ((hh i).trans allY)]
  have support : fmeet (U * Y.full) S (fun i => obCross X Y (V i) (H i)) ≤
      (X.id * j).src.full := by
    refine (meet_le_start (U * Y.full) S (fun i => obCross X Y (V i) (H i))).trans ?_
    rw [ds, Rectangle.full_mul]
    apply sup_eq_right.mp
    rw [← Rectangle.sup_mul, sup_eq_right.mpr hu]
  have moved :
      (X.id * j).map (fmeet (U * Y.full) S (fun i => obCross X Y (V i) (H i))) =
      fmeet (U * Z.full) S (fun i => obCross X Z (V i) (j.map (H i))) := by
    rw [image_meet dIso.1, pre]
    exact congrArg (fmeet (U * Z.full) S) (funext rect)
  unfold cost
  rw [← moved, Arr.Mono.len_map dIso.1 support, dr]

end Rectangles

section Kernels

variable {W : Coh} [o : Coords W] {a : ℝ}

private theorem relit_iso (c : Relit W a) (X : Mold) : (c.f X).Iso := by
  refine ⟨Arr.mono_of_left_inv (g := c.g X) ?_, Arr.epi_of_right_inv (g := c.g X) ?_⟩
  · rw [(c.fon X).src]
    exact c.gf X
  · rw [(c.fon X).tgt]
    exact c.fg X

/-- This uses the commute field even when A is not Global. -/
theorem map_ker (c : Relit W a) {X Y : Mold} (A : X.Mat Y) :
    (c.nextLit.map A).ker = (c.f X).map ((lit W).map A).ker := by
  have m₁ : (c.f X).tgt = (c.nextLit.map A).src :=
    (c.fon X).tgt.trans (c.nextLit.map_on A).src.symm
  have m₂ : ((lit W).map A).tgt = (c.f Y).src :=
    ((lit W).map_on A).tgt.trans (c.fon Y).src.symm
  have h : (c.f X).comap (c.nextLit.map A).ker = ((lit W).map A).ker := by
    rw [← Arr.ker_comp m₁, c.commute A, Arr.Mono.ker_comp (relit_iso c Y).1 m₂]
  have hle : (c.nextLit.map A).ker ≤ (c.f X).tgt.full := by
    rw [m₁]
    exact Arr.ker_le_full _
  exact (Arr.Epi.map_comap (relit_iso c X).2 hle).symm.trans (congrArg (c.f X).map h)

end Kernels

section Jets

private abbrev PointTest (E : SeedEcTower.Curve) := DiagBound.Test (curveDyadic E)

/-- Keep the exact epsilon predicate and the same matrix type as CohExt.jet. -/
private def jetMatrix (E : SeedEcTower.Curve) (d : ℝ) (x : PointTest E) :
    (Mold.unary d).Mat (Mold.unary (min d x.z)) :=
  letI : Nonempty ((Mold.unary d).Mat (Mold.unary (min d x.z))) := ⟨0⟩
  Classical.epsilon (CohExt.CurveJet.JetSpec E d x.g.val (min d x.z))

private def rawHost {W : Coh} (L : Lit W ⊤) (d : ℝ) : W.G.Ob :=
  W.η.ob (L.obj (Mold.unary d))

private def rawJet {W : Coh} (L : Lit W ⊤) (E : SeedEcTower.Curve)
    (d : ℝ) (x : PointTest E) : W.G.Cut :=
  (L.map (jetMatrix E d x)).ker

private theorem rawJet_le {W : Coh} (L : Lit W ⊤) (E : SeedEcTower.Curve)
    (d : ℝ) (x : PointTest E) : rawJet L E d x ≤ (rawHost L d).full := by
  have h := (L.map (jetMatrix E d x)).ker_le_full
  rw [(L.map_on (jetMatrix E d x)).src] at h
  exact h

end Jets

section Packet

variable {W : Coh} [W.Here] {P : GoodSet} [RRegular W P] {E : SeedEcTower.Curve}
    (q : PacketRF W P E) (r : DBTest E)

private def resCut (h : ℝ) : W.G.Cut :=
  (W.η.arr ((PacketRFExt.rf q r.A).res r.B (r.B.band.box h) r.w)).ker

private def vert (x : PointTest E) : W.G.Cut :=
  resCut q r x.h ⊔ q.cut r.A r.B r.w r.v x.g x.y

private theorem resCut_le (h : ℝ) : resCut q r h ≤ (gS q r.A r.B r.w).full := by
  have hf : (PacketRFExt.rf q r.A).IsRF P :=
    ((rack W P).range (PacketRFExt.rf q r.A)).mp ⟨q.X r.A, rfl⟩
  have hs : ((PacketRFExt.rf q r.A).res r.B (r.B.band.box h) r.w).src =
      (PacketRFExt.rf q r.A).S r.B r.w :=
    ((hf.res_hom r.B (r.B.band.box h)).on r.w).src
  have hk := (W.η.arr ((PacketRFExt.rf q r.A).res r.B (r.B.band.box h) r.w)).ker_le_full
  rw [W.η.src_arr, hs] at hk
  exact hk

end Packet

section Prices

variable {W : Coh} [o : Coords W] {P : GoodSet} [reg : RRegular W P]
    {E : SeedEcTower.Curve} {q : PacketRF W P E} {s : Finset ℕ} {d : ℝ}
    {a : ℝ} {K : ℝ}

private theorem vert_le (hq : PacketCoreFixed q s d) (r : DBTest E)
    (hr : DBValidFixed r s) (x : PointTest E) :
    vert q r x ≤ (gS q r.A r.B r.w).full :=
  sup_le (resCut_le q r x.h) (hq.le hr.valid hr.row r.B r.w x.g x.y)

/-- Remove the outer enter 0 by comparing both sides to the cost before tagging. -/
private theorem price_raw (hq : PacketCoreFixed q s d) (r : DBTest E)
    (hr : DBValidFixed r s) :
    dbPrice q r = cost (gS q r.A r.B r.w) (rawHost (lit W) r.c) (resCut q r r.u)
      r.tests (vert q r) (rawJet (lit W) E r.c) := by
  let A := (lit W).obj (Mold.unary r.c)
  let e := W.η.arr (A.enter 0)
  have onE : Arr.On e (rawHost (lit W) r.c) (W.η.ob (A.tag 0)) := by
    have hon : Arr.On (A.enter 0) A (A.tag 0) := Tag.enter_on A 0
    exact ⟨(W.η.src_arr (A.enter 0)).trans (congrArg W.η.ob hon.src),
      (W.η.tgt_arr (A.enter 0)).trans (congrArg W.η.ob hon.tgt)⟩
  have isoE : e.Iso := by
    have he : e = (W.η.ob A).enter 0 :=
      SeedC03.Sheet.Map.StrictTag.enter (F := W.η) A 0 (SeedC03.Sheet.Map.Total.all _)
    rw [he]
    exact Tag.enter_iso _ _
  change cost (gS q r.A r.B r.w) (W.η.ob (A.tag 0)) (resCut q r r.u)
    r.tests (vert q r) (fun x => e.map (rawJet (lit W) E r.c x)) = _
  exact cost_map (gS q r.A r.B r.w) onE isoE (resCut q r r.u) r.tests
    (vert q r) (rawJet (lit W) E r.c) (resCut_le q r r.u)
    (vert_le hq r hr) (rawJet_le (lit W) E r.c)

/-- Exact transport of the DB price on each valid test, with q and r fixed. -/
theorem dbPrice_eq (c : Relit W a) (hq : PacketCoreFixed q s d)
    (r : DBTest E) (hr : DBValidFixed r s) :
    @PacketRFExt.dbPrice W c.coords P reg E q r = dbPrice q r := by
  have moveJet : rawJet c.nextLit E r.c =
      fun x => (c.f (Mold.unary r.c)).map (rawJet (lit W) E r.c x) :=
    funext fun x => map_ker c (jetMatrix E r.c x)
  have hnew := price_raw (o := c.coords) (reg := reg) (q := q) hq r hr
  calc
    @PacketRFExt.dbPrice W c.coords P reg E q r =
        cost (gS q r.A r.B r.w) (rawHost c.nextLit r.c) (resCut q r r.u)
          r.tests (vert q r) (rawJet c.nextLit E r.c) := hnew
    _ = cost (gS q r.A r.B r.w) (rawHost (lit W) r.c) (resCut q r r.u)
          r.tests (vert q r) (rawJet (lit W) E r.c) := by
      rw [moveJet]
      exact cost_map (gS q r.A r.B r.w) (c.fon (Mold.unary r.c))
        (relit_iso c (Mold.unary r.c)) (resCut q r r.u) r.tests
        (vert q r) (rawJet (lit W) E r.c)
        (resCut_le q r r.u) (vert_le hq r hr) (rawJet_le (lit W) E r.c)
    _ = dbPrice q r := (price_raw hq r hr).symm

theorem priceFixed_eq (c : Relit W a) (hq : PacketCoreFixed q s d)
    (r : PRTest E) (hr : PRValidFixed r s) :
    @priceFixed W c.coords P reg E q s r = priceFixed q s r := by
  cases r with
  | grid g => rfl
  | db b => exact dbPrice_eq c hq b hr

theorem moveFull (c : Relit W a) (h : PacketRFFullFixed q s d K) :
    @PacketRFFullFixed W c.coords P reg E q s d K := by
  refine @PacketRFFullFixed.mk W c.coords P reg E q s d K h.toPacketBasicFixed h.K_nonneg ?_
  intro r hr
  have hq : PacketCoreFixed q s d :=
    h.toPacketBasicFixed.toPacketLawsFixed.toPacketCoreFixed
  exact (priceFixed_eq c hq r hr).le.trans (h.priceBound (r := r) hr)

end Prices

/-- Transfer the same inputs. In each supply call both witnesses q and m are reused. -/
theorem moveInput {T : SeedEcTower.Tower} {W : Coh} [o : Coords W]
    {P : GoodSet} [reg : RRegular W P] {Y : TowerUnified.Tests T (cohN W)}
    {K a : ℝ} (c : Relit W a) (h : C07InputFixed P Y K) :
    @C07InputFixed T W c.coords P reg Y K := by
  refine @C07InputFixed.mk T W c.coords P reg Y K h.primes h.good h.tagged h.nonneg ?_
  · intro s hs hc
    obtain ⟨q, m, hq, hm⟩ := h.supply s hs hc
    refine ⟨q, m, moveFull c hq, ?_⟩
    refine @PacketRFExt.MarkedOn.mk W o.toZonal.toHere P reg T.E q c.coords T s
      (WallDom.rat s).Valid (fun _ _ => True) m hm.laws hm.cover ?_ ?_
    · intro A ha z
      exact hm.linear (A := A) ha z
    · intro A H f v ha hH hf hv hd B w g b
      exact hm.map_cut (A := A) (H := H) (f := f) (v := v) ha hH hf hv hd B w g b

end Conjectures.Bsd.Front709.MoveDB
end

import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Half-open rectangles, and locally finite sets of translation vectors. -/
namespace TilingPlane
open Set MeasureTheory Filter
open scoped Classical

abbrev V := Fin 2 → ℝ
def pt (x y : ℝ) : V := ![x,y]
@[simp] lemma pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_y (x y : ℝ) : pt x y 1 = y := rfl

lemma pt_eta (p : V) : pt (p 0) (p 1) = p := by
  funext i
  fin_cases i <;> rfl

lemma pt_ext {p q : V} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  exact (pt_eta p).symm.trans ((congrArg₂ pt hx hy).trans (pt_eta q))

lemma pt_add (x y u v : ℝ) : pt (x+u) (y+v) = pt x y + pt u v := by
  apply pt_ext <;> rfl

lemma pt_sub (x y u v : ℝ) : pt (x-u) (y-v) = pt x y - pt u v := by
  apply pt_ext <;> rfl

lemma pt_mul (x y z : ℝ) : pt (z*x) (z*y) = z • pt x y := by
  apply pt_ext <;> rfl

lemma pt_zsmul (x y : ℝ) (z : ℤ) : pt (z*x) (z*y) = z • pt x y := by
  apply pt_ext <;> simp [zsmul_eq_mul]

structure Rect where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bt : b < t

def Rect.In (B : Rect) (x y : ℝ) : Prop := x ∈ Ico B.l B.r ∧ y ∈ Ico B.b B.t

variable {I : Type}

def region (R : I → Rect) : Set V := {z | ∃ i, (R i).In (z 0) (z 1)}

def apart (R : I → Rect) : Prop :=
  ∀ i j x y, (R i).In x y → (R j).In x y → i = j

def tiles (T B : Set V) : Prop :=
  ∀ᵐ z ∂volume, ∃! t : T, z - t.val ∈ B

def localSet (T : Set V) : Prop :=
  ∀ C : ℝ, {p : T | |p.val 0| ≤ C ∧ |p.val 1| ≤ C}.Finite

def onRect (R : I → Rect) {T : Set V} (x y : ℝ) (q : T × I) : Prop :=
  (R q.2).In (x - q.1.val 0) (y - q.1.val 1)

def exactCover (T : Set V) (R : I → Rect) : Prop :=
  ∀ x y : ℝ, ∃! q : T × I, onRect R x y q

lemma exact_tiles {R : I → Rect} {T : Set V} (h : exactCover T R) : tiles T (region R) := by
  apply Eventually.of_forall
  intro z
  obtain ⟨⟨t,i⟩, hi, hu⟩ := h (z 0) (z 1)
  refine ⟨t, ⟨i, hi⟩, ?_⟩
  rintro s ⟨j,hj⟩
  exact congrArg Prod.fst (hu (s,j) hj)

lemma open_box (a b c d : ℝ) :
    IsOpen {z : V | z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d} :=
  (isOpen_Ioo.preimage (continuous_apply (0 : Fin 2))).inter
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 2)))

lemma meet_open {P : V → Prop} (h : ∀ᵐ z ∂volume, P z)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ z : V, (z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d) ∧ P z := by
  by_contra hn
  let U := {z : V | z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d}
  obtain ⟨x,hx,hx'⟩ := exists_between hab
  obtain ⟨y,hy,hy'⟩ := exists_between hcd
  have e : U.Nonempty := ⟨pt x y, ⟨hx,hx'⟩, hy,hy'⟩
  have sub : U ⊆ {z | ¬P z} := fun z hz hP => hn ⟨z,hz,hP⟩
  exact (open_box a b c d).measure_pos volume e |>.ne' <|
    measure_mono_null sub (ae_iff.mp h)

lemma region_positive [Nonempty I] (R : I → Rect) : 0 < volume (region R) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let A := R i
  obtain ⟨x,hx,hx'⟩ := exists_between A.lr
  obtain ⟨y,hy,hy'⟩ := exists_between A.bt
  apply lt_of_lt_of_le ((open_box A.l A.r A.b A.t).measure_pos volume
    ⟨pt x y, ⟨hx,hx'⟩,hy,hy'⟩)
  apply measure_mono
  exact fun z hz => ⟨i, ⟨hz.1.1.le,hz.1.2⟩, hz.2.1.le,hz.2.2⟩

lemma region_measurable [Fintype I] (R : I → Rect) :
    NullMeasurableSet (region R) volume := by
  have e : region R = ⋃ i, {z : V | (R i).In (z 0) (z 1)} := by
    ext z
    simp [region]
  rw [e]
  apply MeasurableSet.nullMeasurableSet
  refine MeasurableSet.iUnion (fun i => ?_)
  exact (measurableSet_Ico.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Ico.preimage (measurable_pi_apply 1))

lemma rect_cap [Fintype I] (R : I → Rect) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(R i).l| ≤ C ∧ |(R i).r| ≤ C ∧
      |(R i).b| ≤ C ∧ |(R i).t| ≤ C := by
  obtain ⟨C,hC⟩ := (finite_range (fun i =>
    |(R i).l| + |(R i).r| + |(R i).b| + |(R i).t|)).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun i => ?_⟩
  have ha := (hC (mem_range_self i)).trans (le_max_right 0 C)
  have e := abs_nonneg (R i).l
  have f := abs_nonneg (R i).r
  have g := abs_nonneg (R i).b
  have h := abs_nonneg (R i).t
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma region_bounded [Fintype I] (R : I → Rect) :
    Bornology.IsBounded (region R) := by
  obtain ⟨C,hC,hb⟩ := rect_cap R
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨C, ?_⟩
  rintro z ⟨i,⟨hl,hr⟩,hb',ht⟩
  obtain ⟨l,r,b,t⟩ := hb i
  rw [Metric.mem_closedBall, dist_pi_le_iff hC]
  intro j
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  fin_cases j
  · exact abs_le.mpr ⟨(abs_le.mp l).1.trans hl, hr.le.trans (abs_le.mp r).2⟩
  exact abs_le.mpr ⟨(abs_le.mp b).1.trans hb', ht.le.trans (abs_le.mp t).2⟩

end TilingPlane

import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL01AccountToScreen
import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull
import Conjectures.Bsd.ClosureShaActivationLeakage
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Opening
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF05PriceTheoryFixed

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/ShaFiniteness/Activation/Extract, Railing, Iris, Negative, Rental, Canvas, Critical, Receipt.
The fixed plate and exact grid predicates use the PC2 and merged p653 definitions.
-/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Filter MeasureTheory
open scoped Topology

namespace Conjectures.Bsd.ShaActivationUpper
/-! ## Rank and cut API for finite direct sums
The direct sum lemmas are from Direct/{Blocks,Mix,Simple,Cost} and
HeckeWeil/AR/GapSum. The cut and push lemmas adapt PriceFixed.P02PushHelpers
(Copyright 2026 Contributors, Apache-2.0) to arbitrary rank universes.
-/
open Conjectures.Bsd.PriceFixed (cut_assemble' cut_ext' cut_mono' cut_anchor' antitone_cut')
section
variable {L α : Type*} [RankLat L]

lemma len_sum (s : Finset α) (x : α → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← len_val]
    exact le_add_of_nonneg_left (len_nonneg _)

/-- Directness defect. -/
def redundancy (s : Finset α) (x : α → L) :=
  (∑ i ∈ s, len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s : Finset α) (x : α → L) : 0 ≤ redundancy s x :=
  sub_nonneg.mpr (len_sum ..)

lemma len_sum_eq (s : Finset α) (x : α → L) :
    len (s.sup x) = (∑ i ∈ s, len (x i)) - redundancy s x :=
  (sub_sub_cancel _ _).symm

variable {s t : Finset α} {x y : α → L}

lemma redundancy_union [DecidableEq α] (h : Disjoint s t) (x : α → L) :
    redundancy (s ∪ t) x = redundancy s x + redundancy t x + len (s.sup x ⊓ t.sup x) := by
  unfold redundancy
  rw [Finset.sum_union h, Finset.sup_union]
  linarith [len_val (s.sup x) (t.sup x)]

lemma redundancy_insert [DecidableEq α] {i} (h : i ∉ s) (x : α → L) :
    redundancy (insert i s) x = redundancy s x + len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h, Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

lemma redundancy_subset (h : s ⊆ t) (x : α → L) :
    redundancy s x ≤ redundancy t x := by
  classical
  rw [← Finset.union_sdiff_of_subset h, redundancy_union Finset.disjoint_sdiff]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (redundancy_nonneg ..)) (len_nonneg _)

lemma redundancy_mono (h : ∀ i ∈ s, x i ≤ y i) : redundancy s x ≤ redundancy s y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy, len_bot]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [redundancy_insert hi, redundancy_insert hi]
    exact add_le_add (ih h.2)
      (len_mono (inf_le_inf h.1 (Finset.sup_mono_fun h.2)))

end

section PushSec
variable {L M : Type*} [RankLat L] [RankLat M]
variable {X Y : Type*} [Flags X] [Flags Y]
variable {c : ℝ}

lemma push_mono_of {f : L → M} (p : Push c f) : Monotone f := by
  intro U V h
  have k := p.gap_le U V
  rw [gap_of_le h, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

lemma push_dist_le {f : L → M} (p : Push c f) (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)

lemma push_len_le {f : L → M} (p : Push c f) (U : L) : len (f U) ≤ c * len U := by
  simpa [p.bot, dist_bot] using push_dist_le p U ⊥

lemma push_continuous {f : L → M} (p : Push c f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, p.nonneg⟩) (push_dist_le p)).continuous

lemma push_abs_tail_le {f : L → M} (p : Push c f) (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top, dist_top] using push_dist_le p (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using push_len_le p (u t)

lemma push_isFil {f : L → M} (p : Push c f) {u : ℝ → L} (h : IsFil u) :
    IsFil fun t => f (u t) := by
  have a : Antitone (fun t => f (u t)) := (push_mono_of p).comp_antitone h.anti
  refine ⟨a, fun t => (push_continuous p).continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (push_abs_tail_le p ..) (abs_nonneg _)

lemma push_cut {f : Obj X → Obj Y} (p : Push c f) (x : X) (t : ℝ) :
    cut (push f x : Y) t = f (cut x t) :=
  congrFun (cut_assemble' (push_isFil p (isFil_cut x))) t
lemma grade_bot {f : L → M} (p : Grade c f) : f ⊥ = ⊥ :=
  len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma grade_toPush {f : L → M} (p : Grade c f) : Push c f where
  nonneg := p.nonneg
  bot := grade_bot p
  top := p.top
  gap_le U V := by
    rw [gap, gap, mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma embed_sup {f : L → M} (p : Embed c f) (x y : L) : f (x ⊔ y) = f x ⊔ f y := by
  symm
  apply eq_of_len_eq (sup_le (p.mono le_sup_left) (p.mono le_sup_right))
  apply add_left_cancel (a := len (f x ⊓ f y))
  rw [len_val, ← p.inf, p.len_eq, p.len_eq, p.len_eq, p.len_eq, ← mul_add, ← mul_add,
    len_val]

end PushSec

section
open Set CutTheory
open Conjectures.Bsd.PriceFixed (anchor_le_iff' le_anchor_iff')
variable {X : Type*} [Flags X] {x y : X}

/-- A flag is simple when it takes only finitely many cuts. -/
def Simple (x : X) : Prop := (range (cut x)).Finite

/-- Spread a function on cuts to flags by layer integration. Used for
functions vanishing at bottom. -/
def spread (f : Obj X → ℝ) (x : X) : ℝ := ∫ t, layer f x t

theorem Simple.finite (h : Simple x) : (range (cut x)).Finite := h

@[simp] theorem simple_zero : Simple (0 : X) :=
  (finite_singleton (⊤ : Obj X)).insert (⊥ : Obj X) |>.subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_zero]; split <;> simp)

@[simp] theorem simple_ind (U : Obj X) : Simple (ind U) :=
  ((finite_singleton U).insert ⊤ |>.insert ⊥).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_ind]; split_ifs <;> simp)

theorem Simple.shift (h : Simple x) (a : ℝ) : Simple (shift x a) :=
  h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_shift]; exact mem_range_self _)

@[simp] theorem simple_anchor (a : ℝ) : Simple (anchor a : X) := simple_zero.shift a

theorem Simple.dil (h : Simple x) (a : ℝ) : Simple (dil a x) := by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha]; exact simple_zero
  · exact h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_dil ha]; exact mem_range_self _)

variable [CutTheory X]

theorem Simple.inf (hx : Simple x) (hy : Simple y) : Simple (x ⊓ y) :=
  (hx.finite.image2 (· ⊓ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_inf]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.sup (hx : Simple x) (hy : Simple y) : Simple (x ⊔ y) :=
  (hx.finite.image2 (· ⊔ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_sup]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.top_mem (hx : Simple x) : ⊤ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_bot x) (.of_forall mem_range_self)

theorem Simple.bot_mem (hx : Simple x) : ⊥ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_top x) (.of_forall mem_range_self)

theorem Simple.capped (h : Simple x) : Capped x := by
  obtain ⟨a,ha⟩ := h.top_mem
  obtain ⟨b,hb⟩ := h.bot_mem
  exact ⟨a,b, anchor_le_iff'.mpr ha, le_anchor_iff'.mpr fun _ ht =>
    le_bot_iff.mp ((antitone_cut' x ht.le).trans hb.le)⟩

def Simple.cutFunc (hx : Simple x) : SimpleFunc ℝ (Obj X) :=
  ⟨cut x, fun _ => (measurable_cut x).measurableSet_eq_fun stronglyMeasurable_const, hx⟩

@[simp] theorem Simple.cutFunc_apply (hx : Simple x) (t : ℝ) :
    hx.cutFunc t = cut x t := rfl

theorem Simple.integrableOn (hx : Simple x) (f : Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure

end

section
variable {L : Type*} [RankLat L]
structure IsBasisLattice (D : Set L) : Prop extends IsSublattice D where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
end

section
variable {X Y : Type*} [Flags X] [Flags Y] {D : Set (Obj X)} {x : X}
structure SimpleOn (D : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ D

theorem SimpleOn.shift (h : SimpleOn D x) (s : ℝ) : SimpleOn D (shift x s) :=
  ⟨h.simple.shift _, fun t => by rw [cut_shift]; exact h.mem _⟩

theorem Simple.push {f : Obj X → Obj Y} {c : ℝ} (hx : Simple x) (hf : Push c f) :
    Simple (push f x : Y) := by
  refine (hx.finite.image f).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, Set.mem_range_self t, (push_cut hf x t).symm⟩

theorem SimpleOn.push {f : Obj X → Obj Y} {c : ℝ} {E : Set (Obj Y)}
    (hx : SimpleOn D x) (hf : Push c f) (h : Set.MapsTo f D E) :
    SimpleOn E (push f x : Y) :=
  ⟨hx.simple.push hf, fun t => by rw [push_cut hf]; exact h (hx.mem t)⟩

theorem IsBasisLattice.simpleOn_anchor (h : IsBasisLattice D) (a : ℝ) :
    SimpleOn D (anchor a : X) := by
  refine ⟨simple_anchor _, fun t => ?_⟩
  rw [cut_anchor']
  split
  · exact h.top_mem
  · exact h.bot_mem
end

/-- A finite direct decomposition of an object in a rank lattice. -/
structure Blocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace Blocks
theorem ext {L : Type*} {ι : Type*} [RankLat L] [Fintype ι] {b c : Blocks L ι}
    (h : b.block = c.block) : b = c := by
  cases b
  cases c
  simp_all
variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]
variable (b : Blocks L ι)

/-- Glue ambient cuts by restricting and adding. -/
def glue (A : ι → L) : L := ⨆ i, b.block i ⊓ A i

/-- Splitting of a cut over the blocks. -/
def Split (A : L) : Prop := b.glue (fun _ => A) = A

lemma len_iSup {A : ι → L} (h : ∀ i, A i ≤ b.block i) :
    len (⨆ i, A i) = ∑ i, len (A i) := by
  have hb : redundancy Finset.univ b.block = 0 := by
    simp [redundancy, Finset.sup_eq_iSup, b.mass, b.cover, len_top]
  have ha : redundancy Finset.univ A = 0 :=
    le_antisymm ((redundancy_mono (fun i _ => h i)).trans_eq hb) (redundancy_nonneg ..)
  symm
  simpa [redundancy, sub_eq_zero, Finset.sup_eq_iSup] using ha

lemma len_glue (A : ι → L) : len (b.glue A) = ∑ i, len (b.block i ⊓ A i) :=
  b.len_iSup (fun _ => inf_le_left)

lemma iSup_inf {A B : ι → L} (ha : ∀ i, A i ≤ b.block i) (hb : ∀ i, B i ≤ b.block i) :
    (⨆ i, A i) ⊓ (⨆ i, B i) = ⨆ i, A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le (fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i)))
  have hs : (⨆ i, A i) ⊔ (⨆ i, B i) = ⨆ i, A i ⊔ B i := by rw [iSup_sup_eq]
  have h := len_val (⨆ i, A i) (⨆ i, B i)
  rw [hs, b.len_iSup (fun i => sup_le (ha i) (hb i)), b.len_iSup ha, b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i, len (A i ⊔ B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

@[simp] lemma block_inf_glue (A : ι → L) (i : ι) :
    b.block i ⊓ b.glue A = b.block i ⊓ A i := by
  classical
  let B (j : ι) := if j = i then b.block j else ⊥
  have hj (j : ι) : B j ≤ b.block j := by dsimp [B]; split <;> simp
  have hi : B i = b.block i := ite_eq_left rfl
  have hs : (⨆ j, B j) = b.block i := by
    refine le_antisymm (iSup_le fun j => ?_) (le_trans hi.symm.le (le_iSup _ i))
    by_cases j = i <;> simp [B, *]
  unfold glue
  conv_lhs => lhs; rw [← hs]
  rw [b.iSup_inf hj (by exact fun _ => inf_le_left)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · by_cases j = i <;> simp [B, *]
  · simp [hi]

lemma glue_le_iff {A : ι → L} {X : L} :
    b.glue A ≤ X ↔ ∀ i, b.block i ⊓ A i ≤ b.block i ⊓ X := by simp [glue]

lemma glue_le {A : ι → L} {X : L} (h : ∀ i, b.block i ⊓ A i ≤ X) : b.glue A ≤ X := iSup_le h

lemma glue_le_glue {A B : ι → L} (h : ∀ i, b.block i ⊓ A i ≤ b.block i ⊓ B i) :
    b.glue A ≤ b.glue B :=
  b.glue_le_iff.mpr fun i => by simpa using h i

lemma mono_glue : Monotone b.glue := fun _ _ h => b.glue_le_glue fun i => inf_le_inf_left _ (h i)

lemma split_glue (A : ι → L) : b.Split (b.glue A) := by
  change (⨆ i, b.block i ⊓ b.glue A) = _
  simp only [block_inf_glue]; rfl

lemma split_of_le {A : L} {i : ι} (h : A ≤ b.block i) : b.Split A := by
  refine le_antisymm (b.glue_le fun _ => inf_le_right) ?_
  unfold glue
  exact le_iSup_of_le i (le_inf h le_rfl)

@[simp] lemma split_bot : b.Split ⊥ := by simp [Split, glue]
@[simp] lemma split_top : b.Split ⊤ := by simp [Split, glue, b.cover]
@[simp] lemma split_block (i : ι) : b.Split (b.block i) := b.split_of_le le_rfl

lemma glue_inf (A B : ι → L) :
    b.glue A ⊓ b.glue B = b.glue (fun i => A i ⊓ B i) := by
  unfold glue
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  dsimp; ac_rfl

namespace Split
variable {b} {X Y : L}

lemma le_iff (hx : b.Split X) : X ≤ Y ↔ ∀ i, b.block i ⊓ X ≤ b.block i ⊓ Y := by
  conv_lhs => rw [← hx]
  exact b.glue_le_iff

lemma ext (hx : b.Split X) (hy : b.Split Y) (h : ∀ i, b.block i ⊓ X = b.block i ⊓ Y) : X = Y :=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma len_eq (hx : b.Split X) : len X = ∑ i, len (b.block i ⊓ X) :=
  (congrArg len hx).symm.trans (b.len_glue _)

lemma inf (hx : b.Split X) (hy : b.Split Y) : b.Split (X ⊓ Y) := by
  rw [← hx, ← hy, glue_inf]; apply split_glue

lemma sup (hx : b.Split X) (hy : b.Split Y) : b.Split (X ⊔ Y) :=
  le_antisymm (b.glue_le fun _ => inf_le_right)
    (sup_le (hx.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_left)
      (hy.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_right))

lemma iSup {α : Sort*} {f : α → L} (h : ∀ j, b.Split (f j)) : b.Split (⨆ j, f j) :=
  le_antisymm (b.glue_le fun _ => inf_le_right) (iSup_le fun j =>
    (h j).le_iff.mpr fun i => by rw [block_inf_glue]; exact inf_le_inf_left _ (le_iSup _ _))

lemma block_inf_iSup {α : Sort*} {f : α → L} (h : ∀ j, b.Split (f j)) (i : ι) :
    b.block i ⊓ (⨆ j, f j) = ⨆ j, b.block i ⊓ f j := by
  have hle : (⨆ j, f j) ≤ b.glue fun i => ⨆ j, b.block i ⊓ f j :=
    iSup_le fun j => (h j).le_iff.mpr fun i => by
      rw [block_inf_glue]; exact le_inf inf_le_left (le_iSup_of_le j le_rfl)
  apply le_antisymm
  · refine (inf_le_inf_left _ hle).trans ?_
    rw [block_inf_glue]; exact inf_le_right
  · exact iSup_le fun j => inf_le_inf_left _ (le_iSup _ j)

lemma block_inf_sup (hx : b.Split X) (hy : b.Split Y) (i : ι) :
    b.block i ⊓ (X ⊔ Y) = b.block i ⊓ X ⊔ b.block i ⊓ Y := by
  have h : ∀ j : Bool, b.Split (cond j X Y) := by rintro (_|_) <;> assumption
  simpa [iSup_bool_eq] using block_inf_iSup h i

lemma gap_eq (hx : b.Split X) (hy : b.Split Y) :
    gap X Y = ∑ i, gap (b.block i ⊓ X) (b.block i ⊓ Y) := by
  rw [AR.gap_eq, hx.len_eq, (hx.inf hy).len_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AR.gap_eq]; ac_rfl

end Split

lemma split_iff_len (A : L) : b.Split A ↔ len A = ∑ i, len (b.block i ⊓ A) := by
  refine ⟨Split.len_eq, fun h => ?_⟩
  exact eq_of_len_eq (b.glue_le fun _ => inf_le_right) ((b.len_glue _).trans h.symm)

lemma isClosed_split : IsClosed {A | b.Split A} := by
  simp_rw [split_iff_len]
  apply isClosed_eq continuous_len
  exact continuous_finsetSum _ fun _ _ => continuous_len.comp (continuous_const.inf continuous_id)

/-- Union of blocks. -/
def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

lemma block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

lemma mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr
  intro i
  by_cases h : i ∈ s <;> simp [h]

@[simp] lemma mask_empty : b.mask ∅ = ⊥ := by simp [mask]
@[simp] lemma mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]

lemma split_mask (s : Set ι) : b.Split (b.mask s) := by classical rw [mask_eq_glue]; apply split_glue

lemma block_inf_mask (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    b.block i ⊓ b.mask s = if i ∈ s then b.block i else ⊥ := by
  classical
  rw [mask_eq_glue, block_inf_glue]
  by_cases i ∈ s <;> simp [*]

@[simp] lemma mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

lemma mono_mask : Monotone b.mask := fun _ _ h => iSup₂_le fun _ hi => b.block_le_mask (h hi)

lemma mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (b.mono_mask Set.subset_union_left) (b.mono_mask Set.subset_union_right))

lemma mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue_inf]
  congr; funext i
  by_cases i ∈ s <;> by_cases i ∈ t <;> simp [*]

lemma len_mask (s : Set ι) [DecidablePred (· ∈ s)] :
    len (b.mask s) = ∑ i, if i ∈ s then len (b.block i) else 0 := by
  rw [(b.split_mask _).len_eq]
  simp [block_inf_mask, apply_ite len, len_bot]

lemma mask_inf_split {A : L} (h : b.Split A) (s : Set ι) :
    b.mask s ⊓ A = ⨆ i ∈ s, b.block i ⊓ A := by
  classical
  rw [mask_eq_glue, ← h, glue_inf, h]
  unfold glue
  exact iSup_congr fun i => by by_cases i ∈ s <;> simp [*]

variable {κ : Type*} [Fintype κ]

/-- Collapse along a map of indices. -/
def coarsen (p : ι → κ) : Blocks L κ where
  block k := b.mask {i | p i = k}
  cover := top_unique (b.cover.ge.trans (iSup_le fun i =>
    le_iSup_of_le (p i) (b.block_le_mask (show p i = p i from rfl))))
  mass := by
    classical
    simp_rw [len_mask]
    rw [Finset.sum_comm]
    simpa using b.mass

lemma Split.coarsen {b : Blocks L ι} {A : L} (h : b.Split A) (p : ι → κ) :
    (b.coarsen p).Split A := by
  refine le_antisymm ((b.coarsen p).glue_le fun _ => inf_le_right) ?_
  refine h.ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (p i) (inf_le_inf_right _ (b.block_le_mask (show p i = p i from rfl)))

lemma mask_coarsen (p : ι → κ) (s : Set κ) :
    (b.coarsen p).mask s = b.mask (p ⁻¹' s) := by
  apply le_antisymm
  · refine iSup₂_le fun k hk => b.mono_mask ?_
    rintro i (hi : p i = k)
    show p i ∈ s
    exact hi.symm ▸ hk
  · refine iSup₂_le fun i hi => le_trans ?_ ((b.coarsen p).block_le_mask hi)
    exact b.block_le_mask (show p i = p i from rfl)

/-- Common refinement. -/
def joint (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) : Blocks L (ι × κ) where
  block ij := b.block ij.1 ⊓ c.block ij.2
  cover := top_unique (c.cover.ge.trans (iSup_le fun j => (h j).ge.trans
    (b.glue_le fun i => le_iSup_of_le (i,j) le_rfl)))
  mass := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← c.mass]
    exact Finset.sum_congr rfl fun j _ => (h j).len_eq.symm

lemma split_comm (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) (i : ι) :
    c.Split (b.block i) := by
  rw [Split, glue]
  simpa [c.cover, inf_comm] using (Split.block_inf_iSup h i).symm

lemma split_joint {c : Blocks L κ} {A : L} (h : ∀ j, b.Split (c.block j))
    (hb : b.Split A) (hc : c.Split A) : (b.joint c h).Split A := by
  refine le_antisymm ((b.joint c h).glue_le fun _ => inf_le_right) ?_
  refine hc.ge.trans (c.glue_le fun j => ?_)
  refine ((h j).inf hb).ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (i,j) (inf_assoc ..).ge

section Grade
variable [LinearOrder ι]

/-- Grade according to increasing index (small indices are subobjects). -/
def grade (A : L) : L := b.glue fun i => b.mask (Set.Iio i) ⊔ A

lemma split_grade (A : L) : b.Split (b.grade A) := b.split_glue _

lemma block_inf_grade (i : ι) (A : L) :
    b.block i ⊓ b.grade A = b.block i ⊓ (b.mask (Set.Iio i) ⊔ A) :=
  b.block_inf_glue _ _

lemma mono_grade : Monotone b.grade :=
  fun _ _ h => b.mono_glue fun _ => sup_le_sup_left h _

lemma Split.grade {b : Blocks L ι} {A : L} (h : b.Split A) : b.grade A = A := by
  apply (b.split_grade A).ext h
  intro i
  rw [block_inf_grade, (b.split_mask _).block_inf_sup h, block_inf_mask]
  simp

lemma sum_prefix_diff (f : Set ι → ℝ) :
    ∑ i, (f (Set.Iic i) - f (Set.Iio i)) = f Set.univ - f ∅ := by
  suffices ∀ (s : Finset ι), IsLowerSet (s : Set ι) →
      ∑ i ∈ s, (f (Set.Iic i) - f (Set.Iio i)) = f s - f ∅ by
    simpa using this Finset.univ (by simp [IsLowerSet])
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro h
    have hic : Set.Iic a = (insert a s : Finset ι) := by
      apply Set.Subset.antisymm
      · exact fun _ hi => h hi (Finset.mem_insert_self ..)
      · rintro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hlt i hi).le
    have hio : Set.Iio a = (s : Set ι) := by
      apply Set.Subset.antisymm
      · rintro i (hi : i < a)
        exact (Finset.mem_insert.mp (hic.le hi.le)).resolve_left hi.ne
      · exact fun i hi => hlt i hi
    rw [Finset.sum_insert (fun ha => (hlt a ha).false), ih (by rw [← hio]; exact IsLowerSet.Iio _),
      hic, hio]
    ring


lemma mask_Iic (i : ι) : b.mask (Set.Iic i) = b.block i ⊔ b.mask (Set.Iio i) := by
  rw [← b.mask_singleton i, ← b.mask_union]
  congr
  ext
  simp [le_iff_eq_or_lt]

lemma len_grade (A : L) : len (b.grade A) = len A := by
  have h (i : ι) :
      len (b.block i ⊓ (b.mask (Set.Iio i) ⊔ A)) =
        len (b.block i) - (len (b.mask (Set.Iic i) ⊔ A) - len (b.mask (Set.Iio i) ⊔ A)) := by
    rw [mask_Iic, sup_assoc]
    linarith [len_val (b.block i) (b.mask (Set.Iio i) ⊔ A)]
  rw [grade, len_glue]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, b.mass, sum_prefix_diff (fun s => len (b.mask s ⊔ A))]
  simp [len_top]

lemma gap_grade (A B : L) : gap (b.grade A) (b.grade B) ≤ gap A B := by
  rw [gap_eq, gap_eq, len_grade, ← b.len_grade (A ⊓ B)]
  exact sub_le_sub_left (len_mono (le_inf (b.mono_grade inf_le_left) (b.mono_grade inf_le_right))) _
end Grade
end Blocks

namespace Blocks
section
universe u
variable {L : Type u} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

section
variable [FTh L]

/-- Cutwise splitting. -/
def Fits (x : F L) : Prop := ∀ t, b.Split (cut x t)

/-- Assemble a blockwise choice. The fit condition on inputs is not required. -/
def mix (x : ι → F L) : F L :=
  assemble (F L) (fun t => b.glue fun i => cut (x i) t)

/-- Scalar scores per block. -/
def flag (s : ι → ℝ) : F L := b.mix fun i => anchor (s i)

/-- Translation by a block score. -/
def add (x : F L) (s : ι → ℝ) : F L := b.mix fun i => shift x (s i)

/-- Grade in block order. -/
def grF [LinearOrder ι] (x : F L) : F L := pushF b.grade x
end

lemma gap_glue (A C : ι → L) :
    gap (b.glue A) (b.glue C) ≤ ∑ i, gap (A i) (C i) := by
  rw [(b.split_glue A).gap_eq (b.split_glue C)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [block_inf_glue, block_inf_glue]
  exact gap_inf_left_le _ _ _

lemma dist_glue (A C : ι → L) :
    dist (b.glue A) (b.glue C) ≤ ∑ i, dist (A i) (C i) := by
  simp_rw [dist_eq_d1, d1_eq, Finset.sum_add_distrib]
  exact add_le_add (b.gap_glue ..) (b.gap_glue ..)

lemma continuous_glue : Continuous b.glue := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => b.dist_glue y x) ?_
  have hc : Continuous fun y : ι → L => ∑ i, dist (y i) (x i) := by fun_prop
  simpa using hc.tendsto x

private lemma abs_tail (f : ℝ → L) (t : ℝ) :
    |tailLen f t| = dist (f t) (if t ≤ 0 then ⊤ else ⊥) := by
  unfold tailLen; split
  · rw [dist_top, abs_of_nonpos (sub_nonpos.mpr (len_le_total _))]
    ring
  · rw [sub_zero, dist_bot, abs_of_nonneg (len_nonneg _)]

variable [FTh L]

lemma cut_mix (x : ι → F L) (t : ℝ) :
    cut (b.mix x) t = b.glue fun i => cut (x i) t := by
  refine congrFun (cut_assemble' ⟨fun _ _ h => b.mono_glue fun i => antitone_cut' _ h,
    fun t => b.continuous_glue.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun i => (isFil_cut (x i)).left t), ?_⟩) t
  refine (integrable_finsetSum Finset.univ fun i _ => (isFil_cut (x i)).tail.abs).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (show Continuous (fun t : ℝ => 1 + |t|) from continuous_const.add continuous_id.abs) |>.mul ?_
    have anti : Antitone fun t => len (b.glue fun i => cut (x i) t) :=
      fun _ _ h => len_mono (b.mono_glue fun i => antitone_cut' _ h)
    exact anti.measurable.aestronglyMeasurable.sub
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro v
    have h : b.glue (fun _ => if v ≤ 0 then ⊤ else ⊥) = if v ≤ 0 then ⊤ else ⊥ := by
      by_cases v ≤ 0
      · simpa [*] using show b.glue _ = _ from b.split_top
      · simpa [*] using show b.glue _ = _ from b.split_bot
    simp_rw [Real.norm_eq_abs, abs_mul, abs_tail, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_lhs => rw [← h]
    apply dist_glue

lemma fits_mix (x : ι → F L) : b.Fits (b.mix x) := by
  intro t; rw [cut_mix]; apply split_glue

lemma fits_flag (s : ι → ℝ) : b.Fits (b.flag s) := b.fits_mix _

lemma fits_add (x : F L) (s : ι → ℝ) : b.Fits (b.add x s) := b.fits_mix _

lemma cut_flag (s : ι → ℝ) (t : ℝ) : cut (b.flag s) t = b.mask {i | t ≤ s i} := by
  classical
  simp [flag, cut_mix, cut_anchor', mask_eq_glue]

lemma cut_add (x : F L) (s : ι → ℝ) (t : ℝ) :
    cut (b.add x s) t = b.glue fun i => cut x (t - s i) := by
  simp [add, cut_mix, cut_shift]

@[simp] lemma fits_anchor (t : ℝ) : b.Fits (anchor t) := by
  intro _; rw [cut_anchor']; split <;> simp

@[simp] lemma fits_zero : b.Fits 0 := by
  intro _; rw [cut_zero]; split <;> simp

lemma Fits.mix_const {b : Blocks L ι} {x} (hx : b.Fits x) : b.mix (fun _ => x) = x :=
  cut_ext' fun t => (cut_mix ..).trans (hx t)

lemma Fits.ext {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i t, b.block i ⊓ cut x t = b.block i ⊓ cut y t) : x = y :=
  cut_ext' fun t => (hx t).ext (hy t) fun i => h i t

lemma Fits.shift {b : Blocks L ι} {x} (hx : b.Fits x) (s : ℝ) : b.Fits (shift x s) := by
  intro t; rw [cut_shift]; apply hx

lemma mono_mix : Monotone b.mix := by
  intro x y h; apply le_iff_cut.mpr
  intro t; rw [cut_mix, cut_mix]
  exact b.mono_glue fun i => cut_mono' (h i) _

lemma mix_mix (x : ι → ι → F L) :
    b.mix (fun i => b.mix (x i)) = b.mix fun i => x i i := by
  apply (b.fits_mix _).ext (b.fits_mix _)
  intro _ _; simp [cut_mix]

lemma shift_mix (x : ι → F L) (s : ℝ) :
    shift (b.mix x) s = b.mix (fun i => shift (x i) s) := by
  apply cut_ext'; intro _; simp [cut_shift, cut_mix]

lemma add_mix (x : ι → F L) (s : ι → ℝ) :
    b.add (b.mix x) s = b.mix fun i => shift (x i) (s i) := by
  simp [add, shift_mix, mix_mix]

lemma add_add (x : F L) (s t : ι → ℝ) : b.add (b.add x s) t = b.add x (s+t) := by
  unfold add; simp [shift_mix, mix_mix, shift_shift]

lemma Fits.add_zero {b : Blocks L ι} {x} (hx : b.Fits x) : b.add x 0 = x := by
  simp [add, shift_zero_eq, hx.mix_const]

lemma mix_cap {x : ι → F L} {s t : ℝ} (h : ∀ i, InCap s t (x i)) : InCap s t (b.mix x) :=
  ⟨(b.fits_anchor _).mix_const.ge.trans (b.mono_mix fun i => (h i).1),
   (b.mono_mix (fun i => (h i).2)).trans (b.fits_anchor _).mix_const.le⟩
end

section
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)

section
variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

lemma glue_mem {A : ι → L} (h : ∀ i, A i ∈ D) : b.glue A ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.infClosed (hb i) (h i)

lemma mask_mem (s : Set ι) : b.mask s ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.supClosed.iSup_mem hD.bot_mem fun _ => hb i

lemma grade_mem [LinearOrder ι] {X} (h : X ∈ D) : b.grade X ∈ D :=
  b.glue_mem hD hb fun _ => hD.supClosed (b.mask_mem hD hb _) h
end

variable [FlagTheory.{u}]

lemma simple_mix {x : ι → F L} (hx : ∀ i, Simple (x i)) : Simple (b.mix x) := by
  refine ((Set.Finite.pi' fun i => (hx i).finite).image b.glue).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, fun i => ⟨t, rfl⟩, (cut_mix ..).symm⟩

lemma simple_flag (s : ι → ℝ) : Simple (b.flag s) :=
  b.simple_mix fun _ => simple_anchor _

lemma simple_add {x} (hx : Simple x) (s) : Simple (b.add x s) :=
  b.simple_mix fun _ => hx.shift _
variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb
lemma simpleOn_mix {x : ι → F L} (hx : ∀ i, SimpleOn D (x i)) : SimpleOn D (b.mix x) := by
  refine ⟨b.simple_mix fun i => (hx i).simple, fun t => ?_⟩
  rw [cut_mix]
  exact b.glue_mem hD hb fun i => (hx i).mem t

lemma simpleOn_flag (s : ι → ℝ) : SimpleOn D (b.flag s) :=
  b.simpleOn_mix hD hb fun _ => hD.simpleOn_anchor _

lemma simpleOn_add {x} (hx : SimpleOn D x) (s) : SimpleOn D (b.add x s) :=
  b.simpleOn_mix hD hb fun _ => hx.shift _
end

section
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]

structure Separates (b : Blocks L ι) (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  block_mem : ∀ i, b.block i ∈ D
  bot : f ⊥ = 0
  submod : ∀ X ∈ D, ∀ Y ∈ D, f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y
  sum_le_top : ∑ i, f (b.block i) ≤ f ⊤

namespace Separates
variable {b : Blocks L ι} {D : Set L} {f : L → ℝ} (h : b.Separates D f)
include h

lemma iSup_le_cost {A : ι → L} (hA : ∀ i, A i ∈ D) (hle : ∀ i, A i ≤ b.block i) :
    f (⨆ i, A i) ≤ ∑ i, f (A i) := by
  classical
  suffices ∀ s : Finset ι, f (s.sup A) ≤ ∑ i ∈ s, f (A i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.bot.le
  | @insert i s hi ih =>
    have hs : s.sup A ∈ D := by
      rw [Finset.sup_eq_iSup]
      exact h.base.supClosed.iSup_mem h.base.bot_mem fun _ =>
        h.base.supClosed.iSup_mem h.base.bot_mem fun _ => hA _
    have hs' : s.sup A ≤ b.mask s :=
      Finset.sup_le fun j hj => (hle _).trans (b.block_le_mask hj)
    have hd : A i ⊓ s.sup A = ⊥ := by
      refine bot_unique ((inf_le_inf (hle i) hs').trans ?_)
      simp [block_inf_mask, hi]
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hm := h.submod _ (hA i) _ hs
    rw [hd, h.bot, zero_add] at hm
    exact hm.trans (by gcongr)

lemma sum_grade_le [LinearOrder ι] {X} (hx : X ∈ D) :
    ∑ i, f (b.block i ⊓ b.grade X) ≤ f X := by
  have step (i) : f (b.block i ⊓ b.grade X) ≤ f (b.block i) -
      (f (b.mask (Set.Iic i) ⊔ X) - f (b.mask (Set.Iio i) ⊔ X)) := by
    rw [block_inf_grade, mask_Iic, sup_assoc]
    linarith only [h.submod _ (h.block_mem i) _
      (h.base.supClosed (b.mask_mem h.base h.block_mem (Set.Iio i)) hx)]
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [Finset.sum_sub_distrib, sum_prefix_diff (fun s => f (b.mask s ⊔ X)),
    mask_univ, mask_empty, top_sup_eq, bot_sup_eq]
  linarith only [h.sum_le_top]

lemma eq_sum {X} (hx : X ∈ D) (hs : b.Split X) :
    f X = ∑ i, f (b.block i ⊓ X) := by
  apply le_antisymm
  · conv_lhs => rw [← hs]
    exact h.iSup_le_cost (fun i => h.base.infClosed (h.block_mem i) hx) (fun _ => inf_le_left)
  · let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    simpa only [hs.grade] using h.sum_grade_le hx

lemma top_eq : f ⊤ = ∑ i, f (b.block i) := by
  simpa using h.eq_sum h.base.top_mem b.split_top

lemma glue_eq {A} (ha : ∀ i, A i ∈ D) :
    f (b.glue A) = ∑ i, f (b.block i ⊓ A i) := by
  rw [h.eq_sum (b.glue_mem h.base h.block_mem ha) (b.split_glue _)]
  simp

lemma grade_le [LinearOrder ι] {X} (hx : X ∈ D) : f (b.grade X) ≤ f X := by
  rw [h.eq_sum (b.grade_mem h.base h.block_mem hx) (b.split_grade _)]
  exact h.sum_grade_le hx
end Separates
end
end Blocks


/-! ## Lower interface. These are the Tally definitions on the fixed rank lattice. -/
section
open Set
universe u

variable {L : Type u} [RankLat L]

/-- Cost above ambient. -/
def deficit (f : L → ℝ) (U : L) : ℝ := f U - f ⊤

/-- Cost with ambient minimum. -/
structure GoodCost (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  bot : f ⊥ = 0
  submod : ∀ U ∈ D, ∀ V ∈ D, f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V
  nonneg : ∀ U ∈ D, 0 ≤ deficit f U

lemma GoodCost.separates {D : Set L} {f} (hf : GoodCost D f)
    {ι : Type} [Fintype ι] (b : Blocks L ι) (hb : ∀ i, b.block i ∈ D)
    (hs : ∑ i, f (b.block i) ≤ f ⊤) : b.Separates D f :=
  ⟨hf.base, hb, hf.bot, hf.submod, hs⟩

variable [FlagTheory.{u}]

/-- Integrated cost of upper cuts on `Ioc`. -/
def tally (f : L → ℝ) (x : F L) (a b : ℝ) :=
  ∫ t in Ioc a b, f (cut x t)

variable {D : Set L} {x y : F L} {a b c d : ℝ} {f g : L → ℝ}

lemma tally_mono (hx : Simple x) (hy : Simple y)
    (h : ∀ t ∈ Ioc a b, f (cut x t) ≤ g (cut y t)) : tally f x a b ≤ tally g y a b :=
  setIntegral_mono_on (hx.integrableOn _) (hy.integrableOn _) measurableSet_Ioc h

lemma tally_sub_le (hx : Simple x) (h : ∀ t, 0 ≤ f (cut x t)) (ha : c ≤ a) (hb : b ≤ d) :
    tally f x a b ≤ tally f x c d :=
  setIntegral_mono_set (hx.integrableOn _) (.of_forall h) (ae_of_all _ (Ioc_subset_Ioc ha hb))

lemma tally_nonneg (h : ∀ t, 0 ≤ f (cut x t)) : 0 ≤ tally f x a b := integral_nonneg h

lemma tally_const (x : F L) (r : ℝ) (hab : a ≤ b) :
    tally (fun _ => r) x a b = (b - a) * r := by
  simp [tally, Real.volume_real_Ioc, hab]

lemma tally_add (hx : Simple x) (f g : L → ℝ) (a b : ℝ) :
    tally (fun U => f U + g U) x a b = tally f x a b + tally g x a b :=
  integral_add (hx.integrableOn _) (hx.integrableOn _)

lemma tally_shift (f : L → ℝ) (x : F L) (s a b : ℝ) :
    tally f (shift x s) a b = tally f x (a-s) (b-s) := by
  unfold tally
  simp_rw [cut_shift]
  rw [← (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding _ (Ioc (a-s) (b-s))]
  simp
end

section
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]

lemma grade_glue [LinearOrder ι] (b : Blocks L ι) {T : L → L} (hT : Embed 1 T)
    (hpres : ∀ i, T (b.block i) ≤ b.mask (Set.Iic i))
    {X : ι → L} (hs : ∀ i, b.Split (X i)) (hx : ∀ i, T (X i) = X i) :
    b.grade (T (b.glue X)) = b.glue X := by
  have mask (s) (h : IsLowerSet s) : T (b.mask s) = b.mask s := by
    apply eq_of_len_eq _ ((hT.len_eq _).trans (one_mul _))
    -- show by finite sup
    classical
    have H (r : Finset ι) (hr : (r : Set ι) ⊆ s) : T (b.mask r) ≤ b.mask s := by
      induction r using Finset.induction_on with
      | empty => simp [grade_bot hT.toGrade]
      | @insert i r _ ih =>
        rw [Finset.coe_insert] at *
        rw [← Set.singleton_union, b.mask_union, b.mask_singleton, embed_sup hT]
        exact sup_le ((hpres i).trans (b.mono_mask fun j hj => h hj (hr (Set.mem_insert ..))))
          (ih (Set.subset_insert _ _ |>.trans hr))
    simpa using H s.toFinset (by simp)
  symm
  apply eq_of_len_eq
  · apply b.glue_le
    intro i
    refine le_trans ?_ (inf_le_right (a := b.block i))
    rw [b.block_inf_grade]
    refine le_inf inf_le_left ?_
    calc
      _ ≤ b.mask (Set.Iic i) ⊓ X i :=
        inf_le_inf_right _ (b.block_le_mask (Set.mem_Iic.mpr le_rfl))
      _ = T (b.mask (Set.Iic i) ⊓ X i) := by rw [hT.inf, hx, mask _ (IsLowerSet.Iic _)]
      _ ≤ T (b.mask (Set.Iio i) ⊔ b.glue X) := by
        apply hT.mono
        rw [b.mask_inf_split (hs i)]
        refine iSup₂_le fun j hj => ?_
        rcases (Set.mem_Iic.mp hj).eq_or_lt with rfl|hlt
        · exact le_sup_of_le_right (le_iSup_of_le j le_rfl)
        · exact le_sup_of_le_left (inf_le_of_left_le (b.block_le_mask hlt))
      _ = _ := by rw [embed_sup hT, mask _ (IsLowerSet.Iio _)]
  · rw [b.len_grade, hT.len_eq, one_mul]

variable [FlagTheory.{u}] {b : Blocks L ι} {D : Set L} {f : L → ℝ} {x : F L}

lemma sum_deficit_shift (hsep : b.Separates D f)
    (hx : SimpleOn D x) (hs : b.Fits x)
    (hperm : ∀ t i j, f (b.block i ⊓ cut x t) ≤ f (b.block j ⊓ cut x t)) (s : ι → ℝ) (t : ℝ) :
    ∑ i, deficit f (cut (shift x (s i)) t) =
      Fintype.card ι * deficit f (cut (b.add x s) t) := by
  simp only [deficit, cut_shift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub, b.cut_add, hsep.glue_eq (fun i => hx.mem (t - s i))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsep.eq_sum (hx.mem _) (hs _), ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun j _ => le_antisymm (hperm ..) (hperm ..)

lemma tally_extract [LinearOrder ι] [Nonempty ι]
    (hf : GoodCost D f) (hsep : b.Separates D f)
    (hx : SimpleOn D x) (hs : b.Fits x)
    (hperm : ∀ t i j, f (b.block i ⊓ cut x t) ≤ f (b.block j ⊓ cut x t))
    {T : L → L} (hT : Embed 1 T) (hD : Set.MapsTo T D D)
    (hpres : ∀ i, T (b.block i) ≤ b.mask (Set.Iic i)) (hfix : ∀ t, T (cut x t) = cut x t)
    (s : ι → ℝ) (a c a' c' : ℝ) (S : Finset ι)
    (hmany : Fintype.card ι ≤ 64 * S.card)
    (hsmall : ∀ i ∈ S, a' ≤ a + s i ∧ c + s i ≤ c') :
    tally (deficit f) x a c ≤ 64 * tally (deficit f) (pushF T (b.add x s)) a' c' := by
  have hxs := b.simpleOn_add hsep.base hsep.block_mem hx s
  have hb := hxs.push (grade_toPush hT.toGrade) hD (Y := F L)
  have hsum : (∑ i, tally (deficit f) (shift x (s i)) a' c') =
      Fintype.card ι * tally (deficit f) (b.add x s) a' c' := by
    unfold tally
    rw [← integral_finsetSum _ fun i _ => (hx.simple.shift _).integrableOn _,
      ← integral_const_mul]
    simp_rw [sum_deficit_shift hsep hx hs hperm]
  have hle : S.card * tally (deficit f) x a c ≤
      Fintype.card ι * tally (deficit f) (b.add x s) a' c' := by
    rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S)
      (fun i _ _ => tally_nonneg fun t => hf.nonneg _ ((hx.shift _).mem t)))
    intro i hi
    rw [tally_shift]
    exact tally_sub_le hx.simple (fun t => hf.nonneg _ (hx.mem t))
      (sub_le_iff_le_add.mpr (hsmall i hi).1) (le_sub_iff_add_le.mpr (hsmall i hi).2)
  refine le_trans (b := 64 * tally (deficit f) (b.add x s) a' c') ?_
    (mul_le_mul_of_nonneg_left (tally_mono hxs.simple hb.simple ?_) (by norm_num))
  · apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card ι : ℝ) by exact_mod_cast Fintype.card_pos)
    have hmany' : (Fintype.card ι : ℝ) ≤ 64 * S.card := by exact_mod_cast hmany
    refine (mul_le_mul_of_nonneg_right hmany'
      (tally_nonneg fun t => hf.nonneg _ (hx.mem t))).trans ?_
    rw [mul_assoc, mul_left_comm (Fintype.card ι : ℝ)]
    gcongr
  · intro t _
    have hd := hsep.grade_le (hb.mem t)
    rw [push_cut (grade_toPush hT.toGrade), b.cut_add, grade_glue b hT hpres (fun _ => hs _) (fun _ => hfix _)] at hd
    rw [push_cut (grade_toPush hT.toGrade), b.cut_add]
    exact sub_le_sub_right hd _
end



/-! ## The tail estimate on the merged rank lattice
The two flags are brought to their common midpoint by the finite coalescing
sequence of PriceFixed.P05bHeater. At each step the opposite shifts cancel
in the sum of spreads. Submodularity pays for the intersection and union.
-/
section DirectTally
open Conjectures.Bsd
open Set CutTheory
open Conjectures.Bsd.PriceFixed (spread_dil exists_run_one' simple_rec_cut_cadd
  inf_le_cut_cadd' cut_anchor' cut_mono' le_anchor_iff')
variable [FlagTheory.{1}] {L : Type 1} [RankLat L]
variable {D : Set L} {x y : F L} {a b c d : ℝ} {f : L → ℝ}

lemma SimpleOn.toPrice (hx : SimpleOn D x) : PriceFixed.SimpleOn' D x :=
  ⟨hx.simple,hx.mem⟩

lemma SimpleOn.inf (hx : SimpleOn D x) (hy : SimpleOn D y) (hd : IsSublattice D) :
    SimpleOn D (x ⊓ y) :=
  ⟨hx.simple.inf hy.simple, fun t => by rw [cut_inf]; exact hd.2 (hx.mem t) (hy.mem t)⟩

lemma SimpleOn.sup (hx : SimpleOn D x) (hy : SimpleOn D y) (hd : IsSublattice D) :
    SimpleOn D (x ⊔ y) :=
  ⟨hx.simple.sup hy.simple, fun t => by rw [cut_sup]; exact hd.1 (hx.mem t) (hy.mem t)⟩

lemma SimpleOn.cadd (hx : SimpleOn D x) (hy : SimpleOn D y) (hd : IsSublattice D) :
    SimpleOn D (AR.cadd x y) :=
  let h := hx.toPrice.cadd hy.toPrice hd
  ⟨h.simple,h.mem⟩

lemma cap_cadd (h : InCap a b x) (k : InCap c d y) : InCap (a+c) (b+d) (cadd x y) := by
  constructor
  · refine le_trans ?_ (cadd_mono h.1 k.1)
    rw [cadd_anchor, shift_anchor]
  · refine le_trans (cadd_mono h.2 k.2) ?_
    rw [cadd_anchor, shift_anchor]

namespace GoodCost
variable (hf : GoodCost D f)
include hf

lemma spread_inf_sup (hx : SimpleOn D x) (hy : SimpleOn D y) :
    PriceFixed.spread f (x ⊓ y) + PriceFixed.spread f (x ⊔ y) ≤ PriceFixed.spread f x + PriceFixed.spread f y := by
  have hi := (hx.inf hy hf.base.toIsSublattice).toPrice
  have hu := (hx.sup hy hf.base.toIsSublattice).toPrice
  have h1 := hi.simple.integrable_layer hf.bot
  have h2 := hu.simple.integrable_layer hf.bot
  have h3 := hx.toPrice.simple.integrable_layer hf.bot
  have h4 := hy.toPrice.simple.integrable_layer hf.bot
  unfold PriceFixed.spread
  rw [← integral_add h1 h2, ← integral_add h3 h4]
  refine integral_mono (h1.add h2) (h3.add h4) fun t => ?_
  simp only [PriceFixed.layer, cut_inf, cut_sup]
  linarith only [hf.submod _ (hx.mem t) _ (hy.mem t)]

lemma run_cost (hx : SimpleOn D x) (hy : SimpleOn D y) (l : List ℝ) :
    SimpleOn D (PriceFixed.Fold'.run l (x,y)).1 ∧
    SimpleOn D (PriceFixed.Fold'.run l (x,y)).2 ∧
    PriceFixed.spread f (PriceFixed.Fold'.run l (x,y)).1 + PriceFixed.spread f (PriceFixed.Fold'.run l (x,y)).2 ≤
      PriceFixed.spread f x + PriceFixed.spread f y := by
  induction l with
  | nil => exact ⟨hx,hy,le_rfl⟩
  | cons r l ih =>
    have hi := ih.1.shift r
    have hj := ih.2.1.shift (-r)
    refine ⟨hi.inf hj hf.base.toIsSublattice, hi.sup hj hf.base.toIsSublattice,
      (hf.spread_inf_sup hi hj).trans ?_⟩
    rw [ih.1.toPrice.simple.spread_shift hf.bot, ih.2.1.toPrice.simple.spread_shift hf.bot]
    linarith only [ih.2.2]

lemma spread_cadd_le (hx : SimpleOn D x) (hy : SimpleOn D y) :
    PriceFixed.spread f (cadd x y) ≤ PriceFixed.spread f x + PriceFixed.spread f y := by
  obtain ⟨l,e⟩ := exists_run_one' hx.toPrice.simple hy.toPrice.simple
  have h := (hf.run_cost hx hy l).2.2
  rw [e] at h
  rw [cadd, spread_dil hf.bot (by norm_num), two_mul]
  exact h

lemma tally_eq (hx : Simple x) (h : InCap a b x) (hab : a ≤ b) :
    tally (deficit f) x a b = PriceFixed.spread f x - b * f ⊤ := by
  unfold deficit tally
  rw [PriceFixed.Simple.spread_eq hx hf.bot h, integral_sub (hx.integrableOn _) (integrable_const _),
    setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  ring

omit [FlagTheory] in
lemma deficit_sup {U V} (hU : U ∈ D) (hV : V ∈ D) :
    deficit f (U ⊔ V) ≤ deficit f U + deficit f V := by
  have h := hf.nonneg _ (hf.base.infClosed hU hV)
  unfold deficit at *
  linarith only [hf.submod _ hU _ hV, h]

lemma tally_sup (hx : SimpleOn D x) (hy : SimpleOn D y) (a b) :
    tally (deficit f) (x ⊔ y) a b ≤ tally (deficit f) x a b + tally (deficit f) y a b := by
  unfold tally
  rw [← integral_add (hx.simple.integrableOn _) (hy.simple.integrableOn _)]
  refine integral_mono ((hx.simple.sup hy.simple).integrableOn _)
    ((hx.simple.integrableOn _).add (hy.simple.integrableOn _)) fun t => ?_
  rw [cut_sup]
  exact hf.deficit_sup (hx.mem _) (hy.mem _)

lemma tally_cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : InCap c d y) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (a+c) (b+d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  rw [hf.tally_eq hx.simple h hab, hf.tally_eq hy.simple h' hcd,
    hf.tally_eq (hx.cadd hy hf.base.toIsSublattice).simple (cap_cadd h h') (add_le_add hab hcd)]
  linarith only [hf.spread_cadd_le hx hy]

end GoodCost

lemma cut_cadd_anchor_tail (hx : Simple x) (h : x ≤ anchor b) (y : F L) {t : ℝ}
    (ht : b + c < t) :
    cut (cadd x (anchor c ⊔ y)) t = cut (cadd x y) t := by
  refine le_antisymm ?_ (cut_mono' (cadd_mono le_rfl le_sup_right) t)
  refine simple_rec_cut_cadd hx _ t (fun Z => Z ≤ cut (cadd x y) t) ?_ (fun _ _ => sup_le)
  intro r
  by_cases hr : b < r
  · rw [le_anchor_iff'.mp h r hr, bot_inf_eq]
    exact bot_le
  have he : ¬ t-r ≤ c := by linarith only [ht,hr]
  rw [cut_sup, cut_anchor', if_neg he, bot_sup_eq]
  simpa only [add_sub_cancel] using inf_le_cut_cadd' x y r (t-r)

lemma GoodCost.tally_cadd_tail (hf : GoodCost D f)
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  let z := anchor c ⊔ y
  have hz : SimpleOn D z :=
    (hf.base.simpleOn_anchor _).sup hy hf.base.toIsSublattice
  have hz' : InCap c d z := ⟨le_sup_left, sup_le (anchor_mono hcd) h'⟩
  have hcost := hf.tally_cadd hx hz h hz' hab hcd
  have he : tally (deficit f) z c d = tally (deficit f) y c d :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp [z, cut_sup, cut_anchor', ht.1.not_ge]
  rw [he] at hcost
  have hm := hx.cadd hz hf.base.toIsSublattice
  refine le_trans ?_ ((tally_sub_le hm.simple (fun t => hf.nonneg _ (hm.mem t))
    (add_le_add hab (le_refl c)) le_rfl).trans hcost)
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
  rw [show z = anchor c ⊔ y from rfl, cut_cadd_anchor_tail hx.simple h.2 y ht.1]

/-- The tail tally of a cone sum, with an extra monotone tax, as used for
the shrunk fees in activation. -/
lemma GoodCost.tally_cadd_tax (hf : GoodCost D f)
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d)
    {tax : L → ℝ} (htax : MonotoneOn tax D) :
    tally (fun U => deficit f U + tax U) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b + tally (fun U => deficit f U + tax U) y c d := by
  have hm := hx.cadd hy hf.base.toIsSublattice
  have hn := hy.shift b
  have hle : cadd x y ≤ shift y b := (cadd_mono h.2 le_rfl).trans_eq (anchor_cadd ..)
  have he : tally tax (shift y b) (b+c) (b+d) = tally tax y c d := by simp [tally_shift]
  rw [tally_add hm.simple, tally_add hy.simple, ← add_assoc, ← he]
  apply add_le_add (hf.tally_cadd_tail hx hy h h' hab hcd)
  exact tally_mono hm.simple hn.simple fun t _ => htax (hm.mem t) (hn.mem t) (cut_mono' hle t)

end DirectTally

end Conjectures.Bsd.ShaActivationUpper
open Conjectures.Bsd.ShaActivationUpper

namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
open Stage Stage.Obj
section
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A : W.Bundle)

abbrev stock : Set A.obj.Cut := {X | A.Good X}

theorem base_stock : IsBasisLattice A.stock where
  supClosed _ x _ y := Good.sup' x y
  infClosed _ x _ y := Good.inf' x y
  top_mem := A.good_top'
  bot_mem := A.good_bot'

def debt (X : A.obj.Cut) := -A.price X

def balance (X : A.obj.Cut) := A.mass - A.price X

omit [W.Sound] in
theorem balance_eq : A.balance = deficit A.debt :=
  funext fun X => by unfold balance deficit debt mass; ring

theorem debt_bot : A.debt ⊥ = 0 := by simp [debt, price_bot']

theorem debt_submod : ∀ X ∈ A.stock, ∀ Y ∈ A.stock,
    A.debt (X ⊓ Y) + A.debt (X ⊔ Y) ≤ A.debt X + A.debt Y := by
  intro X hx Y hy
  have hx : A.Good X := hx
  have hy : A.Good Y := hy
  rw [debt, debt, debt, debt, ← neg_add, ← neg_add, neg_le_neg_iff,
    ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
    ← hx.price, ← hy.price, ← (hx.sup' hy).price, ← (hx.inf' hy).price]
  exact A.supermod' X Y

def Funded : Prop := ∀ X, A.deg X ≤ ↑A.mass

variable {A}

omit [W.Sound] in
theorem Funded.balance_nonneg (h : A.Funded) {X} (hx : A.Good X) : 0 ≤ A.balance X := by
  rw [balance, sub_nonneg, ← WithBot.coe_le_coe, ← hx.price]
  exact h X

theorem Funded.goodCost (h : A.Funded) : GoodCost A.stock A.debt where
  base := A.base_stock
  bot := A.debt_bot
  submod := A.debt_submod
  nonneg _ hx := by rw [← A.balance_eq]; exact h.balance_nonneg hx
end

section
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)

def receipt (X : A.obj.Cut) := A.mass - (A.modify L h).price X

def tax (X : A.obj.Cut) := A.price X - (A.modify L h).price X

omit [W.Sound] in
theorem receipt_eq :
    A.receipt L h = fun X => deficit A.debt X + A.tax L h X :=
  funext fun X => by rw [← A.balance_eq, balance, tax, receipt]; ring

omit [W.Sound] in
theorem price_modify_sum (I : Finset V) (hs : ∀ v ∉ I, L v = A.base v)
    {X} (hx : A.Good X) :
    (A.modify L h).price X =
      A.price X + ∑ v ∈ I, wt v * (A.red v X).idx (L v) (A.base v) := by
  apply price_eq
  rw [A.deg_modify_sum _ _ I hs, hx.price, WithBot.coe_add]

omit [W.Sound] in
theorem price_modify_diff (N : A.Bases) (j : ∀ᶠ v in cofinite, N v = A.base v)
    (I : Finset V) (hs : ∀ v ∉ I, L v = N v) {X} (hx : A.Good X) :
    (A.modify L h).price X =
      (A.modify N j).price X + ∑ v ∈ I, wt v * (A.red v X).idx (L v) (N v) :=
  (A.modify N j).price_modify_sum L ((h.and j).mono (fun _ e => e.1.trans e.2.symm)) I hs
    (A.good_modify.mpr hx)

omit [W.Sound] in
theorem tax_eq_sum (I : Finset V) (hs : ∀ v ∉ I, L v = A.base v)
    {X} (hx : A.Good X) :
    A.tax L h X = ∑ v ∈ I, wt v * (A.red v X).idx (A.base v) (L v) :=
  sub_eq_iff_eq_add'.mpr <| A.price_modify_diff _ (Eventually.of_forall fun _ => rfl)
    L h I (fun v hv => (hs v hv).symm) hx

omit [W.Sound] in
theorem tax_mono (hl : L ≤ A.base) : MonotoneOn (A.tax L h) A.stock := by
  intro X hx Y hy he
  let I := (mem_cofinite.mp h).toFinset
  have hs : ∀ v ∉ I, L v = A.base v := by simp [I]
  rw [A.tax_eq_sum _ _ I hs hx, A.tax_eq_sum _ _ I hs hy]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (Tower.Sub.idx_mono (A.red_mono v he) (hl v)) (W.pos v).le

theorem tax_bot : A.tax L h ⊥ = 0 := by
  exact sub_eq_zero.mpr ((price_bot' A).trans (price_bot' (A.modify L h)).symm)

variable {A L h}

theorem Funded.receipt_nonneg (ha : A.Funded) (hl : L ≤ A.base) {X} (hx : A.Good X) :
    0 ≤ A.receipt L h X := by
  rw [receipt_eq, ← A.balance_eq]
  exact add_nonneg (ha.balance_nonneg hx)
    ((A.tax_bot L h).ge.trans (A.tax_mono L h hl A.good_bot' hx bot_le))

theorem Funded.tally_receipt [FlagTheory.{1}]
    (ha : A.Funded) (hl : L ≤ A.base) {x y} {a b c d}
    (hx : SimpleOn A.stock x) (hy : SimpleOn A.stock y)
    (cx : InCap a b x) (cy : y ≤ anchor d)
    (hab : a ≤ b) (hcd : c ≤ d) :
    tally (A.receipt L h) (cadd x y) (b+c) (b+d) ≤
      tally A.balance x a b + tally (A.receipt L h) y c d := by
  rw [receipt_eq, balance_eq]
  exact ha.goodCost.tally_cadd_tax hx hy cx cy hab hcd (A.tax_mono L h hl)

end
end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
namespace Conjectures.Bsd.ShaActivationUpper

section Critical
variable {D : Script} (S : SquareFull D) (s : S.menu)
abbrev critical := (S.slot s).can s.val.width
theorem funded : (critical S s).Funded :=
  Conjectures.Bsd.PriceFixed.deg_le_ordinary S s
theorem goodCost : GoodCost (critical S s).stock (critical S s).debt :=
  (funded S s).goodCost
end Critical

end Conjectures.Bsd.ShaActivationUpper

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
theorem Tower.Sub.idx_gap {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K P : T.Lat} (h : K ≤ P) (h' : P ≤ L) :
    U.idx L P = gap (U.cut L K) (P.cut L K) / M.unit := by
  let f := Lat.trim (le_refl L) h
  have he : f.ker = P.cut L K := Lat.ker_trim le_rfl h
  have hg : f.map (U.cut L K) = U.cut L P := U.rigid.cut_right h
  rw [U.idx_of_le h', ← hg, Hom.len_map, he]

end Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd
open Conjectures.Bsd.ShaAvCoarseV1 (Unram FinEmb)
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.ShaActivationUpper
open Stage Stage.Obj Function

namespace Conjectures.Bsd.ShaAvImpossibleV1
abbrev Safe (D : Script) (A : D.Bop) (H : Subgroup Gate) : Prop :=
  ShaActivationLower.Branch.Safe A H
abbrev ValidOp (D : Script) (A : D.Bop) (v : FinPlace D.K) (H : Subgroup Gate) : Prop :=
  ShaActivationLower.Branch.Valid A (VPlaceRep v.2) H

namespace Board
variable {D : Script} {W : WC (scriptWt D)} {s : Stamp}

structure Eye (P : Board D W s) where
  family : P.Bases
  v : FinPlace D.K
  depth : ℝ
  precision : ℝ
  safe : Subgroup Gate
  depth_nn : 0 ≤ depth
  precision_nn : 0 ≤ precision
  power : (P.power v precision).Sends (family v) ((family v).down depth)
  sends {A : D.Bop} : ValidOp D A v safe → (P.hot v A).Sends (family v) (family v)

namespace Eye

variable {P : Board D W s}
variable (e : P.Eye)

abbrev lat := e.family e.v
abbrev face := P.reset e.family
abbrev bar := e.lat.window (e.lat.down e.depth)
abbrev tail := e.lat.down e.depth
abbrev cls := e.lat.cls e.tail
abbrev trace (X : P.obj.Cut) : e.bar.Cut := (P.red e.v X).cut e.lat e.tail
abbrev Valid (A : D.Bop) := ValidOp D A e.v e.safe

open Classical in
/-- Image on the bar (junk when the lattice isn't preserved). -/
def see (A : D.Bop) : Stage.Obj.Hom e.bar e.bar :=
  if h : (P.hot e.v A).Sends e.lat e.lat then (P.hot e.v A).win h (h.down _) else 0

variable {A B : D.Bop}

theorem see_cls (h : e.Valid A) (x) :
    e.see A (e.cls x) = e.cls ⟨_,e.sends h x.2⟩ := by
  unfold see
  rw [dite_eq_left (show (P.hot e.v A).Sends e.lat e.lat from e.sends h)]
  exact Tower.Hom.win_cls ..

theorem ext_cls {f g : Stage.Obj.Hom e.bar e.bar}
    (h : ∀ x, f (e.cls x) = g (e.cls x)) : f = g := by
  apply Stage.Obj.Hom.ext
  intro y
  obtain ⟨x,rfl⟩ := e.lat.cls_surj e.tail y
  exact h x

variable [W.Sound]

theorem len_trace (X) : len (e.trace X) = e.depth * len X := by
  have h : (P.red e.v X).rank = len X := WC.Sound.rank_red (P.can 0) _ _
  change len ((P.red e.v X).cut e.lat (e.lat.down _)) = _
  rw [Tower.Sub.len_cut_down _ _ e.depth_nn, W.unit, one_mul, h, mul_comm]

theorem trace_top : e.trace ⊤ = ⊤ := by
  change (P.red e.v ⊤).cut _ _ = _
  have h : P.red e.v ⊤ = ⊤ := WC.Sound.red_top (P.can 0) _
  rw [h, Tower.Sub.cut_top]

theorem trace_mono : Monotone e.trace :=
  fun _ _ h => Tower.Sub.cut_mono (P.red_mono e.v h) ..

theorem map_trace_le (a : e.Valid A) {X Y}
    (h : (P.act A).map X ≤ Y) :
    (e.see A).map (e.trace X) ≤ e.trace Y := by
  intro _ hz
  obtain ⟨t,ht,rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp ht
  exact Tower.Sub.mem_cut.mpr
    ⟨⟨_, e.sends a x.2⟩, WC.Sound.carries (P.sync a.rat 0 0 e.v) h hx, (e.see_cls a x).symm⟩

theorem map_trace (a : e.Valid A) (h : Function.Bijective (e.see A)) (X) :
    (e.see A).map (e.trace X) = e.trace ((P.act A).map X) := by
  have le := e.map_trace_le a (X := X) le_rfl
  refine eq_of_len_eq le ((len_mono le).antisymm ?_)
  rw [Hom.len_map_of_injective h.1, e.len_trace, e.len_trace]
  exact mul_le_mul_of_nonneg_left ((P.act A).len_map_le X) e.depth_nn

theorem len_range_le (a : e.Valid A) :
    len (e.see A).range ≤ e.depth * len (P.act A).range := by
  rw [← e.len_trace]
  apply len_mono
  have h := e.map_trace_le a (X := ⊤) le_rfl
  rwa [e.trace_top] at h

omit [W.Sound] in
theorem see_bijective_of_left_inverse {f : Stage.Obj.Hom e.bar e.bar}
    (h : f * e.see A = 1) : Function.Bijective (e.see A) := by
  have hi : Function.LeftInverse f (e.see A) :=
    fun x => by rw [← Hom.mul_apply, h, Hom.one_apply]
  exact ⟨hi.injective, Hom.range_eq_top.mp
    (eq_of_len_eq le_top (Hom.len_map_of_injective hi.injective ⊤))⟩

end Eye
namespace Eye
variable {P : Board D W s} (e : P.Eye)
abbrev film (L : (P.loc e.v).Lat) : e.bar.Cut := L.cut e.lat e.tail
abbrev gain (L : (P.loc e.v).Lat) (X : P.obj.Cut) := (P.red e.v X).idx e.lat L

variable {L K : (P.loc e.v).Lat}

theorem gain_eq (hl : e.tail ≤ L) (hh : L ≤ e.lat) (X) :
    e.gain L X = gap (e.trace X) (e.film L) := by
  rw [gain, Tower.Sub.idx_gap _ hl hh, W.unit, div_one]

theorem map_film_le {A : D.Bop} (a : e.Valid A) (h : (P.hot e.v A).Sends L K) :
    (e.see A).map (e.film L) ≤ e.film K := by
  intro _ hx₀
  obtain ⟨_,hy,rfl⟩ := Hom.mem_map.mp hx₀
  obtain ⟨x,hx,rfl⟩ := Tower.Lat.mem_cut.mp hy
  exact Tower.Lat.mem_cut.mpr ⟨_,h hx,(e.see_cls a x).symm⟩

variable [W.Sound]

theorem gap_trace (X Y) : gap (e.trace X) (e.trace Y) ≤ e.depth * gap X Y := by
  rw [gap, e.len_trace, gap, mul_sub, ← e.len_trace (X ⊓ Y)]
  exact sub_le_sub_left (len_mono
    (le_inf (e.trace_mono inf_le_left) (e.trace_mono inf_le_right))) _

theorem gain_le (hl : e.tail ≤ L) (hh : L ≤ e.lat) (X) :
    e.gain L X ≤ e.depth * len X := by
  rw [e.gain_eq hl hh, ← e.len_trace]
  exact sub_le_self _ (len_nonneg _)

theorem gain_transfer {A : D.Bop} (a : e.Valid A)
    (hl : e.tail ≤ L) (hm : L ≤ K) (hh : K ≤ e.lat)
    {f : Stage.Obj.Hom e.bar e.bar}
    (hf : f * e.see A = 1) (hmaps : f.map (e.film L) ≤ e.film K)
    {X Z} (h : (P.act A).map Z ≤ X) (Y) :
    e.gain K Y - e.gain L X ≤ e.depth * gap Y Z := by
  rw [sub_le_iff_le_add, e.gain_eq (hl.trans hm) hh, e.gain_eq hl (hm.trans hh)]
  refine (gap_triangle _ (e.trace Z) _).trans (add_le_add (e.gap_trace Y Z) ?_)
  have le := f.map_mono (e.map_trace_le a h)
  rw [← Hom.mul_map, hf, Hom.one_map] at le
  exact (gap_mono_left le _).trans ((gap_anti_right _ hmaps).trans (f.gap_map_le_map ..))

end Eye
end Board
end Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : P.Eye)
lemma grade : Grade e.depth e.trace where
  nonneg := e.depth_nn
  mono := e.trace_mono
  top := e.trace_top
  len_eq := e.len_trace


variable [FlagTheory.{1}]

/-- Flag shown by the Eye. -/
abbrev iris (x : F P.obj.Cut) := pushF e.trace x

lemma cut_iris (x t) : cut (e.iris x) t = e.trace (cut x t) :=
  push_cut (Y := F e.bar.Cut) (grade_toPush e.grade) x t

lemma dist_sq (x y) : dist (e.iris x) (e.iris y) ^ 2 ≤ e.depth * dist x y ^ 2 :=
  PriceFixed.push_dist_sq_le (Y := F e.bar.Cut) (grade_toPush e.grade) x y

end Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye

namespace Conjectures.Bsd.ShaActivationUpper
open Conjectures.Bsd.PriceFixed (riso_toPush riso_embed cut_ext')
/-! ## Transport of flags by an automorphism
The gate identities and rank isomorphism are shared with
upstreamport, ShaActivationLower.AL01AccountToScreen, Routes.
-/
open Conjectures.Bsd.ShaActivationLower (homRIso)

section
variable {C : Stage} [C.Full] {V : C.Obj}

open Classical in
def warpIso (f : Stage.Obj.Hom V V) : RIso V.Cut V.Cut :=
  if h : Bijective f then homRIso h else 1

variable [FlagTheory.{1}] (f : Stage.Obj.Hom V V)

def warp : F V.Cut → F V.Cut := pushF (warpIso f)
def unwarp : F V.Cut → F V.Cut := pushF (warpIso f).symm

theorem cut_warpIso (x : F V.Cut) (t : ℝ) :
    cut (warp f x) t = warpIso f (cut x t) :=
  push_cut (Y := F V.Cut) (riso_toPush (warpIso f)) x t

theorem cut_unwarpIso (x : F V.Cut) (t : ℝ) :
    cut (unwarp f x) t = (warpIso f).symm (cut x t) :=
  push_cut (Y := F V.Cut) (riso_toPush (warpIso f).symm) x t

theorem warp_unwarp (x : F V.Cut) : warp f (unwarp f x) = x := by
  apply cut_ext'
  intro t
  rw [cut_warpIso, cut_unwarpIso]
  exact (warpIso f).toOrderIso.apply_symm_apply _

theorem unwarp_warp (x : F V.Cut) : unwarp f (warp f x) = x := by
  apply cut_ext'
  intro t
  rw [cut_unwarpIso, cut_warpIso]
  exact (warpIso f).toOrderIso.symm_apply_apply _

theorem isometry_warp : Isometry (warp f) :=
  PriceFixed.riso_isometry_push (X := F V.Cut) (Y := F V.Cut) (warpIso f)
theorem isometry_unwarp : Isometry (unwarp f) :=
  PriceFixed.riso_isometry_push (X := F V.Cut) (Y := F V.Cut) (warpIso f).symm

theorem dist_warp (x y : F V.Cut) : dist (warp f x) (warp f y) = dist x y :=
  (isometry_warp f).dist_eq x y
theorem dist_unwarp (x y : F V.Cut) : dist (unwarp f x) (unwarp f y) = dist x y :=
  (isometry_unwarp f).dist_eq x y

theorem gap_warp (x y : F V.Cut) : gap (warp f x) (warp f y) = gap x y :=
  (PriceFixed.embed_gap_push (Y := F V.Cut) (riso_embed (warpIso f)) x y).trans (one_mul _)

theorem gap_unwarp (x y : F V.Cut) : gap (unwarp f x) (unwarp f y) = gap x y :=
  (PriceFixed.embed_gap_push (Y := F V.Cut) (riso_embed (warpIso f).symm) x y).trans (one_mul _)

theorem pair_warp (x y : F V.Cut) : pair (warp f x) (warp f y) = pair x y :=
  (PriceFixed.embed_pair_push (Y := F V.Cut) (riso_embed (warpIso f)) x y).trans (one_mul _)

theorem pair_unwarp (x y : F V.Cut) : pair (unwarp f x) (unwarp f y) = pair x y :=
  (PriceFixed.embed_pair_push (Y := F V.Cut) (riso_embed (warpIso f).symm) x y).trans (one_mul _)

theorem warp_dil (s : ℝ) (x : F V.Cut) : warp f (dil s x) = dil s (warp f x) :=
  PriceFixed.push_dil' (Y := F V.Cut) (riso_toPush (warpIso f)) s x

theorem warp_shift (x : F V.Cut) (s : ℝ) : warp f (shift x s) = shift (warp f x) s :=
  PriceFixed.push_shift' (Y := F V.Cut) (riso_toPush (warpIso f)) x s

theorem warp_cadd (x y : F V.Cut) : warp f (cadd x y) = cadd (warp f x) (warp f y) := by
  have hc : ∀ t : Set.Icc (0 : ℝ) 1, warp f (chord x y t) = chord (warp f x) (warp f y) t := by
    intro t
    apply eq_chord
    · rw [dist_warp, dist_chord_left, dist_warp]
    · rw [dist_warp, dist_chord_right, dist_warp]
  rw [cadd, cadd, warp_dil, halfChord, halfChord, hc]

theorem unwarp_cadd (x y : F V.Cut) : unwarp f (cadd x y) = cadd (unwarp f x) (unwarp f y) := by
  apply (isometry_warp f).injective
  rw [warp_unwarp, warp_cadd, warp_unwarp, warp_unwarp]

theorem warp_sup (x y : F V.Cut) : warp f (x ⊔ y) = warp f x ⊔ warp f y := by
  apply cut_ext'
  intro t
  rw [cut_warpIso, PriceFixed.cut_sup', PriceFixed.cut_sup', cut_warpIso, cut_warpIso]
  exact (warpIso f).toOrderIso.map_sup _ _

theorem simple_warp {x : F V.Cut} (h : Simple x) : Simple (warp f x) :=
  h.push (Y := F V.Cut) (riso_toPush (warpIso f))
theorem simple_unwarp {x : F V.Cut} (h : Simple x) : Simple (unwarp f x) :=
  h.push (Y := F V.Cut) (riso_toPush (warpIso f).symm)

variable {f}
theorem cut_warp (hf : Bijective f) (x : F V.Cut) (t : ℝ) :
    cut (warp f x) t = f.map (cut x t) := by
  rw [cut_warpIso, warpIso, dite_eq_left hf]
  rfl
theorem cut_unwarp (hf : Bijective f) (x : F V.Cut) (t : ℝ) :
    cut (unwarp f x) t = f.comap (cut x t) := by
  rw [cut_unwarpIso, warpIso, dite_eq_left hf]
  rfl

theorem warp_mul {g : Stage.Obj.Hom V V} (hf : Bijective f) (hg : Bijective g)
    (x : F V.Cut) : warp (f * g) x = warp f (warp g x) := by
  have hm : Bijective (f * g : Stage.Obj.Hom V V) := hf.comp hg
  apply cut_ext'
  intro t
  rw [cut_warp hm, cut_warp hf, cut_warp hg, Stage.Obj.Hom.mul_map]

theorem unwarp_eq {x : F V.Cut} (hs : ∀ t, f.map (cut x t) ≤ cut x t) : unwarp f x = x := by
  apply (isometry_warp f).injective
  rw [warp_unwarp]
  apply cut_ext'
  intro t
  by_cases h : Bijective f
  · rw [cut_warp h]
    exact (eq_of_len_eq (hs t) (Stage.Obj.Hom.len_map_of_injective h.1 _)).symm
  rw [cut_warpIso, warpIso, dite_eq_right h]
  rfl
end
end Conjectures.Bsd.ShaActivationUpper
namespace Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye
open Conjectures.Bsd.PriceFixed (cut_ext')
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : P.Eye) [FlagTheory.{1}]
lemma iris_warp {T} (h : e.Valid T) (hb : Bijective (P.act T)) (hs : Bijective (e.see T)) (x) :
    e.iris (warp (P.act T) x) = warp (e.see T) (e.iris x) := by
  apply cut_ext'
  intro t
  rw [e.cut_iris, cut_warp hb, cut_warp hs, e.cut_iris, e.map_trace h hs]

lemma iris_unwarp {T} (h : e.Valid T) (hb : Bijective (P.act T)) (hs : Bijective (e.see T)) (x) :
    e.iris (unwarp (P.act T) x) = unwarp (e.see T) (e.iris x) := by
  apply (isometry_warp (e.see T)).injective
  rw [← e.iris_warp h hb hs, warp_unwarp, warp_unwarp]

end Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye

namespace Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye
open Conjectures.Bsd.ShaActivationLower
open Conjectures.Bsd.ShaActivationLower.Branch
open Conjectures.Bsd.FsRebuildFixed.OpExt
variable {D : Script} {W : WC (scriptWt D)} {s : Stamp} {P : Board D W s}
variable (e : P.Eye) {A B : D.Bop} [W.Sound]

theorem see_mul (a : e.Valid A) (b : e.Valid B) :
    e.see (A*B) = e.see A * e.see B := by
  apply e.ext_cls
  intro x
  rw [e.see_cls (Branch.Valid.mul a b), Hom.mul_apply, e.see_cls b, e.see_cls a]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A*B) x = _
  rw [board_hot_mul P e.v a.rat b.rat]
  rfl

theorem see_sub (a : e.Valid A) (b : e.Valid B) :
    e.see (A-B) = e.see A - e.see B := by
  apply e.ext_cls
  intro x
  rw [e.see_cls (Branch.Valid.sub a b), Hom.sub_apply, e.see_cls b, e.see_cls a, ← map_sub]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A-B) x = _
  rw [board_hot_sub P e.v a.rat b.rat (Branch.Valid.sub a b).rat]
  rfl

theorem see_add (a : e.Valid A) (b : e.Valid B) :
    e.see (A+B) = e.see A + e.see B := by
  rw [← sub_eq_iff_eq_add, ← e.see_sub (Branch.Valid.add a b) b, add_sub_cancel_right]

@[simp] theorem see_one : e.see 1 = 1 := by
  apply e.ext_cls
  intro x
  rw [e.see_cls Branch.Valid.one, Hom.one_apply]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v 1 x = _
  rw [board_hot_one P e.v]
  rfl

@[simp] theorem see_zero : e.see 0 = 0 := by simpa using e.see_sub Branch.Valid.one Branch.Valid.one

theorem see_sum {ι : Type*} (I : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ I, e.Valid (f i)) :
    e.see (∑ i ∈ I, f i) = ∑ i ∈ I, e.see (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      e.see_add h.1 (Branch.Valid.sum _ h.2), ih h.2]

theorem see_commute (a : e.Valid A) (b : e.Valid B) (h : Commute A B) :
    Commute (e.see A) (e.see B) := by
  unfold Commute SemiconjBy
  rw [← e.see_mul a b, ← e.see_mul b a, h.eq]

omit [W.Sound] in
lemma valid_gates {g : D.Br → Gate} (h : ∀ σ, g σ ∈ e.safe) : e.Valid (gatesFixed D g) :=
  ⟨gatesFixed_rat _ _, sc_bop_integralAtFixed_of_good D (fun σ => good_gate (g σ)) (VPlaceRep e.v.2),
    fun σ => Supported.mono (supported_gate _) (Set.singleton_subset_iff.mpr (h σ))⟩

lemma sees_gates {g : D.Br → Gate} (h : ∀ σ, g σ ∈ e.safe) : Bijective (e.see (gatesFixed D g)) := by
  apply e.see_bijective_of_left_inverse (f := e.see (gatesFixed D g⁻¹))
  rw [← e.see_mul (e.valid_gates (g := g⁻¹) (fun σ => e.safe.inv_mem (h σ))) (e.valid_gates h),
    ← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, e.see_one]

lemma iris_route [FlagTheory.{1}] {g : D.Br → Gate} (h : ∀ σ, g σ ∈ e.safe) (x) :
    e.iris (routeFixed P.toBAction g x) = warp (e.see (gatesFixed D g)) (e.iris x) := by
  rw [← e.iris_warp (e.valid_gates h) (act_gatesFixed_bijective P.toBAction g) (e.sees_gates h)]
  congr 1
  apply PriceFixed.cut_ext'
  intro t
  rw [cut_routeFixed, cut_warp (act_gatesFixed_bijective P.toBAction g)]

end Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye

namespace Conjectures.Bsd.ShaAvImpossibleV1.BAction
open Conjectures.Bsd.FsRebuildFixed.FSBase
variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

lemma act_mul' {T U : D.Bop} (r : scriptBopRat D T) (s : scriptBopRat D U) :
    P.act (T*U) = P.act T * P.act U := P.act_mul r s

lemma act_commute {T U : D.Bop} (r : scriptBopRat D T) (s : scriptBopRat D U)
    (h : Commute T U) : Commute (P.act T) (P.act U) := by
  unfold Commute SemiconjBy
  rw [← P.act_mul' r s, ← P.act_mul' s r, h.eq]

lemma act_sum {ι : Type*} (I : Finset ι) {A : ι → D.Bop}
    (h : ∀ i ∈ I, scriptBopRat D (A i)) :
    P.act (∑ i ∈ I, A i) = ∑ i ∈ I, P.act (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, BAct.act_zero]
  | insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    have r : scriptBopRat D (∑ j ∈ I, A j) := by
      intro σ
      rw [Finset.sum_apply]
      exact OpExt.rat_sum I (fun j hj => h.2 j hj σ)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.act_add h.1 r, ih h.2]

lemma sum_pr : (∑ σ : D.Br, P.pr {σ}) = 1 := by
  unfold pr
  rw [← P.act_sum _ (fun σ _ => sc_rat_proj D {σ}), sc_sum_proj, P.act_one]
  rfl

lemma pr_mul_act (σ : D.Br) {T : D.Bop} (r : scriptBopRat D T) :
    P.pr {σ} * P.act T = P.vert (T σ) * P.pr {σ} := by
  unfold pr vert
  rw [← P.act_mul' (sc_rat_proj D _) r, scriptProj_mul_bop, (scriptProj_commute ..).eq,
    P.act_mul' (sc_rat_lift D (r σ)) (sc_rat_proj D _)]

lemma vert_mul {T U : D.R} (r : Op.Rat D.n T) (s : Op.Rat D.n U) :
    P.vert (T*U) = P.vert T * P.vert U := by
  rw [vert, scriptLift_mul, P.act_mul' (sc_rat_lift D r) (sc_rat_lift D s)]

lemma vert_one : P.vert 1 = 1 := P.act_one

lemma act_bijective [C.Full] {T : D.Bop} (r : scriptBopRat D T)
    (h : ∀ σ, Bijective (P.vert (T σ))) : Bijective (P.act T) := by
  have hi : Injective (P.act T) := by
    intro x y he
    have hp (σ) : P.pr {σ} x = P.pr {σ} y := by
      apply (h σ).1
      simpa only [← Hom.mul_apply, P.pr_mul_act σ r] using congrArg (P.pr {σ}) he
    calc
      x = (1 : Stage.Obj.Hom V V) x := rfl
      _ = (1 : Stage.Obj.Hom V V) y := by simp only [← P.sum_pr, Hom.sum_apply, hp]
      _ = y := rfl

  exact ⟨hi, Hom.range_eq_top.mp (eq_of_len_eq le_top (Hom.len_map_of_injective hi ⊤))⟩

lemma twoWay_bijective {T : D.R} (r : Jets.TwoWay D.n T) : Bijective (P.vert T) := by
  have l : P.vert (Ring.inverse T) * P.vert T = 1 := by
    rw [← P.vert_mul r.2.2 r.2.1, Ring.inverse_mul_cancel _ r.1, P.vert_one]
  have k : P.vert T * P.vert (Ring.inverse T) = 1 := by
    rw [← P.vert_mul r.2.1 r.2.2, Ring.mul_inverse_cancel _ r.1, P.vert_one]
  exact ⟨(show LeftInverse (P.vert (Ring.inverse T)) (P.vert T) from
    fun x => by rw [← Hom.mul_apply, l, Hom.one_apply]).injective,
    (show RightInverse (P.vert (Ring.inverse T)) (P.vert T) from
    fun x => by rw [← Hom.mul_apply, k, Hom.one_apply]).surjective⟩

end Conjectures.Bsd.ShaAvImpossibleV1.BAction

namespace Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye
open Conjectures.Bsd.ShaActivationLower.Branch
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : P.Eye) {A : D.Bop}

theorem trace_bot : e.trace ⊥ = ⊥ := by
  refine (eq_of_len_eq bot_le ?_).symm
  rw [e.len_trace, AR.len_bot, AR.len_bot, mul_zero]

theorem map_trace_projector (a : e.Valid A) (p : A * A = A)
    {X} (hx : (P.act A).Stable X) :
    (e.see A).map (e.trace X) = e.trace ((P.act A).map X) := by
  apply (e.map_trace_le a le_rfl).antisymm
  have b : e.Valid (1-A) := ShaActivationLower.Branch.Valid.sub ShaActivationLower.Branch.Valid.one a
  have hz : (P.act (1-A)).map ((P.act A).map X) ≤ ⊥ := by
    rw [← Hom.mul_map, ← P.toBAction.act_mul' b.rat a.rat, sub_mul, p]
    rw [one_mul, sub_self, FSBase.BAct.act_zero, Hom.zero_map]
  have h := e.map_trace_le b hz
  rw [e.trace_bot, e.see_sub ShaActivationLower.Branch.Valid.one a, e.see_one] at h
  intro y hy
  have : (1-e.see A) y = 0 := h (Hom.mem_map.mpr ⟨_,hy,rfl⟩)
  rw [Hom.sub_apply, Hom.one_apply, sub_eq_zero] at this
  exact Hom.mem_map.mpr ⟨y, e.trace_mono hx hy, this.symm⟩

theorem range_projector (a : e.Valid A) (p : A * A = A) :
    (e.see A).range = e.trace (P.act A).range := by
  have h := e.map_trace_projector a p (X := ⊤) le_top
  rwa [e.trace_top] at h
lemma trace_inf_range {A : D.Bop} (a : e.Valid A) (p : A * A = A)
    {X} (hx : (P.act A).Stable X) :
    e.trace (X ⊓ (P.act A).range) = e.trace X ⊓ e.trace (P.act A).range := by
  have r : P.act A * P.act A = P.act A := by rw [← P.toBAction.act_mul' a.rat a.rat, p]
  have t : e.see A * e.see A = e.see A := by rw [← e.see_mul a a, p]
  have hy : (e.see A).Stable (e.trace X) := e.map_trace_le a hx
  rw [← Hom.map_eq_inf r hx, ← e.range_projector a p, ← Hom.map_eq_inf t hy]
  exact (e.map_trace_projector a p hx).symm

end Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye

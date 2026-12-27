import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.JacobianCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from ProductLattice and ProductGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/-! All windows are taken in exponential coordinates of the algebra.
Digits will refer to coefficient coordinates before exponentiation. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology ENNReal
namespace Quartic5.LogGrid
open Semi

variable {v w x y : Space} {r s δ : ℝ} {V : Finset Space}

def blockBox (a : Space) (r : ℝ) : Set Space :=
  Semi.box (fun _ => True) a (fun i => a i + r)

lemma block_iff : x ∈ blockBox v r ↔ ∀ i, v i ≤ x i ∧ x i < v i + r := by
  simp only [blockBox,mem_box,ite_true]

lemma block_zero : x ∈ blockBox 0 r ↔ ∀ i, 0 ≤ x i ∧ x i < r := by
  simp only [block_iff,Pi.zero_apply,zero_add]

lemma block_measure (a : Space) (hr : 0 ≤ r) : vol (blockBox a r) = r^4 := by
  simp [blockBox,vol,volume_real_box,hr]

lemma block_measurable (a : Space) (r : ℝ) : MeasurableSet (blockBox a r) := by
  simp only [blockBox,Semi.box,ite_true]
  exact (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)

lemma block_bounded (a : Space) (r : ℝ) : Bornology.IsBounded (blockBox a r) :=
  box_bounded ..

lemma block_norm (h : x ∈ blockBox 0 r) : ‖x‖ ≤ r := by
  have hh := block_zero.mp h
  have hr := (hh 0).1.trans (hh 0).2.le
  rw [pi_norm_le_iff_of_nonneg hr]
  exact fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (hh i).1];exact (hh i).2.le

lemma mem_sub_block : x ∈ blockBox v r ↔ x-v ∈ blockBox 0 r := by
  rw [block_iff,block_zero]
  apply forall_congr'
  intro i
  rw [Pi.sub_apply]
  constructor
  · rintro ⟨ha,hb⟩;exact ⟨by linarith,by linarith⟩
  rintro ⟨ha,hb⟩;exact ⟨by linarith,by linarith⟩

def cell (v : Space) (r : ℝ) : Set Space := chart v '' blockBox 0 r
def patch (V : Finset Space) (r : ℝ) : Set Space := ⋃ v ∈ V, cell v r

lemma mem_patch : w ∈ patch V r ↔ ∃ v ∈ V, w ∈ cell v r := by simp [patch]

lemma cell_mono (v : Space) (h : r ≤ s) : cell v r ⊆ cell v s := by
  apply Set.image_mono
  intro y hy
  exact block_zero.mpr fun i => ⟨(block_zero.mp hy i).1,(block_zero.mp hy i).2.trans_le h⟩

lemma cell_mul (hx : x ∈ cell v r) (hy : y ∈ cell w s) :
    times x y ∈ cell (times v w) (r+s) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [chart_mul]
  exact ⟨a+b,block_zero.mpr fun i =>
    ⟨add_nonneg (block_zero.mp ha i).1 (block_zero.mp hb i).1, add_lt_add
        (block_zero.mp ha i).2 (block_zero.mp hb i).2⟩,rfl⟩

lemma cell_shift (v a : Space) (r : ℝ) : cell (chart v a) r = chart v '' blockBox a r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨a+y,mem_sub_block.mpr (by rw [add_sub_cancel_left]; exact hy),chart_add _ _ _⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨y-a,mem_sub_block.mp hy,by rw [← chart_add,add_sub_cancel]⟩

lemma cell_bounded (_hv : solid v) (r : ℝ) : Bornology.IsBounded (cell v r) :=
  chart_bounded _ (block_bounded ..)

lemma cell_measurable (hv : solid v) (hr : tiny r) (hs : s ≤ 2000*r) :
    MeasurableSet (cell v s) :=
  (block_measurable ..).image_of_continuousOn_injOn (chart_cont _).continuousOn
    ((chart_inj hv).mono (fun x hx => hr.cut x ((block_norm hx).trans hs)))

def simpleVol (v : Space) (r : ℝ) := jac v * r^4

lemma simple_nonneg (v : Space) (_hr : 0 ≤ r) : 0 ≤ simpleVol v r :=
  mul_nonneg (abs_nonneg _) (by positivity)

lemma cell_volume (v : Space) (hr : tiny r) (h : 0 ≤ s) (hs : s ≤ 2000*r) :
    (1-fluct)*simpleVol v s ≤ vol (cell v s) ∧
      vol (cell v s) ≤ (1+fluct)*simpleVol v s := by
  simpa only [cell,simpleVol,block_measure _ h] using
    volume_chart v hr (block_measurable 0 s) (fun _ hx => (block_norm hx).trans hs)

lemma cell_vol_pos (hv : solid v) (hr : 0 < r) : 0 < vol (cell v r) := by
  obtain ⟨s,hs,hl⟩ := (tiny_late.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))).exists
  have hb := cell_volume v hs hs.pos.le (by linarith only [hs.pos])
  have hp : 0 < jac v := jac_pos hv
  have h0 : 0 < 1-fluct := by linarith only [fluct_small]
  have hh := hs.pos
  exact lt_of_lt_of_le (by unfold simpleVol;positivity : 0 < (1-fluct)*simpleVol v s)
    (hb.1.trans (vol_mono (cell_bounded hv r) (cell_mono v (le_of_lt hl))))

lemma patch_volume (hr : tiny r) (hs : s ≤ 2000*r) (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u s) (cell v s)) :
    vol (patch V s) = ∑ v ∈ V, vol (cell v s) := by
  unfold vol patch
  rw [measureReal_biUnion_finset (f:=fun v => cell v s)
    (fun u hu v hv' h => hd u hu v hv' h)
    (fun u hu => cell_measurable (hv u hu) hr hs)
    (fun u hu => (cell_bounded (hv u hu) s).measure_lt_top.ne)]

structure Regular (W : Set Space) : Prop where
  bounded : Bornology.IsBounded W
  boundary : volume (frontier W) = 0
  away : ∀ x ∈ closure W, solid x

theorem box_frontier (pos : Fin 4 → Prop) (a b : Space) :
    volume (frontier (Semi.box pos a b)) = 0 := by
  let I := Set.pi Set.univ (fun i => Set.Ioo (a i) (b i))
  have ho : IsOpen I := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hl : I ⊆ Semi.box pos a b := by
    intro x hx
    refine mem_box.mpr fun i => ?_
    have h := hx i (Set.mem_univ i)
    split
    · exact ⟨h.1.le,h.2⟩
    exact ⟨h.1,h.2.le⟩
  have hu := box_sub pos a b
  have hc : closure (Semi.box pos a b) ⊆ Set.Icc a b := closure_minimal hu isClosed_Icc
  have hL := interior_maximal hl ho
  have hi : volume I = volume (Set.Icc a b) := by
    rw [Real.volume_Icc_pi]
    simp [I,volume_pi_pi,Real.volume_Ioo]
  apply measure_mono_null (Set.sdiff_subset_sdiff hc hL)
  rw [measure_sdiff (hl.trans hu) ho.measurableSet.nullMeasurableSet
    (hi.symm ▸ isCompact_Icc.measure_lt_top.ne),hi,tsub_self]


lemma regular_image {S : Set Space} (hv : solid v) (hb : Bornology.IsBounded S)
    (hf : volume (frontier S) = 0) : Regular (chart v '' S) := by
  have hc : closure (chart v '' S) ⊆ chart v '' closure S :=
    closure_minimal (Set.image_mono subset_closure) (hb.isCompact_closure.image (chart_cont _)).isClosed
  refine ⟨chart_bounded _ hb,?_,?_⟩
  · refine measure_mono_null (t:=chart v '' frontier S) ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((chart_smooth v).differentiable (by decide)).differentiableOn hf)
    rintro y ⟨hy,hn⟩
    obtain ⟨x,hx,rfl⟩ := hc hy
    refine ⟨x,⟨hx,fun h => hn ?_⟩,rfl⟩
    exact interior_maximal (Set.image_mono interior_subset)
      (chart_open hv _ isOpen_interior) (Set.mem_image_of_mem _ h)
  intro y hy
  obtain ⟨x,_,rfl⟩ := hc hy
  exact chart_solid hv _

lemma cell_regular (hv : solid v) (r : ℝ) : Regular (cell v r) :=
  regular_image hv (block_bounded ..) (box_frontier ..)

theorem patch_regular (hv : ∀ v ∈ V, solid v) (r : ℝ) : Regular (patch V r) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [patch,notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    constructor
    · exact Bornology.isBounded_empty
    · simp
    · simp
  | insert v V h ih =>
    have hu := cell_regular (hv v (mem_insert_self _ _)) r
    have hw := ih fun w hw => hv w (mem_insert_of_mem hw)
    have he : patch (insert v V) r = cell v r ∪ patch V r := by
      simp [patch]
    rw [he]
    refine ⟨hu.bounded.union hw.bounded,
      measure_mono_null (frontier_union_subset _ _) (measure_union_null
        (measure_mono_null Set.inter_subset_left hu.boundary)
        (measure_mono_null Set.inter_subset_right hw.boundary)),?_⟩
    rw [closure_union]
    exact fun x hx => hx.elim (hu.away x) (hw.away x)


end Quartic5.LogGrid
end

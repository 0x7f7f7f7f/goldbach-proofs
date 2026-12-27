import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowScale

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ProductGrid, revision 2e79e8c715 (Apache-2.0).

/-!
Rectangular log domains and their images. Regularity includes a null
boundary and positive distance of the closure from each coordinate divisor.
-/
open MeasureTheory Set Filter Metric
open scoped Classical Topology
noncomputable section

namespace Quartic3.LogGrid
open Semi

def rect (u : Space) (r : ℝ) : Set Space :=
  box (fun _ => True) u (fun i => u i + r)

def cell (v : Space) (r : ℝ) : Set Space :=
  curve v '' rect 0 r

def patch (V : Finset Space) (r : ℝ) : Set Space := ⋃ v ∈ V, cell v r

structure Regular (W : Set Space) : Prop where
  bounded : Bornology.IsBounded W
  boundary : volume (frontier W) = 0
  away : ∀ x ∈ closure W, solid x

variable {v w x y u : Space} {r t : ℝ} {V : Finset Space}

lemma mem_rect : x ∈ rect u r ↔ ∀ i, u i ≤ x i ∧ x i < u i + r := by
  simp only [rect,mem_box,if_true]

lemma mem_rect_zero : x ∈ rect 0 r ↔ ∀ i, 0 ≤ x i ∧ x i < r := by
  simp only [mem_rect,Pi.zero_apply,zero_add]

lemma rect_measurable (u : Space) (r : ℝ) : MeasurableSet (rect u r) := by
  simp only [rect,box,if_true]
  exact (measurableSet_pi countable_univ).mpr (.inl fun _ _ => measurableSet_Ico)

lemma rect_bounded (u : Space) (r : ℝ) : Bornology.IsBounded (rect u r) :=
  box_bounded _ _ _

lemma rect_volume (u : Space) (hr : 0 ≤ r) : volume.real (rect u r) = r^4 := by
  simp [rect,volume_real_box,max_eq_left hr]

lemma rect_boundary (u : Space) (r : ℝ) : volume (frontier (rect u r)) = 0 := by
  apply Set.OrdConnected.null_frontier
  unfold rect box
  apply Set.ordConnected_pi
  intro i _
  simp only [if_true]
  infer_instance

lemma rect_norm (hx : x ∈ rect 0 r) : ‖x‖ ≤ r := by
  have hr := mem_rect_zero.mp hx
  rw [pi_norm_le_iff_of_nonneg ((hr 0).1.trans (hr 0).2.le)]
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hr i).1]
  exact (hr i).2.le

lemma mem_cell : x ∈ cell v r ↔ ∃ s : Space, (∀ i, 0 ≤ s i ∧ s i < r) ∧ curve v s = x := by
  simp only [cell,Set.mem_image,mem_rect_zero]

lemma cell_mono (v : Space) (h : r ≤ t) : cell v r ⊆ cell v t := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,mem_rect_zero.mpr fun i => ⟨(mem_rect_zero.mp hu i).1,
    (mem_rect_zero.mp hu i).2.trans_le h⟩,rfl⟩

lemma mem_patch : w ∈ patch V r ↔ ∃ v ∈ V, w ∈ cell v r := by simp [patch]

lemma cell_mul (hx : x ∈ cell v r) (hy : y ∈ cell w t) :
    times x y ∈ cell (times v w) (r+t) := by
  obtain ⟨s,hs,rfl⟩ := mem_cell.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_cell.mp hy
  exact mem_cell.mpr ⟨s+a,fun i => ⟨add_nonneg (hs i).1 (ha i).1, add_lt_add (hs i).2 (ha i).2⟩,
    (curve_mul v w s a).symm⟩

lemma curve_rect (v u : Space) (r : ℝ) : cell (curve v u) r = curve v '' rect u r := by
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨u+s,mem_rect.mpr fun i => ?_,curve_add ..⟩
    have := mem_rect_zero.mp hs i
    rw [Pi.add_apply]
    exact ⟨le_add_of_nonneg_right this.1,add_lt_add_right this.2 _⟩
  rintro ⟨s,hs,rfl⟩
  refine ⟨s-u,mem_rect_zero.mpr fun i => ?_,by rw [← curve_add,add_sub_cancel]⟩
  have := mem_rect.mp hs i
  rw [Pi.sub_apply]
  constructor <;> linarith only [this.1,this.2]

lemma curve_closure (v : Space) {U : Set Space} (hb : Bornology.IsBounded U) :
    closure (curve v '' U) ⊆ curve v '' closure U :=
  closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image (curve_cont v)).isClosed

lemma curve_bounded (v : Space) {U : Set Space} (hb : Bornology.IsBounded U) :
    Bornology.IsBounded (curve v '' U) :=
  (hb.isCompact_closure.image (curve_cont v)).isBounded.subset (image_mono subset_closure)

theorem cell_bounded (_hv : solid v) (r : ℝ) : Bornology.IsBounded (cell v r) :=
  curve_bounded v (rect_bounded _ _)

theorem cell_regular (hv : solid v) (r : ℝ) : Regular (cell v r) := by
  refine ⟨cell_bounded hv r,?_,?_⟩
  · apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (curve_diff hv).differentiableOn (rect_boundary 0 r))
    intro x hx
    obtain ⟨s,hs,rfl⟩ := curve_closure v (rect_bounded 0 r) hx.1
    refine ⟨s,⟨hs,fun h => hx.2 ?_⟩,rfl⟩
    exact interior_maximal (image_mono interior_subset) (curve_open hv _ isOpen_interior)
      (mem_image_of_mem _ h)
  intro x hx
  obtain ⟨s,_,rfl⟩ := curve_closure v (rect_bounded 0 r) hx
  exact curve_solid hv s

lemma cell_measurable (hv : solid v) (hr : r ≤ 1) : MeasurableSet (cell v r) := by
  apply (rect_measurable _ _).image_of_continuousOn_injOn (curve_cont v).continuousOn
  intro s hs t ht he
  refine curve_inj hv he ?_
  have h₁ := mem_rect_zero.mp hs 3
  have h₂ := mem_rect_zero.mp ht 3
  rw [abs_lt]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hr,Real.pi_gt_three]

theorem cell_vol_pos (hv : solid v) (hr : 0 < r) : 0 < vol (cell v r) := by
  let U := Set.pi Set.univ (fun _ : Fin 4 => Set.Ioo 0 r)
  have ho : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hn : U.Nonempty := ⟨fun _ => r/2, fun _ _ => ⟨half_pos hr,half_lt_self hr⟩⟩
  have hsub : curve v '' U ⊆ cell v r := by
    apply Set.image_mono
    exact fun _ hx => mem_rect_zero.mpr fun i => ⟨(hx i (mem_univ i)).1.le,(hx i (mem_univ i)).2⟩
  have hp : 0 < volume (cell v r) :=
    ((curve_open hv _ ho).measure_pos volume (hn.image _)).trans_le (measure_mono hsub)
  exact div_pos (ENNReal.toReal_pos hp.ne' (cell_bounded hv r).measure_lt_top.ne) covol_pos

theorem cell_squeeze (v u : Space) (hr : 0 ≤ r)
    (h : rect u r ⊆ closedBall 0 chartRadius) :
    (1-1/10^26) * (size v * r^4 / covol) ≤ vol (cell (curve v u) r) ∧
    vol (cell (curve v u) r) ≤ (1+1/10^26) * (size v * r^4 / covol) := by
  rw [curve_rect,←rect_volume u hr]
  exact curve_mass v h

theorem cell_base (v : Space) (hr : 0 ≤ r) (h : r ≤ chartRadius) :
    (1-1/10^26) * (size v * r^4 / covol) ≤ vol (cell v r) ∧
    vol (cell v r) ≤ (1+1/10^26) * (size v * r^4 / covol) := by
  have hs : rect 0 r ⊆ closedBall 0 chartRadius :=
    fun _ hx => mem_closedBall_zero_iff.mpr ((rect_norm hx).trans h)
  simpa only [curve_zero] using cell_squeeze v 0 hr hs

open Finset in
theorem patch_volume (hr : r ≤ 1) (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u r) (cell v r)) :
    vol (patch V r) = ∑ v ∈ V, vol (cell v r) := by
  unfold vol patch
  rw [measureReal_biUnion_finset (f:=fun v => cell v r)
    (fun u hu v hv' h => hd u hu v hv' h)
    (fun u hu => cell_measurable (hv u hu) hr)
    (fun u hu => (cell_bounded (hv u hu) r).measure_lt_top.ne),sum_div]


open Finset in
theorem patch_regular (hv : ∀ v ∈ V, solid v) (r : ℝ) : Regular (patch V r) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [patch,Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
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


/-- All subcells, including a margin for lattice discrepancies, are inside the chart. -/
def tiny (r : ℝ) := 0 < r ∧ 1002 * r ≤ chartRadius / 4

structure Layout (t r : ℝ) (V : Finset Space) : Prop where
  small : tiny r
  solid : ∀ v ∈ V, Semi.solid v
  separate : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))
  inside : patch V (1002*r) ⊆ body t
  large : 15.78 ≤ vol (patch V (1000*r))

end Quartic3.LogGrid

namespace Quartic3.Semi
open LogGrid

def cube (d : ℝ) := cell ident d

theorem cube_bounded (d : ℝ) : Bornology.IsBounded (cube d) := cell_bounded solid_ident d
theorem cube_frontier (d : ℝ) : volume (frontier (cube d)) = 0 := (cell_regular solid_ident d).boundary
theorem cube_pos {d : ℝ} (hd : 0 < d) : 0 < vol (cube d) := cell_vol_pos solid_ident hd

structure GoodWindow (t d : ℝ) (Ω : Set Space) : Prop where
  hd : 0 < d
  hd1 : d ≤ chartRadius / 4
  bounded : Bornology.IsBounded Ω
  frontier_null : volume (frontier Ω) = 0
  away : ∀ x ∈ closure Ω, solid x
  volume_pos : 0 < vol Ω
  inside : ∀ x ∈ cube d, ∀ y ∈ Ω, times x y ∈ body t

def primes (t : ℝ) (Ω : Set Space) (A : ℝ) (M : Level) (w : Residue.Ring M) : Finset Quad :=
  (points t ((fun s : Space => A⁻¹ • s) ⁻¹' Ω)).filter fun x => good x ∧ Residue.res M x = w


end Quartic3.Semi

namespace Quartic3.LogGrid
open Semi
theorem Layout.window {t r : ℝ} {V : Finset Space} (h : Layout t r V) :
    GoodWindow t r (patch V (1000*r)) := by
  have hr := h.small.1
  have hw := patch_regular h.solid (1000*r)
  refine ⟨hr,by linarith only [hr,h.small.2],hw.bounded,hw.boundary,hw.away,
    lt_of_lt_of_le (by norm_num) h.large,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,hy⟩ := mem_patch.mp hy
  have hm := cell_mul (show x ∈ cell ident r from hx) hy
  rw [ident_times] at hm
  exact h.inside (mem_patch.mpr ⟨v,hv,cell_mono v (by linarith only [hr]) hm⟩)

end Quartic3.LogGrid
end

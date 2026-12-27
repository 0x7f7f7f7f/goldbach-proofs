import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.StripCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- The finite patch selection adapts the compact approximation in ProductGrid,
from dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

structure Layout (t r : ℝ) (V : Finset Space) : Prop where
  small : tiny r
  solid : ∀ v ∈ V, LogGrid.solid v
  separate : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))
  inside : patch V (1002*r) ⊆ body t
  large : 15.8 ≤ vol (patch V (1000*r))

variable {r q : ℝ} {V : Finset Space}

abbrev Address := Fin 4 → ℤ

def addr (q : ℝ) (x : Space) : Address := fun i => ⌊x i / q⌋

def bottom (q : ℝ) (k : Address) : Space := fun i => k i * q

def slot (q : ℝ) (k : Address) := blockBox (bottom q k) q

lemma mem_slot {x : Space} {k : Address} (hq : 0 < q) :
    x ∈ slot q k ↔ addr q x = k := by
  rw [slot,block_iff,funext_iff]
  refine forall_congr' fun i => ?_
  simp only [bottom,addr,Int.floor_eq_iff,le_div_iff₀ hq,div_lt_iff₀ hq,add_mul,one_mul]

lemma slot_cell (σ : Signs) (q : ℝ) (k : Address) :
    cell (chart (branch σ) (bottom q k)) q = chart (branch σ) '' slot q k :=
  cell_shift (branch σ) _ _

lemma slot_dist {k : Address} {x y : Space} (hx : x ∈ slot q k) (hy : y ∈ slot q k) :
    dist x y ≤ 2*q := by
  rw [dist_eq_norm,← sub_sub_sub_cancel_right x y (bottom q k)]
  have h₁ := block_norm (mem_sub_block.mp hx)
  have h₂ := block_norm (mem_sub_block.mp hy)
  exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

lemma shrink (hr : tiny r) (v : Space) :
    0.988*vol (cell v (1002*r)) ≤ vol (cell v (1000*r)) := by
  have hh := hr.pos
  have ha := cell_volume v hr (show 0 ≤ 1002*r by positivity) (by linarith only [hh])
  have hb := cell_volume v hr (show 0 ≤ 1000*r by positivity) (by linarith only [hh])
  have hn := simple_nonneg v hh.le
  unfold fluct simpleVol at *
  linarith only [ha.2,hb.1,hn]

lemma patch_shrink (hr : tiny r) (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) :
    0.988*vol (patch V (1002*r)) ≤ vol (patch V (1000*r)) := by
  have hh := hr.pos
  have sub (u : Space) : cell u (1000*r) ⊆ cell u (1002*r) :=
    cell_mono _ (by linarith only [hh])
  rw [patch_volume hr (by linarith only [hh]) hv hd,
    patch_volume hr (s:=1000*r) (by linarith only [hh]) hv
      (fun u hu v hv h => (hd u hu v hv h).mono (sub u) (sub v)),mul_sum]
  exact sum_le_sum fun v _ => shrink hr v

lemma finite_cover {S : Signs → Set Space} (t : ℝ) (hq : 0 < q)
    (hs : ∀ σ, ∀ x ∈ S σ, Metric.ball x (3*q) ⊆ inside σ)
    (hmass : ENNReal.ofReal 15.999 < volume (cover S)) :
    ∃ V : Finset Space, (∀ v ∈ V, solid v) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q)) ∧
      patch V q ⊆ body t ∧ 15.999 ≤ vol (patch V q) := by
  let J := {k : Signs × Address // (slot q k.2 ∩ S k.1).Nonempty}
  let base (j : J) := chart (branch j.val.1) (bottom q j.val.2)
  have hvalid (j : J) : slot q j.val.2 ⊆ inside j.val.1 := by
    intro y hy
    obtain ⟨x,hx,hx'⟩ := j.property
    exact hs _ x hx' (Metric.mem_ball.mpr ((slot_dist hy hx).trans_lt (by linarith only [hq])))
  let cells (F : Finset J) := patch (F.image base) q
  have hmono : Monotone cells := by
    intro F G hFG y hy
    obtain ⟨v,hv,hy'⟩ := mem_patch.mp hy
    exact mem_patch.mpr ⟨v,image_subset_image hFG hv,hy'⟩
  have hfull : cover S ⊆ ⋃ F : Finset J, cells F := by
    intro y hy
    obtain ⟨σ,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    let j : J := ⟨(σ,addr q x),⟨x,(mem_slot hq).mpr rfl,hx⟩⟩
    refine Set.mem_iUnion.mpr ⟨{j},mem_patch.mpr ⟨base j,mem_image_of_mem _ (mem_singleton_self _),?_⟩⟩
    unfold base
    rw [slot_cell]
    exact Set.mem_image_of_mem _ ((mem_slot hq).mpr rfl)
  have hbig : ENNReal.ofReal 15.999 < ⨆ F : Finset J, volume (cells F) := by
    rw [← hmono.measure_iUnion]
    exact hmass.trans_le (measure_mono hfull)
  obtain ⟨F,hF⟩ := lt_iSup_iff.mp hbig
  let V := F.image base
  have hv : ∀ v ∈ V, solid v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact chart_solid (branch_solid _) _
  have hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q) := by
    intro u hu v hv' hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    unfold base
    rw [slot_cell,slot_cell,Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hσ := branch_inj he
    rw [hσ] at he
    have heq := chart_inj (branch_solid _) (hvalid j hy).1 (hvalid i hx).1 he
    subst y
    exact hne (congrArg base (Subtype.ext (Prod.ext hσ.symm
      (((mem_slot hq).mp hx).symm.trans ((mem_slot hq).mp hy)))))
  have hsub : patch V q ⊆ body t := by
    intro y hy
    obtain ⟨v,hv',hy'⟩ := mem_patch.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    unfold base at hy'
    rw [slot_cell] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'
    exact inside_body t (hvalid j hx)
  have hfin : volume (patch V q) ≠ ∞ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hsub)
  refine ⟨V,hv,hd,hsub,?_⟩
  change ENNReal.ofReal 15.999 < volume (patch V q) at hF
  have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hF
  rw [ENNReal.toReal_ofReal (by norm_num)] at hh
  exact hh.le

theorem exists_patch (t : ℝ) : ∃ r V, Layout t r V := by
  obtain ⟨δ,hδ,S,hS,hs⟩ := coreSet_large
  obtain ⟨r,hr,hr'⟩ := (tiny_late.and (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < δ/4000 by positivity)))).exists
  change r < δ/4000 at hr'
  have h0 := hr.pos
  have hi : 3*(1002*r) ≤ δ := by linarith only [hr',hδ]
  obtain ⟨V,hv,hd,hu,hm⟩ := finite_cover t (by positivity : 0 < 1002*r)
    (fun σ x h => (Metric.ball_subset_ball hi).trans (hs σ x h)) hS
  exact ⟨r,V,hr,hv,hd,hu,by linarith only [patch_shrink hr hv hd,hm]⟩

end Quartic5.LogGrid
end

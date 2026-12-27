import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.PolarGrid

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ProductGrid, revision 2e79e8c715 (Apache-2.0).

open MeasureTheory Real Finset Filter
open scoped Classical Topology ENNReal
noncomputable section
namespace Quartic3.LogGrid
open Semi

private lemma volume_narrow {r : ℝ} (hr : tiny r) {V : Finset Space}
    (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) :
    0.99 * vol (patch V (1002*r)) ≤ vol (patch V (1000*r)) := by
  have h₁ := hr.1
  have h₂ := hr.2
  have hc := chartScale.small
  have ho : 1000*r ≤ 1002*r := by linarith
  have hd' (u : Space) (hu : u ∈ V) (v : Space) (hv' : v ∈ V) (hne : u ≠ v) :
      Disjoint (cell u (1000*r)) (cell v (1000*r)) :=
    (hd u hu v hv' hne).mono (cell_mono u ho) (cell_mono v ho)
  have hwide : 1002*r ≤ 1 := by linarith
  rw [patch_volume hwide hv hd, patch_volume (ho.trans hwide) hv hd', mul_sum]
  refine sum_le_sum fun v hv' => ?_
  have h₃ := (cell_base v (show 0 ≤ 1002*r by positivity) (by linarith)).2
  have h₄ := (cell_base v (show 0 ≤ 1000*r by positivity) (by linarith)).1
  refine (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 0.99)).trans (le_trans ?_ h₄)
  have h : 0 ≤ size v * r^4 / covol :=
    div_nonneg (mul_nonneg (size_nonneg v) (by positivity)) covol_pos.le
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

set_option maxHeartbeats 850000 in
theorem exists_patch {t : ℝ} (ht : t^4 = 3) : ∃ r V, Layout t r V := by
  let a : Space := fun _ => 0.9999
  let B := realMap t '' Set.Icc (-a) a
  let U := equiv ht '' Metric.ball (0:Space) 1
  let A := B \ {y : Space | ¬solid y}
  have hcompact : IsCompact B := isCompact_Icc.image (equiv ht).continuous
  have hU : IsOpen U := (equiv ht).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hBU : B ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨x, ?_, equiv_apply ht x⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    have hxl := hx.1 i
    have hxu := hx.2 i
    change -(0.9999:ℝ) ≤ x i at hxl
    change x i ≤ (0.9999:ℝ) at hxu
    exact ⟨by linarith,by linarith⟩
  have hUbody : U ⊆ body t := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨x, ⟨fun i => ?_, fun i => ?_⟩, (equiv_apply ht x).symm⟩
    all_goals
      have hi := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mp
        (by simpa [Metric.mem_ball] using hx : ‖x‖ < 1) i
      rw [Real.norm_eq_abs, abs_lt] at hi
      first | exact hi.1.le | exact hi.2.le

  have hc := covol_pos
  have hmass : ENNReal.ofReal (covol*15.99) < volume A := by
    have he : vol B = (2*0.9999:ℝ)^4 := by
      rw [vol_image ht,Semi.volume_real_Icc]
      norm_num [a,sup_eq_left]
    have hB₀ : volume B ≠ ∞ := hcompact.measure_lt_top.ne
    rw [measure_sdiff_null null_nonsolid]
    have hreal : covol*15.99 < (volume B).toReal := by
      rw [mul_comm,← lt_div_iff₀ hc]
      exact (by norm_num : (15.99:ℝ) < (2*0.9999)^4).trans_eq he.symm
    exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos hc (by norm_num)).trans hreal)).mpr hreal |>.trans_eq
      (ENNReal.ofReal_toReal hB₀)
  obtain ⟨δ, hδ, hinside⟩ := hcompact.exists_thickening_subset_open hU hBU
  obtain ⟨L,hL⟩ := isBounded_iff_forall_norm_le.mp hcompact.isBounded
  let C := max L 1
  have hC : 0 ≤ C := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_right _ _)

  have hc' : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let cap := min (chartRadius/4) (δ/(16*C))
  have hcap : 0 < cap := lt_min (div_pos chartScale.positive (by norm_num)) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*Real.pi/cap)
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
  let q := 2*Real.pi/m
  have hq : 0 < q := by unfold q; positivity
  have hqm : q*m = 2*Real.pi := div_mul_cancel₀ _ hm'.ne'
  have hqcap : q < cap := by
    rw [div_lt_iff₀ hcap] at hm
    rw [show q = 2*Real.pi/m from rfl,div_lt_iff₀ hm',mul_comm cap]
    exact hm
  have hsmall : q ≤ chartRadius/4 := (lt_min_iff.mp hqcap).1.le
  have hdist : 16*C*q < δ := (lt_div_iff₀' (by positivity)).mp (lt_min_iff.mp hqcap).2
  let J := {k : PolarIndex // (cell (node q k) q ∩ A).Nonempty}
  let cells (F : Finset J) := patch (F.image (fun j => node q j.val)) q
  have hmono : Monotone cells := by
    intro F G hFG y hy
    obtain ⟨v,hv,hy'⟩ := mem_patch.mp hy
    exact mem_patch.mpr ⟨v,image_subset_image hFG hv,hy'⟩
  have hfull : A ⊆ ⋃ F : Finset J, cells F := by
    intro y hy
    have hs : solid y := by
      by_contra h
      exact hy.2 h

    obtain ⟨p,hp⟩ := cell_at_node hq hs
    let j : J := ⟨p, ⟨y,hp,hy⟩⟩
    refine Set.mem_iUnion.mpr ⟨{j},mem_patch.mpr ⟨node q j.val,?_,hp⟩⟩
    exact mem_image.mpr ⟨j,mem_singleton_self _,rfl⟩
  have hbig : ENNReal.ofReal (covol*15.99) < ⨆ F : Finset J, volume (cells F) := by
    rw [← hmono.measure_iUnion]
    exact hmass.trans_le (measure_mono hfull)
  obtain ⟨F,hF⟩ : ∃ F : Finset J, ENNReal.ofReal (covol*15.99) < volume (cells F) := by
    by_contra! h
    exact hbig.not_ge (iSup_le h)
  let V := F.image (fun j => node q j.val)
  have hv : ∀ v ∈ V, solid v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact node_solid q j.val
  have hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q) := by
    intro u hu v hv' hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'

    exact nodes_disjoint hq hqm hne
  have hsub : patch V q ⊆ body t := by
    intro y hy
    obtain ⟨v,hv',hy'⟩ := mem_patch.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    obtain ⟨z,hz,hza⟩ := j.property
    refine hUbody (hinside (Metric.mem_thickening_iff.mpr ⟨z,hza.1,?_⟩))
    exact (dist_in_cell hsmall hy' hz ((hL z hza.1).trans (le_max_left _ _))).trans_lt hdist
  have hfin : volume (patch V q) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono hsub)
    exact (isCompact_Icc.image (equiv ht).continuous).measure_lt_top.ne
  have hvol : 15.99 ≤ vol (patch V q) := by
    change ENNReal.ofReal (covol*15.99) < volume (patch V q) at hF
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hF
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    change (covol*15.99:ℝ) < volume.real (patch V q) at hh

    exact (le_div_iff₀' hc).mpr hh.le
  let r := q/1002
  have he : 1002*r = q := by unfold r; ring
  have hr : tiny r := ⟨by unfold r; positivity,by rwa [he]⟩
  refine ⟨r,V,hr,hv,by rwa [he],by rwa [he],?_⟩
  have hl := volume_narrow hr hv (by rwa [he])
  rw [he] at hl
  linarith only [hl,hvol]

end Quartic3.LogGrid
end

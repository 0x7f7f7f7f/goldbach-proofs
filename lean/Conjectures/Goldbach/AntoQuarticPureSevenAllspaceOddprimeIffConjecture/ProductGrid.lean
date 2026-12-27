import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.PolarIndex

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.

/-! # A union of small logarithmic boxes covers most of the coefficient body -/

open Finset Real Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology
noncomputable section
namespace Quartic7.LogGrid
open Semi Coarse

lemma exp_short {q : ℝ} (hq : q ≤ 1002 * 0.00000001) : exp (4*q) ≤ 1.0001 := by
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-(4*q))) (exp_pos (4*q)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right hq (exp_pos (4*q)).le]

lemma volume_narrow {r : ℝ} {V : Finset Space} (hr : 0 < r) (h : r ≤ 0.00000001)
    (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) :
    0.99 * vol (patch V (1002*r)) ≤ vol (patch V (1000*r)) := by
  have hw : 1002*r ≤ 3 := by linarith
  have hn : 1000*r ≤ 3 := by linarith
  have hd' : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1000*r)) (cell v (1000*r)) :=
    fun u hu v hv' he => (hd u hu v hv' he).mono
      (cell_mono _ (by linarith)) (cell_mono _ (by linarith))
  rw [patch_volume hv hw hd,patch_volume hv hn hd',mul_sum]
  apply sum_le_sum
  intro v hv'
  have hl := (cell_squeeze (hv v hv') (by positivity) hn).1
  have hu := (cell_squeeze (hv v hv') (by positivity) hw).2
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (exp_short (show 1002*r ≤ 1002*0.00000001 by linarith))
    (simple_nonneg v (by positivity)))
  refine (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 0.99)).trans (le_trans ?_ hl)
  unfold simpleVol
  have hw' : 0 ≤ weight v * r^4 / covol := simple_nonneg v hr.le
  convert mul_le_mul_of_nonneg_right (by norm_num : (0.99:ℝ) * 1002^4 * 1.0001 ≤ 1000^4) hw' using 1 <;> ring

lemma chart_joint : Continuous (fun p : Space × Space => chart p.1 p.2) :=
  cmul_cont.comp (continuous_fst.prodMk (expo_cont.comp continuous_snd))

lemma around {B U : Set Space} (f : Space → Space → Space)
    (hf : Continuous (fun p : Space × Space => f p.1 p.2)) (hf0 : ∀ s, f s 0 = s)
    (hB : IsCompact B) (hU : IsOpen U) (h : B ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ B, ∀ s : Space, ‖s‖ < δ → f v s ∈ U := by
  have hh : B ×ˢ ({0} : Set Space) ⊆ (fun p : Space × Space => f p.1 p.2) ⁻¹' U := by
    rintro ⟨v,s⟩ ⟨hv,hs⟩
    change s = 0 at hs
    change f v s ∈ U
    rw [hs,hf0]; exact h hv
  obtain ⟨W,Z,_,ho,hw,hz,he⟩ := generalized_tube_lemma hB isCompact_singleton
    (hU.preimage hf) hh
  obtain ⟨δ,hδ,hsmall⟩ := Metric.isOpen_iff.mp ho 0 (hz (Set.mem_singleton 0))
  refine ⟨δ,hδ,fun v hv s hs => he (show (v,s) ∈ W ×ˢ Z from ⟨hw hv,hsmall ?_⟩)⟩
  simpa [Metric.mem_ball] using hs

lemma diff_rect {q : ℝ} (hq : 0 < q) {s u : Space} (hs : s ∈ rect 0 q) (hu : u ∈ rect 0 q) :
    ‖s-u‖ < q := by
  rw [pi_norm_lt_iff hq]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
  have hx := mem_rect.mp hs i
  have hy := mem_rect.mp hu i
  constructor <;> linarith

lemma grid_step {cap δ : ℝ} (hc : 0 < cap) (hd : 0 < δ) :
    ∃ r : ℝ, ∃ N : ℕ, 0 < r ∧ r ≤ cap ∧ r ≤ 0.00000001 ∧ 1002*r ≤ δ ∧ N*(1002*r) = π := by
  let e := min cap (min 0.00000001 (δ/1002))
  have he : 0 < e := lt_min hc (lt_min (by norm_num) (by positivity))
  obtain ⟨N,hN⟩ := exists_nat_gt (π/e)
  have hpos : 0 < (N:ℝ) := lt_trans (by positivity) hN
  let r := π/(N:ℝ)/1002
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ e := by
    have h : π/(N:ℝ) < e := (div_lt_iff₀ hpos).mpr
      (by rw [mul_comm];exact (div_lt_iff₀ he).mp hN)
    unfold r
    linarith
  obtain ⟨h1,h2⟩ := le_min_iff.mp hr'
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  refine ⟨r,N,hr,h1,h3,by linarith,?_⟩
  unfold r
  field_simp

set_option maxHeartbeats 600000 in
theorem exists_patch {t cap : ℝ} (ht : t^4 = 7) (hcap : 0 < cap) :
    ∃ r : ℝ, ∃ V : Finset Space, 0 < r ∧ r ≤ cap ∧ (∀ v ∈ V, solid v) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) ∧
      patch V (1002*r) ⊆ body t ∧ 15.8 ≤ vol (patch V (1000*r)) := by
  let a : Space := fun _ => 0.9999
  let B := realMap t '' Set.Icc (-a) a
  let U := equiv ht '' Metric.ball (0:Space) 1
  let A := B \ {y : Space | ¬covered y}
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
  have hmass : ENNReal.ofReal (covol*15.98) < volume A := by
    have he : vol B = (2*0.9999:ℝ)^4 := by
      rw [vol_image ht,Semi.volume_real_Icc]
      norm_num [a,sup_eq_left]
    have hB₀ : volume B ≠ ∞ := hcompact.measure_lt_top.ne
    rw [measure_sdiff_null null_uncovered]
    have hreal : covol*15.98 < (volume B).toReal := by
      rw [mul_comm]
      exact (lt_div_iff₀ hc).mp (show (15.98:ℝ) < vol B by rw [he]; norm_num)
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hreal)).mpr hreal |>.trans_eq
      (ENNReal.ofReal_toReal hB₀)
  obtain ⟨δ,hδ,hinside⟩ := around chart chart_joint chart_zero hcompact hU hBU
  obtain ⟨r,N,hr,hr',hrsmall,hrδ,hNr⟩ := grid_step hcap hδ
  let q := 1002*r
  have hq : 0 < q := by dsimp [q]; positivity
  let J := {k : Index // valid q k ∧ (cell (vertex q k) q ∩ A).Nonempty}
  let cells (F : Finset J) := patch (F.image (fun j => vertex q j.val)) q
  have hmono : Monotone cells := by
    intro F G hFG y hy
    obtain ⟨v,hv,hy'⟩ := mem_patch.mp hy
    exact mem_patch.mpr ⟨v,image_subset_image hFG hv,hy'⟩
  have hfull : A ⊆ ⋃ F : Finset J, cells F := by
    intro y hy

    have hs : covered y := by
      by_contra h
      exact hy.2 h
    let j : J := ⟨cellIndex q y,valid_index hq hNr hs,⟨y,cell_at_index hq hs,hy⟩⟩
    refine mem_iUnion.mpr ⟨{j}, mem_patch.mpr ⟨vertex q j.val, ?_, cell_at_index hq hs⟩⟩
    exact mem_image.mpr ⟨j, mem_singleton_self _, rfl⟩
  have hbig : ENNReal.ofReal (covol*15.98) < ⨆ F : Finset J, volume (cells F) := by
    rw [← hmono.measure_iUnion]
    exact hmass.trans_le (measure_mono hfull)
  obtain ⟨F,hF⟩ : ∃ F : Finset J, ENNReal.ofReal (covol*15.98) < volume (cells F) := by
    by_contra! h
    exact hbig.not_ge (iSup_le h)
  let V := F.image (fun j => vertex q j.val)
  have hv : ∀ v ∈ V, solid v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact vertex_solid q j.val
  have hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q) := by
    intro u hu v hv' hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    exact distinct hq i.property.1 j.property.1 (fun h => hne (congrArg (vertex q) h))
  have hsub : patch V q ⊆ body t := by
    intro y hy
    obtain ⟨v,hv',hy'⟩ := mem_patch.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'

    obtain ⟨z,hz,hza⟩ := j.property.2
    obtain ⟨s,hs,rfl⟩ := hy'
    obtain ⟨u,hu,rfl⟩ := hz
    have hl := hinside _ hza.1 (s-u) ((diff_rect hq hs hu).trans_le hrδ)
    rw [← chart_add,add_sub_cancel] at hl
    exact hUbody hl
  have hfin : volume (patch V q) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono hsub)
    exact (isCompact_Icc.image (equiv ht).continuous).measure_lt_top.ne

  have hvol : 15.98 ≤ vol (patch V q) := by
    change ENNReal.ofReal (covol*15.98) < volume (patch V q) at hF
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hF
    rw [ENNReal.toReal_ofReal (by positivity),mul_comm] at hh
    exact (le_div_iff₀ hc).mpr hh.le
  have hn := volume_narrow hr hrsmall hv hd
  refine ⟨r,V,hr,hr',hv,hd,hsub,?_⟩
  have hn' := mul_le_mul_of_nonneg_left hvol (by norm_num : (0:ℝ) ≤ 0.99)
  change 15.8 ≤ vol (patch V (1000*r))
  exact le_trans (by norm_num : (15.8:ℝ) ≤ 0.99 * 15.98) (hn'.trans hn)

end Quartic7.LogGrid

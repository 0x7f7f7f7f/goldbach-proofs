import Conjectures.TriangleLogSaving.Zc02.Population
import Conjectures.TriangleLogSaving.Zc02.Heavy
import Conjectures.TriangleLogSaving.Zc02.Regular

open Filter Finset
open scoped Classical
noncomputable section
namespace ZDensityWindow

private theorem split (Z H : Finset ℝ) (g y : ℝ) :
    wanted Z g y ≤ wanted H g y + wanted (Z \ H) g y := by
  simp only [wanted, mem_erase]
  split_ifs <;> first | omega | grind

theorem windows (hrh : RiemannHypothesis) :
    ∃ R M : ℝ, 1 ≤ R ∧ 0 < M ∧ ∀ᶠ T : ℝ in atTop,
      let b := 100*Real.log (3*T)
      ∃ Z G : Finset ℝ, full (3*T) Z ∧ (∀ y ∈ Z, 0 < mu y) ∧
        (2/1000:ℝ)*T*Real.log T ≤ G.card ∧
        ∀ g ∈ G, g ∈ Z ∧ T ≤ g ∧ g ≤ 2*T ∧ Can (b*g) R M (fun y => wanted Z g (y/b)) := by
  obtain ⟨D,hD,hf⟩ := far
  obtain ⟨k,hk⟩ := exists_nat_gt (100000:ℝ)
  have hd : 0 < D := by linarith
  refine ⟨200 + 2*(k:ℝ)*D, 8*((2:ℝ)^k*2^k), ?_, by positivity, ?_⟩
  · linarith [show 0 ≤ 2*(k:ℝ)*D by positivity]
  filter_upwards [population hrh, eventually_ge_atTop 1000] with T hp ht
  obtain ⟨Z,U,H,hZ,hm,hU,hH,hu,hh,hu',hh'⟩ := hp
  have ht' : 0 < T := by linarith
  let b := 100*Real.log (3*T)
  have hb : 1 ≤ b := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<3) (show 3 ≤ 3*T by linarith)
    unfold b
    linarith [Real.log_three_gt_d9]
  have hb' : 0 < b := by linarith
  have hz (y) (hy : y ∈ Z) : 0 < y := ((hZ y).mp hy).1.1
  have he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |b*x-b*y| :=
    fun x hx y hy hne => (hu' x hx).2.2 _ (mem_erase.mpr ⟨hne.symm,hU hy⟩)
  obtain ⟨G,hg,hg',hc⟩ := erase_heavy U H b hb' he (fun x hx => hz x (hH hx))
  refine ⟨Z,G,hZ,hm,?_,?_⟩
  · have hl := Real.log_nonneg (by linarith : 1 ≤ T)
    linarith only [hh,hu,hg',mul_nonneg ht'.le hl]
  intro g h
  obtain ⟨hgt,hg₂,hgd⟩ := hu' g (hg h)
  have h1 := one_le_mul_of_one_le_of_one_le hb (show 1 ≤ g by linarith)
  have hsep (y) (hy : y ∈ (Z \ H).erase g) : 1 ≤ |b*g-b*y| :=
    hgd y (mem_erase.mpr ⟨(mem_erase.mp hy).1,(mem_sdiff.mp (mem_erase.mp hy).2).1⟩)
  have hl := regular k (Z \ H) g b D hb' hD hf (fun _ hy => hz _ (mem_sdiff.mp hy).1)
    h1 hsep (fun x hx => le_trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
        (fun _ _ _ => Nat.cast_nonneg _)) ((hh' x hx).trans hk.le))
  refine ⟨hU (hg h),hgt,hg₂,?_⟩
  exact can_mono (mul_can (hc g h) hl) le_rfl le_rfl (fun y => split Z H g (y/b))

end ZDensityWindow

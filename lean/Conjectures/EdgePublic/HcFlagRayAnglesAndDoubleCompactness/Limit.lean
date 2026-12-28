import Mathlib

namespace RayComp

private theorem remove_error (x y C : ℝ)
    (h : ∀ s : ℝ, 1 ≤ s → x * s ≤ s * y + C) : x ≤ y := by
  by_contra! hxy
  let s := max 1 ((C + 1) / (x - y))
  have hs : 1 ≤ s := le_max_left _ _
  have hlarge : C + 1 ≤ s * (x - y) :=
    (div_le_iff₀ (sub_pos.mpr hxy)).mp (le_max_right _ _)
  linarith [h s hs]

theorem limit : (∀ (X:Type*) [MetricSpace X] (a:ℕ) (O:X) (A B:ℕ → ℝ → X)
 (d e:ℕ → Fin a → ℝ),
 let sq := fun v:Fin a → ℝ => ∑ i,∑ l,(v i-v l)^2
 (∀ j, dist O (A j 1)^2=sq (d j)) →
 (∀ j, ∀ s:ℝ, 1≤ s → dist (A j 1) (B j 1)≤dist (A j s) (B j s)/s) →
 (∀ j, ∃ C:ℝ, ∀ s:ℝ, 1≤ s →
   dist (A j s) (B j s)≤ s*Real.sqrt (sq (fun i => d j i-e j i))+C) →
 (∃ C:ℝ, ∀ j, sq (e j)≤C) →
 Filter.Tendsto (fun j => ∑ i,∑ l,(d j i-d j l)*(e j i-e j l)) Filter.atTop Filter.atTop →
 (∀ j, dist (A j 1) (B j 1)^2≤ sq (fun i => d j i-e j i)) ∧
 ∃ J:ℕ, ∀ j≥J, dist (A j 1) (B j 1)^2<dist (A j 1) O^2) := by
  intro X _ a O A B d e sq hd hdist hup he hdiv
  have hbound (j : ℕ) :
      dist (A j 1) (B j 1) ^ 2 ≤ sq (fun i => d j i - e j i) := by
    obtain ⟨C, hC⟩ := hup j
    have hpos : 0 ≤ sq (fun i => d j i - e j i) := by
      unfold sq
      positivity
    apply (Real.le_sqrt dist_nonneg hpos).mp
    apply remove_error _ _ C
    intro s hs
    exact ((le_div_iff₀ (show 0 < s by linarith)).mp (hdist j s hs)).trans (hC s hs)
  refine ⟨hbound, ?_⟩
  obtain ⟨C, hC⟩ := he
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hdiv.eventually (Filter.eventually_gt_atTop (C / 2)))
  refine ⟨J, fun j hj => (hbound j).trans_lt ?_⟩
  rw [dist_comm (A j 1) O, hd j]
  have hsq : sq (fun i => d j i - e j i) = sq (d j) + sq (e j) -
      2 * (∑ i, ∑ l, (d j i - d j l) * (e j i - e j l)) := by
    simp only [sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  linarith [hJ j hj, hC j]

end RayComp

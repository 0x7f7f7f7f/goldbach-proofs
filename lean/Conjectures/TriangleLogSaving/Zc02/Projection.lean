import Mathlib

namespace ZDensityWindow

open scoped InnerProductSpace
open Finset

private theorem count_good {ι : Type} [Fintype ι] (d : ι → ℝ) (k : ℕ)
    (hd : ∀ i, d i ≤ 1) (hs : (Fintype.card ι : ℝ) ≤ (∑ i, d i) + k) :
    ∃ G : Finset ι, Fintype.card ι ≤ G.card + 4 * k ∧ ∀ i ∈ G, 3/4 ≤ d i := by
  let G := univ.filter fun i => 3/4 ≤ d i
  refine ⟨G, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have h : (∑ i, d i) ≤ (G.card : ℝ) + (3/4) * Fintype.card ι - (3/4) * G.card := by
    calc
      _ ≤ ∑ i, ((if 3/4 ≤ d i then (1 : ℝ) else 0) * (1/4) + 3/4) := by
        apply sum_le_sum
        intro i _
        split
        · linarith [hd i]
        · linarith
      _ = (G.card : ℝ) + (3/4) * Fintype.card ι - (3/4) * G.card := by
        rw [sum_add_distrib, ← sum_mul, ← sum_filter]
        simp [G]
        ring
  have hn : (Fintype.card ι : ℝ) ≤ (G.card : ℝ) + 4 * k := by linarith
  exact_mod_cast hn

theorem projection {ι κ : Type} [Fintype ι] [Fintype κ] (F : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    ∃ G : Finset ι, Fintype.card ι ≤ G.card + 4 * Fintype.card κ ∧
      ∀ g ∈ G, ∃ w : ι → ℂ, F w = 0 ∧ (∑ i, ‖w i‖ ^ 2) ≤ 1 ∧ 3/4 ≤ ‖w g‖ := by
  classical
  let T := F.comp (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  let K := T.ker
  let e := fun i : ι => EuclideanSpace.single i (1 : ℂ)
  let p := fun i => K.orthogonalProjectionOnto (e i)
  let b := stdOrthonormalBasis ℂ K
  have hp (i : ι) : ‖p i‖ ≤ 1 := by
    apply (K.norm_orthogonalProjectionOnto_apply_le (e i)).trans
    simp [e]
  have hs : (∑ i, ‖p i‖ ^ 2) = (Module.finrank ℂ K : ℝ) := by
    calc
      _ = ∑ i, ∑ j, ‖(b j : EuclideanSpace ℂ ι) i‖ ^ 2 := by
        apply sum_congr rfl
        intro i _
        rw [← b.sum_sq_norm_inner_left (p i)]
        simp [p, e, EuclideanSpace.inner_single_left]
      _ = ∑ j, ‖b j‖ ^ 2 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        exact (EuclideanSpace.norm_sq_eq (b j : EuclideanSpace ℂ ι)).symm
      _ = _ := by simp [b]
  have hr := T.finrank_range_add_finrank_ker
  have hl := T.range.finrank_le
  rw [finrank_euclideanSpace] at hr
  rw [Module.finrank_pi] at hl
  have hcard : (Fintype.card ι : ℝ) ≤ (∑ i, ‖p i‖ ^ 2) + Fintype.card κ := by
    rw [hs]
    have h : Fintype.card ι ≤ Module.finrank ℂ K + Fintype.card κ := by
      dsimp [K]
      omega
    exact_mod_cast h
  obtain ⟨G, hG, hg⟩ := count_good (fun i => ‖p i‖ ^ 2) (Fintype.card κ)
    (fun i => by nlinarith [hp i, norm_nonneg (p i)]) hcard
  refine ⟨G, hG, fun g hg' => ⟨(p g : EuclideanSpace ℂ ι).ofLp, (p g).property, ?_, ?_⟩⟩
  · rw [← EuclideanSpace.norm_sq_eq (p g : EuclideanSpace ℂ ι)]
    change ‖p g‖ ^ 2 ≤ 1
    nlinarith [hp g, norm_nonneg (p g)]
  · have h : (p g : EuclideanSpace ℂ ι) g = (‖p g‖ : ℂ) ^ 2 := by
      calc
        _ = ⟪e g, (p g : EuclideanSpace ℂ ι)⟫_ℂ := by simp [e, EuclideanSpace.inner_single_left]
        _ = ⟪p g, p g⟫_ℂ := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (p g) (e g)).symm
        _ = _ := by simp
    change 3/4 ≤ ‖(p g : EuclideanSpace ℂ ι) g‖
    rw [h, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact hg g hg'

end ZDensityWindow

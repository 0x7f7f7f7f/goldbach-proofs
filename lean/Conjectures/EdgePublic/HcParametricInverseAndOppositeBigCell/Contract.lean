import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace OpCell

private theorem small {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X]
    (x y : X) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem same {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h₁ := IsUltrametricDist.norm_add_le_max (x-y) y
  rw [sub_add_cancel,max_eq_right h.le] at h₁
  exact le_antisymm h₁ (le_of_not_gt fun hn => by
    have h₂ := small x (x-y)
    rw [sub_sub_cancel] at h₂
    exact (max_lt hn h).not_ge h₂)

theorem onto {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] [CompleteSpace X]
    (e : X → X) (he : e 0 = 0) {c R : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hR : 0 ≤ R)
    (hl : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R → ‖e z - e w‖ ≤ c * ‖z-w‖) :
    Set.BijOn (fun z => z+e z) {z | ‖z‖ ≤ R} {z | ‖z‖ ≤ R} := by
  let S : Set X := {z | ‖z‖ ≤ R}
  have h0 : (0:X) ∈ S := by simpa [S]
  have heR (z) (hz : z ∈ S) : ‖e z‖ ≤ R := by
    have h := hl z hz 0 h0
    rw [he,sub_zero,sub_zero] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg z) hc'.le).trans hz)
  refine ⟨fun z hz => (IsUltrametricDist.norm_add_le_max z (e z)).trans
    (max_le hz (heR z hz)),?_,?_⟩
  · intro z hz w hw h
    change z + e z = w + e w at h
    by_contra hne
    have h' := hl w hw z hz
    rw [show e w - e z = z - w by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (e w)]
      exact h.symm,norm_sub_rev w z] at h'
    exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hne) hc').not_ge h'
  · intro y hy
    let F := fun z => y - e z
    have hm : Set.MapsTo F S S := fun z hz => (small y (e z)).trans (max_le hy (heR z hz))
    have hcon : ContractingWith ⟨c,hc⟩ (hm.restrict F S S) := by
      refine ⟨hc',LipschitzWith.of_dist_le_mul fun z w => ?_⟩
      change dist (y - e z) (y - e w) ≤ c * dist (z : X) (w : X)
      rw [dist_sub_left,dist_eq_norm,dist_eq_norm]
      exact hl _ z.property _ w.property
    have hcl : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
    obtain ⟨z,hz,hfix,_⟩ := ContractingWith.exists_fixedPoint' hcl hm hcon h0 (edist_ne_top _ _)
    exact ⟨z,hz,eq_sub_iff_add_eq.mp hfix.symm⟩

end OpCell

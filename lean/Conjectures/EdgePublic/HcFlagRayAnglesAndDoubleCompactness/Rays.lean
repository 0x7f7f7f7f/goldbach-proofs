import Mathlib

namespace RayComp

theorem rays : (∀ (X:Type*) [MetricSpace X] (O:X) (A B:ℝ → X),
 A 0=O → B 0=O →
 (∀ s:ℝ, 0≤ s → dist O (A s)=s*dist O (A 1) ∧ dist O (B s)=s*dist O (B 1)) →
 (∀ s t:ℝ, 0≤ s → 0≤t → t≤1 → ∀ z:X,
   dist (A (t*s)) z^2≤(1-t)*dist O z^2+t*dist (A s) z^2-t*(1-t)*dist O (A s)^2) →
 (∀ s t:ℝ, 0≤ s → 0≤t → t≤1 → ∀ z:X,
   dist (B (t*s)) z^2≤(1-t)*dist O z^2+t*dist (B s) z^2-t*(1-t)*dist O (B s)^2) →
 ∀ s:ℝ, 1≤ s → dist (A 1) (B 1)≤dist (A s) (B s)/s) := by
  intro X _ O A B _ _ hlen hA hB s hs
  have hp : 0 < s := by linarith
  have ht : 0 ≤ 1 / s := by positivity
  have hu : 1 / s ≤ 1 := (div_le_iff₀ hp).2 (by simpa)
  have ha := hA s (1 / s) hp.le ht hu (B 1)
  have hb := hB s (1 / s) hp.le ht hu (A s)
  have he : 1 / s * s = 1 := one_div_mul_cancel hp.ne'
  rw [he, dist_comm (A s) (B 1), (hlen s hp.le).1] at ha
  rw [he, dist_comm (B s) (A s), (hlen s hp.le).1, (hlen s hp.le).2] at hb
  apply le_of_sq_le_sq _ (by positivity)
  refine ha.trans ?_
  refine (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb ht)) le_rfl).trans ?_
  exact le_of_eq (by field_simp; ring)

end RayComp

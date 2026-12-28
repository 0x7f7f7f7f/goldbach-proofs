import Conjectures.TriangleLogSaving.Zh08.Defs

open MeasureTheory Finset
noncomputable section
namespace MoveEight

variable {d : ℕ}

theorem pick
    (osc_avg : ∀ (k : ℤ) (a : ℝ), 0 < a → a ≤ 2*|(k:ℝ)| →
      1 ≤ a/2 * (∫ u in Set.Icc (0 : ℝ) (2/a), osc k u))
    (osc_cont : ∀ k : ℤ, Continuous (osc k))
    (f : (Fin d → ℝ) → ℝ)
    (joint : ∀ (p : Fin d) (r : ℝ), IntegrableOn (cost f p) (Set.Icc 0 r))
    (bessel : ∀ p u (F : Finset (Fin d → ℤ)),
      ∑ k ∈ F, osc (k p) u * ‖four f k‖^2 ≤ cost f p u)
    (S : Finset (Fin d)) (hs : ∀ p ∈ S, 0 < p.val)
    (E : Finset (Fin d → ℤ)) (he : ∀ k ∈ E, ∃ p ∈ S, (p.val:ℝ) ≤ 2*|(k p:ℝ)|) :
    ∑ k ∈ E, ‖four f k‖^2 ≤
      ∑ p ∈ S, ((p.val:ℝ)/2) * (∫ u in Set.Icc (0:ℝ) (2/(p.val:ℝ)), cost f p u) := by
  let F (p : Fin d) := E.filter fun k => (p.val:ℝ) ≤ 2*|(k p:ℝ)|
  let w (k : Fin d → ℤ) := ‖four f k‖^2
  calc
    _ ≤ ∑ k ∈ E, ∑ p ∈ S, if (p.val:ℝ) ≤ 2*|(k p:ℝ)| then w k else 0 := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨p,hp,hkp⟩ := he k hk
      have a : ∀ q ∈ S, 0 ≤ if (q.val:ℝ) ≤ 2*|(k q:ℝ)| then w k else 0 :=
        fun _ _ => by split <;> [exact sq_nonneg _; exact le_rfl]
      simpa only [ite_eq_left hkp] using single_le_sum a hp
    _ = ∑ p ∈ S, ∑ k ∈ F p, w k := by
      rw [sum_comm]
      simp only [F, sum_filter]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      let a : ℝ := p.val
      let I := Set.Icc (0:ℝ) (2/a)
      have ha : 0 < a := Nat.cast_pos.mpr (hs p hp)
      have it (k : Fin d → ℤ) (_ : k ∈ F p) :
          IntegrableOn (fun u => osc (k p) u * w k) I :=
        ((osc_cont (k p)).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
      calc
        _ ≤ ∑ k ∈ F p, a/2 * ((∫ u in I, osc (k p) u) * w k) := by
          refine sum_le_sum fun k hk => ?_
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (sq_nonneg _) (osc_avg _ _ ha (mem_filter.mp hk).2)
        _ = a/2 * ∫ u in I, ∑ k ∈ F p, osc (k p) u * w k := by
          rw [integral_finsetSum _ it, Finset.mul_sum]
          exact sum_congr rfl fun k _ => by rw [integral_mul_const]
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum _ it) (joint p _)
              (fun u => bessel p u (F p))) (by positivity)
end MoveEight

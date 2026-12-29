import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.SpectatorInsert
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Primitive

noncomputable section
open scoped Classical
namespace ACG

variable {A K : Type} [Field K] {N : A → A → Prop}
  {S : Finset A} {y : A} {g : List A → K} {n : ℕ}

/-- Restricting a cyclic cocycle to a universal first letter gives a signed trace. -/
theorem closed_at_spectator (hu : universal N S) (hy : y ∉ S) (hn : 0 < n)
    (hd : deg (n + 1) g) (ht : tail N g) (hc : cycsum K (n + 1) g) :
    deg n (fun w => g (y :: w)) ∧ graph N (fun w => g (y :: w)) ∧
      sing n (fun w => g (y :: w)) := by
  have hdeg : ∀ w, g (y :: w) ≠ 0 → w.length = n := fun w h => by
    simpa using hd (y :: w) h
  refine ⟨hdeg, ht y, ?_⟩
  intro v
  by_cases hv : v.length = n
  · cases v with
    | nil => simp at hv; omega
    | cons x w =>
      rw [List.length_cons] at hv
      have hp :
          g (y :: x :: w) + g (x :: y :: w) +
            sgn K (n + 1) * (g (x :: (w ++ [y])) + g (y :: (w ++ [x]))) = 0 := by
        rcases hu y hy x with h | h
        · exact tail_pair ht hc y x w h (by omega)
        · linear_combination tail_pair ht hc x y w h (by omega)
      have he : g (x :: y :: w) = sgn K n * g (x :: (w ++ [y])) := by
        have hσ : sgn K n = (-1 : K) ^ w.length := by simp [sgn, ← hv]
        rw [hσ]
        exact Spectator.shift_to_end (ht x) (hu y hy) [] w
      rw [Spectator.sgn_succ K hn] at hp
      simp only [List.rotate_cons_succ, List.rotate_zero]
      linear_combination hp - he
  · have h₁ : g (y :: v) = 0 := by
      by_contra h
      exact hv (hdeg v h)
    have h₂ : g (y :: v.rotate 1) = 0 := by
      by_contra h
      exact hv (by simpa using hdeg (v.rotate 1) h)
    simp only [h₁, h₂, mul_zero]

end ACG

import Mathlib

namespace EP

open scoped ComplexOrder

theorem full (m d : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)
    (ha : A.conjTranspose = A) (hc : ∀ u, A.mulVec u = 0 → C.conjTranspose.mulVec u = 0 → u = 0) :
    ∀ u, ∃ v w, A.mulVec v + C.mulVec w = u
    := by
  have hinj : Function.Injective (Matrix.fromCols A C).conjTranspose.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro x hx
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, ha,
      Matrix.fromRows_mulVec] at hx
    exact hc x (funext fun i => congrFun hx (Sum.inl i))
      (funext fun i => congrFun hx (Sum.inr i))
  have hsurj : Function.Surjective (Matrix.fromCols A C).mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.rank_conjTranspose,
      Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  intro u
  obtain ⟨x, hx⟩ := hsurj u
  rw [Matrix.fromCols_mulVec] at hx
  exact ⟨_, _, hx⟩

end EP

import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusConormalConstantChart : (by
  classical
  exact
    ∀ (k K I J : Type) [Field k] [Infinite k] [Field K] [Algebra k K] [Fintype I]
      [Fintype J] (p : J → MvPolynomial I K),
      (∀ j, p j ≠ 0) →
      ∃ x : I → k, ∀ j, MvPolynomial.eval (fun i => algebraMap k K (x i)) (p j) ≠ 0) := by
  classical
  intro k K I J _ _ _ _ _ _ p hp
  have hn : (∏ j, p j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp j
  by_contra! h
  apply hn
  apply MvPolynomial.funext_set (fun _ : I => Set.range (algebraMap k K))
    (fun _ => Set.infinite_range_of_injective (algebraMap k K).injective)
  intro y hy
  have ex (i : I) : ∃ a : k, algebraMap k K a = y i := hy i (Set.mem_univ _)
  choose x hx using ex
  obtain ⟨j,hj⟩ := h x
  rw [map_zero,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [← show (fun i => algebraMap k K (x i)) = y from funext hx]
  exact hj

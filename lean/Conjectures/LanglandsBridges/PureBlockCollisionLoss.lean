import Mathlib

theorem Conjectures.LanglandsBridges.PureBlockCollisionLoss : (by
  classical
  exact
    ∀ (K : Type) [Field K] (t d : ℕ) (arm : Bool), 0 < d →
      let m : ℕ := if arm then 8 else 4
      let r : ℕ := if arm then 2 else 4
      let h := r * (m / 2)
      let w := r + 1
      let M := fun n : ℕ => n * m - n / w
      let P := fun n : ℕ => Fin t → (Fin n → Fin d) → K
      let V := fun k : ℕ => Fin k → K
      ∀ (a b c : ℕ → ℕ → ℕ)
        (evalMap : ∀ n l, P n →ₗ[K] V (a n l))
        (ext : ∀ n l, V (b n l) →ₗ[K] P n)
        (high : ∀ n l, P n →ₗ[K] V (c n l))
        (split : ∀ n, P (n+w) ≃ₗ[K] (Fin (d ^ w) → P n)),
        (∀ n, (n < w → Function.Injective (evalMap n (n*m)) ∧
          Function.Surjective (ext n (n*m)))) →
        (∀ n l, (high n l).comp (ext n l) = 0) →
        (∀ n l, ∀ x : P (n+w), (evalMap (n+w) (l+m+2*h-1) x = 0 →
          ∀ i, evalMap n l (split n x i) = 0)) →
        (∀ n l, ∀ (i : Fin (d ^ w)) (x : V (b n l)),
          ∃ y, split n (ext (n+w) (l+m+2*h-1) y) = Pi.single i (ext n l x)) →
        7 ≤ h ∧ ¬ 3 ∣ m*h ∧
        (∀ n : ℕ, (1 ≤ n →
          M n = (if arm then 8*n - n/3 else 4*n - n/5) ∧
          Function.Injective (evalMap n (M n)) ∧
          Function.Surjective (ext n (M n)) ∧
          high n (M n) = 0))) := by
  classical
  intro K _ t d arm _ m r h w M P V a b c ev ext high split base zero down up
  have hw : 0 < w := by unfold w; omega
  have step (n : ℕ) : M (n+w) = M n + m + 2*h - 1 := by
    unfold M
    rw [Nat.add_div_right _ hw]
    cases arm <;> norm_num [w, r, h, m] <;> omega
  have aux (n : ℕ) : Function.Injective (ev n (M n)) ∧ Function.Surjective (ext n (M n)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < w
      · have e : M n = n*m := by simp [M, Nat.div_eq_of_lt hn]
        rw [e]
        exact base n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
      obtain ⟨inj, sur⟩ := ih j (by omega)
      rw [step]
      constructor
      · apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        apply (split j).injective
        rw [map_zero]
        funext i
        apply inj
        rw [Pi.zero_apply, map_zero]
        exact down j _ x hx i
      · intro x
        choose z hz using fun i => sur (split j x i)
        choose y hy using fun i => up j (M j) i (z i)
        refine ⟨∑ i, y i, (split j).injective ?_⟩
        rw [map_sum, map_sum]
        funext i
        simp only [Finset.sum_apply, hy, hz, Pi.single_apply]
        simp
  refine ⟨?_, ?_, ?_⟩
  · cases arm <;> decide
  · cases arm <;> decide
  intro n _
  obtain ⟨hi,hs⟩ := aux n
  refine ⟨?_,hi,hs,?_⟩
  · cases arm <;> simp [M, w, r, m, Nat.mul_comm]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hs x
  exact DFunLike.congr_fun (zero n (M n)) y

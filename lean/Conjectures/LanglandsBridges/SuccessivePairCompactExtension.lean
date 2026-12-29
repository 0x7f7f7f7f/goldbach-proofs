import Mathlib

theorem Conjectures.LanglandsBridges.SuccessivePairCompactExtension : (by
  classical
  exact
    ∀ (E : Type) [Field E] (k t : ℕ)
      (m b d : ℕ → ℕ) (arm : ℕ → Bool),
      (∀ i, (i < k → ¬ 3 ∣ m i ∧ 1 ≤ b i ∧ 0 < d i)) →
      let deg := fun i => (if arm i then 8 else 4) + 6 * b i
      let shift := fun i => m i + deg i - 1
      let size := fun i => t * ∏ j ∈ Finset.range i, d j
      let bound := fun i => ∑ j ∈ Finset.range i, shift j
      let V := fun n : ℕ => Fin n → E
      let T := fun i => V (size i)
      ∀ (a : ℕ → ℕ → ℕ)
        (C : ∀ i l, V (a i l) →ₗ[E] T i)
        (expand : ∀ i, T (i+1) ≃ₗ[E] (Fin (d i) → T i)),
        Function.Surjective (C 0 0) →
        (∀ i, (i < k → ∀ l j x, ∃ y,
          expand i (C (i+1) (l + shift i) y) = Pi.single j (C i l x))) →
        let B := bound k
        Function.Surjective (C k B) ∧
        (∀ r : ℕ, (a k B < r * ∏ j ∈ Finset.range k, d j → t < r)) ∧
        ((∀ i, (i < k → m i = 10 ∧ arm i = false ∧ b i = 1)) → B = 19*k) ∧
        ((∀ i, (i < k → m i = 4 ∧ arm i = false ∧ b i = 1)) → B = 13*k) ∧
        (∀ u : ℕ, ∀ closed : T k →ₗ[E] V u, (closed.comp (C k B) = 0 →
          closed = 0 ∧
          ∀ (p q : ℕ) (onSite : T k →ₗ[E] T k)
            (ordinary : T k →ₗ[E] V p)
            (res : V u →ₗ[E] V q) (gysin : V p →ₗ[E] V q),
            (gysin.comp ordinary = res.comp (closed.comp onSite) →
              gysin.comp ordinary = 0 ∧
              (Function.Bijective gysin → ordinary = 0))))) := by

  classical
  intro E _ k t m b d arm _ deg shift size bound V T a C expand h0 lift B
  have all (n : ℕ) (hn : n ≤ k) : Function.Surjective (C n (bound n)) := by
    induction n with
    | zero => rw [show bound 0 = 0 by simp [bound]]; exact h0
    | succ i ih =>
      have prev := ih (by omega)
      rw [show bound (i+1) = bound i + shift i from Finset.sum_range_succ shift i]
      intro y
      choose x hx using fun j => prev (expand i y j)
      choose z hz using fun j => lift i hn (bound i) j (x j)
      refine ⟨∑ j, z j, (expand i).injective ?_⟩
      rw [map_sum, map_sum]
      simp_rw [hz, hx]
      exact Finset.univ_sum_single _
  have sur : Function.Surjective (C k B) := all k le_rfl
  refine ⟨sur, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hdim := LinearMap.finrank_le_finrank_of_surjective sur
    simp only [V, T, Module.finrank_pi, Fintype.card_fin, size] at hdim
    exact lt_of_not_ge fun h => (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ h) hdim)) hr
  · intro h
    have step (i : ℕ) (hi : i ∈ Finset.range k) : shift i = 19 := by
      obtain ⟨hm,ha,hb⟩ := h i (Finset.mem_range.mp hi)
      simp [shift,deg,hm,ha,hb]
    unfold B bound
    rw [Finset.sum_congr rfl step]
    simp [Nat.mul_comm]
  · intro h
    have step (i : ℕ) (hi : i ∈ Finset.range k) : shift i = 13 := by
      obtain ⟨hm,ha,hb⟩ := h i (Finset.mem_range.mp hi)
      simp [shift,deg,hm,ha,hb]
    unfold B bound
    rw [Finset.sum_congr rfl step]
    simp [Nat.mul_comm]
  · intro u closed hcl
    have hc : closed = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := sur x
      exact DFunLike.congr_fun hcl y
    refine ⟨hc, ?_⟩
    intro p q onSite ordinary res gysin h
    rw [hc] at h
    have hz : gysin.comp ordinary = 0 := by simpa using h
    refine ⟨hz, ?_⟩
    intro hb
    apply LinearMap.ext
    intro x
    apply hb.1
    rw [LinearMap.zero_apply, map_zero]
    exact DFunLike.congr_fun hz x

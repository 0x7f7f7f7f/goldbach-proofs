import Mathlib

namespace NoncubeMixedCollisionAux

/-- Dimension of the space of `E`-valued functions on `Fin m × (Fin n → Fin 3875)`. -/
theorem finrank_fiber_space {E : Type} [Field E] (m n : ℕ) :
    Module.finrank E (Fin m → (Fin n → Fin 3875) → E) = 3875 ^ n * m := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Rank of a composite whose first map is onto and second map is one-to-one. -/
theorem finrank_range_comp {E V1 W V2 : Type} [Field E] [AddCommGroup V1] [Module E V1]
    [AddCommGroup W] [Module E W] [AddCommGroup V2] [Module E V2]
    (C : V1 →ₗ[E] W) (D : W →ₗ[E] V2) (hD : Function.Injective D)
    (hC : Function.Surjective C) :
    Module.finrank E ↥(LinearMap.range (D.comp C)) = Module.finrank E W := by
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hC),
    LinearMap.finrank_range_of_inj hD]

end NoncubeMixedCollisionAux

theorem Conjectures.LanglandsBridges.NoncubeMixedCollisionOccurrenceTest : (by
  classical
  exact
    ∀ (k K E : Type) [Field k] [CharP k 3] [IsAlgClosed k] [Field K]
      [Algebra k K] [Field E] [CharZero E]
      (P : Type) (ord : P → K → ℤ) (L : P → ℤ) (A B R : Submodule k K),
      (∀ x : K, (x ≠ 0 → ∀ p, ord p (x^3) = 3 * ord p x)) →
      (∀ x : K, (x ∈ A ↔ x = 0 ∨ ∀ p, 0 ≤ ord p x + 4 * L p)) →
      (∀ x : K, (x ∈ B ↔ x = 0 ∨ ∀ p, 0 ≤ ord p x + 12 * L p)) →
      R ≤ B → (∀ x ∈ A, (x^3 ∈ R → x^3 = 0)) →
      ∀ (M μ T : E) (q d n : ℕ) (t : ↥R → ℤ → ℕ),
        1 < q → M ≠ 0 →
        μ = M - (q : E) ^ ((d : ℤ)+1-(n : ℤ)) / ((q : E)-1) * T →
        ((∀ c : ↥R, (c.val ≠ 0 → ∀ j, t c j = 0)) → μ = M) →
        let N := fun a : ℕ => 7*a+1
        let bound := fun a => 4 * N a - a
        let V := fun u : ℕ => Fin u → E
        let W := fun (c : ↥R) (j : ℤ) (a : ℕ) =>
          Fin (t c j) → (Fin (N a) → Fin 3875) → E
        let test := fun c : ↥R => c.val ≠ 0 ∧ ∃ j, 0 < t c j
        let noncube := fun c : ↥R => ¬ ∃ z : K, z^3 = c.val
        ∀ (u v : ↥R → ℤ → ℕ → ℕ → ℕ)
          (C : ∀ c j a l, V (u c j a l) →ₗ[E] W c j a)
          (D : ∀ c j a l, W c j a →ₗ[E] V (v c j a l)),
          (∀ c, (test c → noncube c → ∀ j, ∀ a : ℕ, (1 ≤ a →
            let f := 4*a
            let y := N a - f
            Function.Injective (D c j a (4*N a - f/4)) ∧
            Function.Surjective
              (C c j a (4*N a - max (y/4) (min f ((y-1)/3))))))) →
          let rank := fun c j a =>
            Module.finrank E ↥(LinearMap.range
              ((D c j a (bound a)).comp (C c j a (bound a))))
          (∀ c : ↥R, (c.val ≠ 0 → noncube c)) ∧
          (μ = 0 → T ≠ 0 ∧ ∃ c, test c ∧ noncube c) ∧
          (∀ c, (test c → ∀ j, ∀ a : ℕ, (1 ≤ a →
            rank c j a = 3875 ^ (N a) * t c j))) ∧
          ((∀ c, (noncube c → ∀ j : ℤ,
            ∃ seq : ℕ → ℕ, Filter.Tendsto seq Filter.atTop Filter.atTop ∧
              Filter.Tendsto
                (fun i : ℕ => (rank c j (seq i) : ℝ) / (3875 : ℝ) ^ (N (seq i)))
                Filter.atTop (nhds 0))) → μ ≠ 0)) := by
  intro k K E _ _ _ _ _ _ _ P ord L A B R hcube hA hB hRB hAR M μ T q d n t hq hM hμ hμM
  dsimp only
  intro u v C D hCD
  -- nonzero elements of `R` are not cubes
  have hnc : ∀ c : ↥R, (c : K) ≠ 0 → ¬ ∃ z : K, z ^ 3 = c := by
    rintro c hc ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hc
      rw [← hz]
      ring
    have hcB : (c : K) ∈ B := hRB c.2
    rcases (hB c).mp hcB with h | h
    · exact hc h
    · have hzA : z ∈ A := by
        rw [hA]
        right
        intro p
        have h1 := h p
        rw [← hz, hcube z hz0 p] at h1
        omega
      have h3 : z ^ 3 ∈ R := by
        rw [hz]
        exact c.2
      have h4 := hAR z hzA h3
      exact hc (by rw [← hz]; exact h4)
  -- vanishing of `μ`
  have hG2 : μ = 0 → T ≠ 0 ∧ ∃ c : ↥R, ((c : K) ≠ 0 ∧ ∃ j, 0 < t c j) ∧
      ¬ ∃ z : K, z ^ 3 = c := by
    intro h0
    refine ⟨?_, ?_⟩
    · intro hT
      rw [hT, mul_zero, sub_zero] at hμ
      exact hM (by rw [← hμ]; exact h0)
    · have hex : ∃ c : ↥R, (c : K) ≠ 0 ∧ ∃ j, t c j ≠ 0 := by
        by_contra hne
        apply hM
        have h5 : μ = M := hμM (fun c hc j => by
          by_contra htj
          exact hne ⟨c, hc, j, htj⟩)
        rw [← h5, h0]
      obtain ⟨c, hc, j, hj⟩ := hex
      exact ⟨c, ⟨hc, j, Nat.pos_of_ne_zero hj⟩, hnc c hc⟩
  -- the rank formula
  have hrank : ∀ (c : ↥R), ((c : K) ≠ 0 ∧ ∃ j, 0 < t c j) → ∀ (j : ℤ) (a : ℕ), 1 ≤ a →
      Module.finrank E ↥(LinearMap.range ((D c j a (4 * (7 * a + 1) - a)).comp
        (C c j a (4 * (7 * a + 1) - a)))) = 3875 ^ (7 * a + 1) * t c j := by
    intro c hc j a ha
    obtain ⟨hinj, hsurj⟩ := hCD c hc (hnc c hc.1) j a ha
    have e1 : 4 * (7 * a + 1) - 4 * a / 4 = 4 * (7 * a + 1) - a := by omega
    have e2 : 4 * (7 * a + 1) - max ((7 * a + 1 - 4 * a) / 4)
        (min (4 * a) ((7 * a + 1 - 4 * a - 1) / 3)) = 4 * (7 * a + 1) - a := by omega
    rw [e1] at hinj
    rw [e2] at hsurj
    rw [NoncubeMixedCollisionAux.finrank_range_comp _ _ hinj hsurj,
      NoncubeMixedCollisionAux.finrank_fiber_space]
  refine ⟨hnc, hG2, hrank, ?_⟩
  intro hseq hμ0
  obtain ⟨-, c, ⟨hc, j, hj⟩, hncc⟩ := hG2 hμ0
  obtain ⟨seq, hs1, hs2⟩ := hseq c hncc j
  have h3 : Filter.Tendsto (fun _ : ℕ => (t c j : ℝ)) Filter.atTop (nhds 0) := by
    refine hs2.congr' ?_
    filter_upwards [hs1.eventually_ge_atTop 1] with i hi
    rw [hrank c ⟨hc, j, hj⟩ j (seq i) hi]
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity)
  have h4 : (t c j : ℝ) = 0 := tendsto_const_nhds_iff.mp h3
  have h5 : t c j = 0 := by exact_mod_cast h4
  omega

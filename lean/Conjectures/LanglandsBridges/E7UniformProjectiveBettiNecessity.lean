import Mathlib
import Conjectures.LanglandsBridges.SquareDetectionInSixthPowerFrames

theorem Conjectures.LanglandsBridges.E7UniformProjectiveBettiNecessity : (by
  classical
  exact
    ∀ (k F E : Type) [Field k] [Field F] [Field E]
      [CharP k 2] [CharP F 2] [CharZero E] [Algebra k F]
      (t : F) [FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F]
      (D : Derivation k F F) (S : Submodule k F) (n : ℕ),
      (∀ x : k, ∃ y : k, x = y ^ 2) → D t ≠ 0 → 0 < n →
      (∀ x : F, x ^ 2 ∈ S → x ^ 2 = 0) →
      let J := Fin 7 ⊕ (Bool × Fin 63)
      ∀ (T : F → F → Type) [∀ i h, AddCommGroup (T i h)]
        [∀ i h, Module E (T i h)] [∀ i h, FiniteDimensional E (T i h)]
        (X : F → F → ℕ → Type)
        (P : ∀ i h m, X i h m → Type)
        [∀ i h m x, AddCommGroup (P i h m x)]
        [∀ i h m x, Module E (P i h m x)]
        (H : ∀ i h m, X i h m → ℕ → Type)
        [∀ i h m x j, AddCommGroup (H i h m x j)]
        [∀ i h m x j, Module E (H i h m x j)],
        (∃ i ∈ S, i ≠ 0 ∧ Nontrivial (T i 0)) →
        (∀ i ∈ S, D i ≠ 0 → ∀ m : ℕ, 34 * n < m →
          Nonempty (X i 0 m) ∧
          ∀ x : X i 0 m,
            Nonempty (H i 0 m x 0 ≃ₗ[E] T i 0) ∧
            (∀ j : ℕ, j < m →
              Nonempty (H i 0 m x (j + 1) ≃ₗ[E] (J → H i 0 m x j))) ∧
            Nonempty (P i 0 m x ≃ₗ[E] H i 0 m x m)) →
        ∃ (i h : F) (b : ℕ), i ∈ S ∧ h = 0 ∧ (¬ ∃ z : F, i = z ^ 2) ∧
          (∀ u : F, u ≠ 0 → D (u ^ 6 * i) ≠ 0) ∧
          b = Module.finrank E (T i h) ∧ 0 < b ∧
          ∀ m : ℕ, 34 * n < m →
            Nonempty (X i h m) ∧
            ∀ x : X i h m, Module.finrank E (P i h m x) = 133 ^ m * b) := by
  classical
  intro k F E _ _ _ _ _ _ _ t _ D S n hk ht _ hs J T _ _ _ X P _ _ H _ _ hex hstep
  obtain ⟨i, hi, hi0, hT⟩ := hex
  have hsq : ¬ ∃ z : F, i = z ^ 2 := by
    rintro ⟨z, he⟩
    exact hi0 (he.trans (hs z (he ▸ hi)))
  have htest := (Conjectures.LanglandsBridges.SquareDetectionInSixthPowerFrames
    k F hk t D ht i).2
  have hn (u : F) (hu : u ≠ 0) : D (u ^ 6 * i) ≠ 0 :=
    fun he => hsq ((htest u hu).2.mp he)
  have hiD : D i ≠ 0 := by simpa using hn 1 one_ne_zero
  refine ⟨i, 0, Module.finrank E (T i 0), hi, rfl, hsq, hn, rfl, Module.finrank_pos, ?_⟩
  intro m hm
  obtain ⟨hx, hb⟩ := hstep i hi hiD m hm
  refine ⟨hx, ?_⟩
  intro x
  obtain ⟨⟨e⟩, hnext, ⟨elast⟩⟩ := hb x
  have hj : Fintype.card J = 133 := by simp [J]
  have aux (j : ℕ) (h : j ≤ m) :
      FiniteDimensional E (H i 0 m x j) ∧
      Module.finrank E (H i 0 m x j) = 133 ^ j * Module.finrank E (T i 0) := by
    induction j with
    | zero => exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
        by simpa using e.finrank_eq⟩
    | succ j ih =>
      obtain ⟨hfin, heq⟩ := ih (by omega)
      let : FiniteDimensional E (H i 0 m x j) := hfin
      obtain ⟨f⟩ := hnext j h
      refine ⟨FiniteDimensional.of_injective f.toLinearMap f.injective, ?_⟩
      rw [f.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        hj, smul_eq_mul, heq, pow_succ', mul_assoc]
  exact elast.finrank_eq.trans (aux m le_rfl).2

import Mathlib

theorem Conjectures.LanglandsBridges.E8CriticalProjectiveBettiError : (by
  classical
  exact
    ∀ (E B : Type) [Field E] [CharZero E] [AddCommGroup B] [Module E B]
      [FiniteDimensional E B] (n c k : ℕ) (X : ℕ → Type)
      (H : ∀ m, X m → ℕ → Type) (P C : ∀ m, X m → Type)
      [∀ m x j, AddCommGroup (H m x j)] [∀ m x j, Module E (H m x j)]
      [∀ m x j, FiniteDimensional E (H m x j)]
      [∀ m x, AddCommGroup (P m x)] [∀ m x, Module E (P m x)]
      [∀ m x, FiniteDimensional E (P m x)]
      [∀ m x, AddCommGroup (C m x)] [∀ m x, Module E (C m x)]
      [∀ m x, FiniteDimensional E (C m x)]
      (a : ∀ m x, H m x m →ₗ[E] P m x)
      (b : ∀ m x, P m x →ₗ[E] C m x)
      (d : ∀ m x, C m x →ₗ[E] H m x m),
      let J := Fin 8 ⊕ (Bool × Fin 120)
      (∀ m : ℕ, 58 * n < m → ∀ x : X m,
        Nonempty (H m x 0 ≃ₗ[E] B) ∧
        (∀ j : ℕ, j < m →
          Nonempty (H m x (j+1) ≃ₗ[E] (J → H m x j))) ∧
        LinearMap.range (a m x) = LinearMap.ker (b m x) ∧
        LinearMap.range (b m x) = LinearMap.ker (d m x) ∧
        LinearMap.range (d m x) = LinearMap.ker (a m x) ∧
        Module.finrank E (C m x) ≤ c * (1 + m) ^ k) →
      ∀ m : ℕ, 58 * n < m → ∀ x : X m,
        let t := 248 ^ m * Module.finrank E B
        let p := Module.finrank E (P m x)
        let r := Module.finrank E (C m x)
        let dim := fun U : Submodule E (P m x) => Module.finrank E ↥U
        p + t = r + 2 * dim (LinearMap.range (a m x)) ∧
        |(p : ℤ) - (t : ℤ)| ≤ (r : ℤ) ∧
        |(p : ℤ) - (t : ℤ)| ≤ ((c * (1 + m) ^ k : ℕ) : ℤ)) := by
  classical
  intro E B hE hc hB hMB hFB n c k X H P C hH hMH hFH hP hMP hFP hC hMC hFC a b d J hh m hm x t p r dim
  obtain ⟨⟨eqv⟩,hstep,hab,hbd,hda,hbound⟩ := hh m hm x
  have hjCard : Fintype.card J = 248 := by
    change Fintype.card (Fin 8 ⊕ (Bool × Fin 120)) = 248
    norm_num
  have ht (j : ℕ) (hj : j ≤ m) : Module.finrank E (H m x j) = 248 ^ j * Module.finrank E B := by
    induction j with
    | zero => simpa using eqv.finrank_eq
    | succ j ih =>
      obtain ⟨eqv'⟩ := hstep j (by omega)
      rw [eqv'.finrank_eq,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,hjCard,ih (by omega),pow_succ]
      rw [nsmul_eq_mul]
      ring
  let α := Module.finrank E ↥(LinearMap.range (a m x))
  let β := Module.finrank E ↥(LinearMap.range (b m x))
  let γ := Module.finrank E ↥(LinearMap.range (d m x))
  have hα : α + γ = t := by
    have h := (a m x).finrank_range_add_finrank_ker
    rw [← hda,ht m le_rfl] at h
    exact h
  have hβ : β + α = p := by
    have h := (b m x).finrank_range_add_finrank_ker
    rw [← hab] at h
    exact h
  have hγ : γ + β = r := by
    have h := (d m x).finrank_range_add_finrank_ker
    rw [← hbd] at h
    exact h
  have heq : p+t = r+2*α := by omega
  have herr : |(p : ℤ) - (t : ℤ)| ≤ (r : ℤ) := by
    rw [abs_le]
    constructor <;> omega
  exact ⟨heq,herr,herr.trans (by exact_mod_cast hbound)⟩

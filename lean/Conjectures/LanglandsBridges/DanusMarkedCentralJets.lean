import Mathlib

theorem Conjectures.LanglandsBridges.DanusMarkedCentralJets : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I] (a : I → k)
      (σ : Polynomial k), Function.Injective a → (∀ i, σ.eval (a i) ≠ 0) →
      let P := ∏ i, (Polynomial.X - Polynomial.C (a i))^2
      ∃ τ : Polynomial k, P ∣ τ*σ-1 ∧
        ∀ f : Polynomial k, (P ∣ σ*f ↔ ∀ i, f.eval (a i) = 0 ∧ f.derivative.eval (a i) = 0)) := by
  classical
  intro k I _ _ _ a σ ha hσ
  dsimp only
  have sq_dvd_iff : ∀ (b : k) (f : Polynomial k),
      (Polynomial.X - Polynomial.C b) ^ 2 ∣ f ↔
        f.eval b = 0 ∧ f.derivative.eval b = 0 := by
    intro b f
    constructor
    · rintro ⟨g, rfl⟩
      constructor
      · simp
      · rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp
    · rintro ⟨hf0, hf1⟩
      have hdvd : (Polynomial.X - Polynomial.C b) ∣ f := Polynomial.dvd_iff_isRoot.mpr hf0
      obtain ⟨g, rfl⟩ := hdvd
      have hg0 : g.eval b = 0 := by
        rw [Polynomial.derivative_mul] at hf1
        simpa using hf1
      have hgdvd : (Polynomial.X - Polynomial.C b) ∣ g := Polynomial.dvd_iff_isRoot.mpr hg0
      obtain ⟨h, rfl⟩ := hgdvd
      exact ⟨h, by ring⟩
  let q : I → Polynomial k := fun i => Polynomial.X - Polynomial.C (a i)
  let P : Polynomial k := ∏ i, q i ^ 2
  have hq_cop : ∀ i, IsCoprime (q i) σ := by
    intro i
    rcases EuclideanDomain.dvd_or_coprime (q i) σ (Polynomial.irreducible_X_sub_C (a i)) with hd | hc
    · exfalso
      exact hσ i (Polynomial.dvd_iff_isRoot.mp hd)
    · exact hc
  have hσ_cop_P : IsCoprime σ P := by
    apply IsCoprime.prod_right
    intro i _
    exact (hq_cop i).symm.pow_right
  have hP_cop_σ : IsCoprime P σ := IsCoprime.symm hσ_cop_P
  obtain ⟨u, v, huv⟩ := hσ_cop_P
  refine ⟨u, ?_, ?_⟩
  · refine ⟨-v, ?_⟩
    calc
      u * σ - 1 = u * σ - (u * σ + v * P) := by rw [huv]
      _ = -(v * P) := by ring
      _ = P * (-v) := by ring
  · intro f
    rw [hP_cop_σ.dvd_mul_left_iff]
    constructor
    · intro hPf i
      have hqi : q i ^ 2 ∣ f :=
        (Finset.dvd_prod_of_mem (fun j => q j ^ 2) (Finset.mem_univ i)).trans hPf
      exact (sq_dvd_iff (a i) f).mp hqi
    · intro hf
      have hpair : Pairwise (fun i j => IsCoprime (q i ^ 2) (q j ^ 2)) := by
        intro i j hij
        exact ((Polynomial.pairwise_coprime_X_sub_C ha) hij).pow
      have hdiv : ∀ i, q i ^ 2 ∣ f := fun i =>
        (sq_dvd_iff (a i) f).mpr (hf i)
      exact Fintype.prod_dvd_of_coprime hpair hdiv

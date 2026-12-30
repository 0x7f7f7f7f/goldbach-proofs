import Mathlib

-- Source: Danus Langlands_function_fields_fact_graph, facts/a41c3210fa7925a8.md L130, Frame covariance of the corrected determinant (https://jihaoliu.org/abs/2612.0205v1/)

theorem Conjectures.LanglandsBridges.DanusDeterminantFrameTransport : (by
  classical
  exact
    ∀ (G A I : Type) [Group G] [CommGroup A] [Fintype I]
      (μ lam : G →* A) (α : I → G →* A) (h : ℕ) (n : I → ℤ),
      (∀ x, lam x ^ 3 = μ x ^ h * ∏ i, α i x ^ n i) →
      let R := fun r : A => fun a b : I → A => (r^h * ∏ i, (a i / b i)^n i)^20
      ∀ (f g : G) (r : A) (a b : I → A),
        R (r * μ f / μ g) (fun i => a i * α i f) (fun i => b i * α i g) =
          R r a b * (lam f / lam g)^60 ∧
        ∀ d : A, d^3 = 1 →
          R (r * μ f / μ g) (fun i => a i * α i f) (fun i => b i * α i g) =
            R r a b * (d * (lam f / lam g))^60) := by
  intro G A I _ _ _ μ lam α h n hlam R f g r a b
  have h1 :
      R (r * μ f / μ g) (fun i => a i * α i f) (fun i => b i * α i g) =
        R r a b * (lam f / lam g) ^ 60 := by
    dsimp only [R]
    have hprod :
        (∏ i, (a i * α i f / (b i * α i g)) ^ n i) =
          (∏ i, (a i / b i) ^ n i) * ((∏ i, α i f ^ n i) / (∏ i, α i g ^ n i)) := by
      have hterm :
          ∀ i, (a i * α i f / (b i * α i g)) ^ n i =
            (a i / b i) ^ n i * (α i f ^ n i / α i g ^ n i) := by
        intro i
        rw [mul_div_mul_comm, mul_zpow, div_zpow (α i f)]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    have hbase :
        (r * μ f / μ g) ^ h * (∏ i, (a i * α i f / (b i * α i g)) ^ n i) =
          (r ^ h * ∏ i, (a i / b i) ^ n i) * (lam f / lam g) ^ 3 := by
      rw [hprod, div_pow, mul_pow, mul_div_assoc, mul_mul_mul_comm, div_mul_div_comm,
        ← hlam f, ← hlam g, ← div_pow]
    rw [hbase, mul_pow, ← pow_mul]
  refine ⟨h1, ?_⟩
  intro d hd
  rw [h1, mul_pow]
  have hd60 : d ^ 60 = 1 := by
    calc
      d ^ 60 = (d ^ 3) ^ 20 := by rw [← pow_mul]
      _ = 1 ^ 20 := by rw [hd]
      _ = 1 := one_pow 20
  rw [hd60, one_mul]

import Mathlib

theorem Conjectures.LanglandsBridges.DanusTraceRadicalFiltration : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (L : Submodule k (Module.End k V)) (F : ℕ → Submodule k V) (n : ℕ),
      F 0 = ⊥ → F n = ⊤ →
      (∀ B ∈ L, ∀ i < n, ∀ v ∈ F (i+1), B v ∈ F (i+1)) →
      (∀ A ∈ L, (∀ B ∈ L, LinearMap.trace k V (A * B) = 0) → A = 0) →
      ∀ A ∈ L, (∀ i < n, ∀ v ∈ F (i+1), A v ∈ F i) →
        (∀ B ∈ L, (A * B)^n = 0) ∧ A = 0) := by
  intro k V _ _ _ _ L F n h0 hn stable pair A hA lower
  have kill (B) (hB : B ∈ L) : (A * B)^n = 0 := by
    have step (i : ℕ) (hi : i ≤ n) (v : V) (hv : v ∈ F i) : ((A * B)^i) v = 0 := by
      induction i generalizing v with
      | zero =>
        rw [h0, Submodule.mem_bot] at hv
        simpa using hv
      | succ i ih =>
        rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply]
        exact ih (by omega) _ (lower i hi _ (stable B hB i hi v hv))
    ext v
    exact step n le_rfl v (by rw [hn]; exact Submodule.mem_top)
  refine ⟨kill,pair A hA ?_⟩
  intro B hB
  exact isNilpotent_iff_eq_zero.mp <| LinearMap.isNilpotent_trace_of_isNilpotent (show IsNilpotent (A*B) from ⟨n,kill B hB⟩)

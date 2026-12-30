import Mathlib

theorem Conjectures.LanglandsBridges.DanusColumnPivotLift : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Fintype I]
      [DecidableEq I] (N : Module.End k V) (m : I → ℕ)
      (v : I → V) (S : Finset I) (c : I → I → k),
      (∀ i, (N^(m i)) (v i) = 0) →
      (∀ i j, c i j ≠ 0 → i ∈ S ∧ j ∉ S ∧ m i ≤ m j) →
      (∀ f : I → Polynomial k, (∑ i, Polynomial.aeval N (f i) (v i)) = 0 →
        ∀ i, Polynomial.X^(m i) ∣ f i) →
      (Submodule.span k {x | ∃ i r, x = (N^r) (v i)} = ⊤) →
      ∃ g : V ≃ₗ[k] V, (∀ x, g (N x) = N (g x)) ∧
        ∀ i, g (v i) = v i + ∑ j, c i j • ((N^(m j - m i)) (v j))) := by
  intro k V I _ _ _ _ _ N m v S c hv hcS hker hspan
  have hma : ∀ (A B : Module.End k V) x, (A * B) x = A (B x) := fun _ _ _ => rfl
  obtain ⟨F, hF⟩ : ∃ F : (I → V) → ((I → Polynomial k) →ₗ[k] V), ∀ w f, F w f = ∑ i, Polynomial.aeval N (f i) (w i) := by
    refine ⟨fun w =>
      { toFun := fun f => ∑ i, Polynomial.aeval N (f i) (w i)
        map_add' := fun f g => ?_
        map_smul' := fun a f => ?_ }, fun _ _ => rfl⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, map_add, LinearMap.add_apply]
    · rw [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, map_smul, LinearMap.smul_apply]
  have hFs : ∀ w i r, F w (Pi.single i (Polynomial.X^r)) = (N^r) (w i) := by
    intro w i r
    rw [hF, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, map_pow, Polynomial.aeval_X]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ i) h
  obtain ⟨w, hw⟩ : ∃ w : I → V, ∀ i, w i = ∑ j, c i j • ((N^(m j - m i)) (v j)) := ⟨_, fun _ => rfl⟩
  have hNw : ∀ i, (N^(m i)) (w i) = 0 := by
    intro i
    rw [hw, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : c i j = 0
    · rw [h, zero_smul, map_zero]
    · have h1 := (hcS i j h).2.2
      rw [map_smul, ← hma, ← pow_add, Nat.add_sub_cancel' h1, hv, smul_zero]
  have hsurj : Function.Surjective (F v) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, r, rfl⟩
    exact ⟨_, hFs v i r⟩
  have hvan : ∀ f, F v f = 0 → F w f = 0 := by
    intro f hf
    rw [hF] at hf ⊢
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, hu⟩ := hker f hf i
    rw [hu, mul_comm, map_mul, map_pow, Polynomial.aeval_X, hma, hNw, map_zero]
  obtain ⟨s, hs⟩ := (F v).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨E, hE⟩ : ∃ E : Module.End k V, ∀ f, E (F v f) = F w f := by
    refine ⟨(F w).comp s, fun f => ?_⟩
    have h1 : F v (s (F v f) - f) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs (F v f)
    have h2 := hvan _ h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  have hEr : ∀ i r, E ((N^r) (v i)) = (N^r) (w i) := by
    intro i r
    rw [← hFs v i r, hE, hFs]
  have hext : ∀ A B : Module.End k V, (∀ i r, A ((N^r) (v i)) = B ((N^r) (v i))) → A = B := by
    intro A B h
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨i, r, rfl⟩
    exact h i r
  have hEN : E * N = N * E := by
    refine hext _ _ fun i r => ?_
    rw [hma, hma, hEr, ← hma N, ← pow_succ', hEr, pow_succ',
      hma]
  have hEE : E * E = 0 := by
    refine hext _ _ fun i r => ?_
    rw [hma, hEr, hw, map_sum, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : c i j = 0
    · rw [h, zero_smul, map_zero, map_zero]
    · have hj := (hcS i j h).2.1
      have hwj : w j = 0 := by
        rw [hw]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases h' : c j l = 0
        · rw [h', zero_smul]
        · exact absurd (hcS j l h').1 hj
      rw [map_smul, map_smul, ← hma (N^r) (N^(m j - m i)) (v j), ← pow_add, hEr, hwj, map_zero, smul_zero]
  have hEE' : ∀ x, E (E x) = 0 := fun x => LinearMap.congr_fun hEE x
  refine ⟨LinearEquiv.ofLinear (1 + E) (1 - E) ?_ ?_, fun x => ?_, fun i => ?_⟩
  · ext x
    change (x - E x) + E (x - E x) = x
    rw [map_sub, hEE']
    abel
  · ext x
    change (x + E x) - E (x + E x) = x
    rw [map_add, hEE']
    abel
  · change N x + E (N x) = N (x + E x)
    rw [map_add]
    exact congrArg (fun z => N x + z) (LinearMap.congr_fun hEN x)
  · change v i + E (v i) = _
    have h := hEr i 0
    rw [pow_zero] at h
    change E (v i) = w i at h
    rw [h, hw]

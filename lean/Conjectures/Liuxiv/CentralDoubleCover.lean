import Mathlib

theorem Conjectures.Liuxiv.CentralDoubleCover : (∀ (G : Type) [Group G] (H K : Subgroup G) (n : ℕ)
  (N : ℕ → Subgroup G) (S : ℕ → Finset G),
  N 0 = ⊥ → N n = ⊤ →
  (∀ i < n, N i ≤ N (i+1) ∧
    (∀ x ∈ N (i+1), ∀ g : G, x * g * x⁻¹ * g⁻¹ ∈ N i) ∧
    (∀ x ∈ N (i+1), ∃ h ∈ H ⊓ N (i+1), ∃ s ∈ S i, ∃ k ∈ K ⊓ N (i+1),
      ∃ z ∈ N i, x = h * s * k * z)) →
  ∃ T : Finset G, T.card ≤ ∏ i ∈ Finset.range n, (S i).card ∧
    ∀ x : G, ∃ h ∈ H, ∃ t ∈ T, ∃ k ∈ K, x = h * t * k) := by
  classical
  intro G iG H K n N S h0 hn layers
  -- Keep the higher representatives fixed during every successive correction.
  have build (i : ℕ) (hi : i ≤ n) :
      ∃ T : Finset G, T.card ≤ ∏ j ∈ Finset.range i, (S j).card ∧
        ∀ a z : G, z ∈ N i → ∃ h ∈ H, ∃ t ∈ T, ∃ k ∈ K, a * z = h * (a * t) * k := by
    induction i with
    | zero =>
      refine ⟨{1}, by simp, fun a z hz => ?_⟩
      rw [h0, Subgroup.mem_bot] at hz
      exact ⟨1, H.one_mem, 1, by simp, 1, K.one_mem, by simp [hz]⟩
    | succ i ih =>
      obtain ⟨T, hT, cover⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨_, comm, split⟩ := layers i hi
      refine ⟨(S i ×ˢ T).image (fun p => p.1 * p.2), ?_, fun a x hx => ?_⟩
      · rw [Finset.prod_range_succ, mul_comm]
        exact Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul_left _ hT)
      obtain ⟨h, hh, s, hs, k, hk, z, hz, rfl⟩ := split x hx
      have hhi := (N (i+1)).inv_mem hh.2
      let y := (a*s)⁻¹ * h⁻¹ * (a * (h*s*k*z)) * k⁻¹
      have hy : y ∈ N i := by
        have h1 := (N i).inv_mem (comm _ hhi (a*s)⁻¹)
        have h2 := comm _ hhi s⁻¹
        have h3 := (N i).mul_mem (comm _ hk.2 z) hz
        convert (N i).mul_mem ((N i).mul_mem h1 h2) h3 using 1
        dsimp [y]
        group
      obtain ⟨h', hh', t, ht, k', hk', he⟩ := cover (a*s) y hy
      refine ⟨h*h', H.mul_mem hh.1 hh', s*t, Finset.mem_image.mpr
        ⟨(s,t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, k'*k, K.mul_mem hk' hk.1, ?_⟩
      calc
        _ = h * ((a*s) * y) * k := by dsimp [y]; group
        _ = _ := by rw [he]; group
  obtain ⟨T, hT, cover⟩ := build n le_rfl
  refine ⟨T, hT, fun x => ?_⟩
  simpa using cover 1 x (by rw [hn]; exact Subgroup.mem_top _)

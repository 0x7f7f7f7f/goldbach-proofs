import Mathlib

theorem Conjectures.LanglandsBridges.DanusKirillovFiniteGauss : (by
  classical
  exact
    ∀ (K k : Type) [Field K] [Fintype K] [Field k] [CharZero k]
      (χ : Kˣ →* kˣ) (ψ : K → k),
      (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 → (∃ x, ψ x ≠ 1) →
      let G := fun v : K => ∑ s : Kˣ, (χ s).val * ψ (s.val*v)
      (∀ v : Kˣ, G v.val = ((χ v)⁻¹).val * G 1) ∧
        (∑ v : K, G v * ψ (-v)) = (Fintype.card K : k) ∧ G 1 ≠ 0) := by
  classical
  intro K k _ _ _ _ χ ψ hadd hzero hex
  dsimp only
  set G : K → k := fun v => ∑ s : Kˣ, (χ s).val * ψ (s.val * v)
  have htrans : ∀ v : Kˣ, G v.val = ((χ v)⁻¹).val * G 1 := by
    intro v
    dsimp only [G]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight v)
      (fun s => (χ s).val * ψ (s.val * v.val))
      (fun t => ((χ v)⁻¹).val * ((χ t).val * ψ (t.val * 1))) fun s => ?_
    change (χ s).val * ψ (s.val * v.val) =
      ((χ v)⁻¹).val * ((χ (s * v)).val * ψ ((s * v).val * 1))
    rw [mul_one, Units.val_mul]
    have hu : (χ v)⁻¹ * χ (s * v) = χ s := by
      rw [map_mul, mul_comm (χ s) (χ v), ← mul_assoc, inv_mul_cancel, one_mul]
    have hv := congr_arg Units.val hu
    simp only [Units.val_mul] at hv
    rw [← mul_assoc, hv]
  have hpsi_sum : ∀ a : K, a ≠ 0 → ∑ v : K, ψ (a * v) = 0 := by
    intro a ha
    obtain ⟨x₀, hx₀⟩ := hex
    set S : k := ∑ v : K, ψ (a * v)
    have hshift : ψ x₀ * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (a⁻¹ * x₀))
        (fun v => ψ x₀ * ψ (a * v))
        (fun u => ψ (a * u)) fun v => ?_
      change ψ x₀ * ψ (a * v) = ψ (a * (a⁻¹ * x₀ + v))
      have harg : a * (a⁻¹ * x₀ + v) = x₀ + a * v := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      rw [harg, hadd]
    have h0 : (ψ x₀ - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hx₀)
  have hpair : ∑ v : K, G v * ψ (-v) = (Fintype.card K : k) := by
    have h1 : ∑ v : K, G v * ψ (-v) =
        ∑ v : K, ∑ s : Kˣ, (χ s).val * ψ ((s.val - 1) * v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [G]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_assoc, ← hadd]
      congr 2
      ring
    rw [h1, Finset.sum_comm]
    have h2 : ∑ s : Kˣ, ∑ v : K, (χ s).val * ψ ((s.val - 1) * v) =
        ∑ s : Kˣ, (χ s).val * ∑ v : K, ψ ((s.val - 1) * v) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    rw [h2, Finset.sum_eq_single (1 : Kˣ)]
    · simp [hzero]
    · intro s _ hs
      have hsub : s.val - 1 ≠ 0 := by
        intro h0
        apply hs
        apply Units.ext
        exact sub_eq_zero.mp h0
      rw [hpsi_sum (s.val - 1) hsub, mul_zero]
    · intro h1abs
      exact (h1abs (Finset.mem_univ 1)).elim
  refine ⟨htrans, hpair, ?_⟩
  intro hG1
  change G 1 = 0 at hG1
  have hGv0 : ∀ v : K, v ≠ 0 → G v = 0 := by
    intro v hv
    have h := htrans (Units.mk0 v hv)
    change G v = ((χ (Units.mk0 v hv))⁻¹).val * G 1 at h
    rw [hG1, mul_zero] at h
    exact h
  have hG0_eq : G 0 = (Fintype.card K : k) := by
    have h := hpair
    rw [Finset.sum_eq_single (0 : K)] at h
    · simpa [hzero] using h
    · intro v _ hv
      rw [hGv0 v hv, zero_mul]
    · intro h0abs
      exact (h0abs (Finset.mem_univ 0)).elim
  have hG0_sum : G 0 = ∑ s : Kˣ, (χ s).val := by
    simp [G, hzero]
  by_cases htriv : ∀ s : Kˣ, χ s = 1
  · have hG0_card : G 0 = (Fintype.card Kˣ : k) := by
      simp [hG0_sum, htriv]
    have hcard_eq_k : (Fintype.card Kˣ : k) = (Fintype.card K : k) := by
      rw [← hG0_card, hG0_eq]
    have hcard_eq : Fintype.card Kˣ = Fintype.card K := Nat.cast_injective hcard_eq_k
    have hlt : Fintype.card Kˣ < Fintype.card K := by
      have hle : (Finset.univ : Finset Kˣ).card ≤ (Finset.univ.erase (0 : K)).card := by
        refine Finset.card_le_card_of_injOn Units.val ?_ ?_
        · intro s _
          simp [s.ne_zero]
        · intro s₁ _ s₂ _ hs
          exact Units.ext hs
      have hlt' : (Finset.univ.erase (0 : K)).card < (Finset.univ : Finset K).card :=
        Finset.card_erase_lt_of_mem (Finset.mem_univ 0)
      exact lt_of_le_of_lt hle hlt'
    omega
  · push Not at htriv
    obtain ⟨s₀, hs₀⟩ := htriv
    have hshift : (χ s₀).val * G 0 = G 0 := by
      rw [hG0_sum, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft s₀) _ _ fun s => ?_
      simp [map_mul, Units.val_mul]
    have hne1 : (χ s₀).val ≠ 1 := fun h1 => hs₀ (Units.ext h1)
    have hG0_zero : G 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination hshift : ((χ s₀).val - 1) * G 0 = 0)).resolve_left
        (sub_ne_zero.mpr hne1)
    have hcard0 : (Fintype.card K : k) = 0 := by rw [← hG0_eq, hG0_zero]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hcard0

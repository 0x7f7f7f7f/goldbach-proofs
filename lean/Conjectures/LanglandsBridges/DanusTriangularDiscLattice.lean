import Mathlib

theorem Conjectures.LanglandsBridges.DanusTriangularDiscLattice : (by
  classical
  exact
    ∀ (k : Type) [Field k] (h : ℕ),
      let t : PowerSeries k := PowerSeries.X
      let L := fun (j : ℕ) (z : PowerSeries k) =>
        {p : PowerSeries k × PowerSeries k | ∃ a b, p = (t^j * a + z * b, t^(h-j) * b)}
      ∀ i j : ℕ, i ≤ h → j ≤ h → ∀ z w : PowerSeries k,
        (L i z = L j w ↔ (i = j ∧ t^i ∣ z-w)) ∧
        ∀ x y : PowerSeries k, (t^h * x, t^h * y) ∈ L i z) := by
  intro k _ h t L i j hi hj z w
  have ht : t ≠ 0 := PowerSeries.X_ne_zero
  have key : ∀ i j : ℕ, i ≤ h → j ≤ h → ∀ z w : PowerSeries k, L i z ⊆ L j w → j ≤ i := by
    intro i j hi hj z w hs
    have h1 : (t^i, (0 : PowerSeries k)) ∈ L i z := ⟨1, 0, by simp⟩
    obtain ⟨a, b, hab⟩ := hs h1
    have h2 : (0 : PowerSeries k) = t^(h-j) * b := congrArg Prod.snd hab
    have h3 : t^i = t^j * a + w * b := congrArg Prod.fst hab
    have hb : b = 0 := (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ ht)
    rw [hb, mul_zero, add_zero] at h3
    exact (pow_dvd_pow_iff ht PowerSeries.X_prime.not_unit).mp ⟨a, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro he
    have hij : i = j := le_antisymm (key j i hj hi w z he.ge) (key i j hi hj z w he.le)
    subst hij
    refine ⟨rfl, ?_⟩
    have h1 : (z, t^(h-i)) ∈ L i z := ⟨0, 1, by simp⟩
    rw [he] at h1
    obtain ⟨a, b, hab⟩ := h1
    have h2 : t^(h-i) = t^(h-i) * b := congrArg Prod.snd hab
    have h3 : z = t^i * a + w * b := congrArg Prod.fst hab
    have hb : b = 1 := mul_left_cancel₀ (pow_ne_zero (h-i) ht) (by rw [← h2, mul_one])
    rw [hb] at h3
    exact ⟨a, by linear_combination h3⟩
  · rintro ⟨rfl, c, hc⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨a, b, rfl⟩
      exact ⟨a + c * b, b, Prod.ext (by change t^i * a + z * b = _; linear_combination b * hc) rfl⟩
    · rintro _ ⟨a, b, rfl⟩
      exact ⟨a - c * b, b, Prod.ext (by change t^i * a + w * b = _; linear_combination -b * hc) rfl⟩
  · intro x y
    refine ⟨t^(h-i) * x - z * y, t^i * y, Prod.ext ?_ ?_⟩
    · change t^h * x = t^i * (t^(h-i) * x - z * y) + z * (t^i * y)
      have e : t^h = t^i * t^(h-i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
      rw [e]
      ring
    · change t^h * y = t^(h-i) * (t^i * y)
      have e : t^h = t^(h-i) * t^i := by rw [← pow_add, Nat.sub_add_cancel hi]
      rw [e]
      ring

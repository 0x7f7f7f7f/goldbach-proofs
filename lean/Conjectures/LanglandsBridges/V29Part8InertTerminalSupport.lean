import Mathlib

theorem Conjectures.LanglandsBridges.V29Part8InertTerminalSupport : (by
  classical
  exact
    ∀ (E I : Type) [Field E] [Fintype I] (σ : E ≃+* E)
      (v : Eˣ →* Multiplicative ℤ) (ϖ : Eˣ) (χ : I → Eˣ →* ℂˣ)
      (n r : ℕ),
      let bar := Units.map σ.toRingHom.toMonoidHom
      let U := (MonoidHom.id Eˣ * bar).ker
      ∀ ω : U →* ℂˣ,
        Function.Involutive σ → (∃ x, σ x ≠ x) →
        bar ϖ = ϖ → v ϖ = Multiplicative.ofAdd (1 : ℤ) →
        n = 2*r + Fintype.card I → Function.Injective χ →
        (∀ i, v.ker ≤ (χ i).ker) → (∀ i x, χ i (bar x) = (χ i x)⁻¹) →
        (∀ (x : Eˣ) (y : U), y.val = x / bar x → ∏ i, χ i x = ω y) →
        Fintype.card I = n % 2 ∧ (∀ i, χ i = 1) ∧ ω = 1) := by
  classical
  intro E I _ _ σ v π χ n r bar U ω hinv hnt hπ hv hn hi hk ha hp
  have det (i : I) (x : Eˣ) : χ i x = χ i π ^ (v x).toAdd := by
    have h : x / π ^ (v x).toAdd ∈ v.ker := by
      rw [MonoidHom.mem_ker, map_div, map_zpow, hv, div_eq_one, ← ofAdd_zsmul]
      simp
    have := MonoidHom.mem_ker.mp (hk i h)
    rwa [map_div, map_zpow, div_eq_one] at this
  have uniq (i j : I) (h : χ i π = χ j π) : i = j := by
    apply hi
    ext x
    rw [det i, det j, h]
  have signs (i : I) : (χ i π : ℂ) = 1 ∨ (χ i π : ℂ) = -1 := by
    have h := ha i π
    rw [hπ] at h
    apply mul_self_eq_one_iff.mp
    rw [← Units.val_mul, eq_inv_iff_mul_eq_one.mp h, Units.val_one]
  have ones (i : I) : χ i π = 1 := by
    have prod := hp π 1 (by simp [hπ])
    rw [map_one] at prod
    by_contra h
    have neg (j : I) (hj : χ j π ≠ 1) : (χ j π : ℂ) = -1 :=
      (signs j).resolve_left (fun e => hj (Units.ext e))
    rw [Finset.prod_eq_single i] at prod
    · exact h prod
    · intro j _ hji
      by_contra hj
      exact hji (uniq j i (Units.ext ((neg j hj).trans (neg i h).symm)))
    · simp
  have hχ (i : I) : χ i = 1 := by
    ext x
    simp [det i x, ones]
  refine ⟨?_, hχ, ?_⟩
  · have h : Fintype.card I ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun i j => uniq i j ((ones i).trans (ones j).symm)⟩
    omega
  ext y
  let a : E := y.val
  have norm : a * σ a = 1 := by
    have h : y.val * bar y.val = 1 := MonoidHom.mem_ker.mp y.property
    exact congrArg (fun x : Eˣ => (x : E)) h
  obtain ⟨b, hb⟩ : ∃ b : E, b + a * σ b ≠ 0 := by
    by_contra! h
    obtain ⟨b, hb⟩ := hnt
    have h1 := h 1
    rw [map_one, mul_one] at h1
    apply hb
    linear_combination σ b * h1 - h b
  let x := Units.mk0 _ hb
  have hy : y.val = x / bar x := by
    rw [eq_div_iff_mul_eq']
    apply Units.ext
    change a * σ (b + a * σ b) = b + a * σ b
    rw [map_add, map_mul, hinv, mul_add, ← mul_assoc, norm, one_mul, add_comm]
  have := hp x y hy
  simpa [hχ] using congrArg (fun z : ℂˣ => (z : ℂ)) this.symm

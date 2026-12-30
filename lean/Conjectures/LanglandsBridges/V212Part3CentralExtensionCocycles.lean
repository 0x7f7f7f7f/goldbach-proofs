import Mathlib

theorem Conjectures.LanglandsBridges.V212Part3CentralExtensionCocycles : (by
  classical
  exact
    ∀ (Γ E Q : Type) [Group Γ] [Group E] [Group Q]
      [MulDistribMulAction Γ E] [MulDistribMulAction Γ Q]
      (p : E →* Q),
      Function.Surjective p → p.ker ≤ Subgroup.center E →
      (∀ g : Γ, ∀ x, p (g • x) = g • p x) →
      (∀ a : Γ → E, (∀ g, p (a g) = 1) →
        (∀ g h, a (g*h) = a g * (g • a h)) →
        ∃ z : E, p z = 1 ∧ ∀ g, a g = z⁻¹ * (g • z)) →
      (∀ c : Γ → Γ → E, (∀ g h, p (c g h) = 1) →
        (∀ g h l, c g h * c (g*h) l = (g • c h l) * c g (h*l)) →
        ∃ a : Γ → E, (∀ g, p (a g) = 1) ∧
          ∀ g h, c g h = a g * (g • a h) * (a (g*h))⁻¹) →
      ∀ b : Γ → Q, (∀ g h, b (g*h) = b g * (g • b h)) →
      ∃ u : Γ → E, (∀ g, p (u g) = b g) ∧
        (∀ g h, u (g*h) = u g * (g • u h)) ∧
        ∀ v : Γ → E, (∀ g h, v (g*h) = v g * (g • v h)) →
          ∀ q : Q, (∀ g, p (v g) = q⁻¹ * b g * (g • q)) →
          ∃ z : E, p z = q ∧ ∀ g, v g = z⁻¹ * u g * (g • z)) := by
  classical
  intro Γ E Q _ _ _ _ _ p hp hcent hequiv hH1 hH2 b hb
  have hcomm : ∀ x : E, p x = 1 → ∀ y : E, y * x = x * y := by
    intro x hx y
    exact Subgroup.mem_center_iff.mp (hcent (by simpa [MonoidHom.mem_ker] using hx)) y
  have hsmul_ker : ∀ (g : Γ) (x : E), p x = 1 → p (g • x) = 1 := by
    intro g x hx
    rw [hequiv, hx, smul_one]
  choose s hs using fun g => hp (b g)
  let c : Γ → Γ → E := fun g h => s g * (g • s h) * (s (g * h))⁻¹
  have hc_ker : ∀ g h, p (c g h) = 1 := by
    intro g h
    simp [c, hequiv, hs, hb]
  have hc_coc : ∀ g h l, c g h * c (g * h) l = (g • c h l) * c g (h * l) := by
    intro g h l
    have hgc : p (g • c h l) = 1 := hsmul_ker g (c h l) (hc_ker h l)
    calc
      c g h * c (g * h) l
          = s g * (g • s h) * (g • (h • s l)) * (s (g * h * l))⁻¹ := by
              simp only [c, mul_smul]
              group
      _ = s g * (g • c h l) * (g • s (h * l)) * (s (g * (h * l)))⁻¹ := by
              simp only [c, smul_mul', smul_inv', mul_assoc]
              group
      _ = (g • c h l) * (s g * (g • s (h * l)) * (s (g * (h * l)))⁻¹) := by
              rw [hcomm (g • c h l) hgc (s g)]
              group
      _ = (g • c h l) * c g (h * l) := rfl
  obtain ⟨a, ha_ker, ha_eq⟩ := hH2 c hc_ker hc_coc
  let u : Γ → E := fun g => (a g)⁻¹ * s g
  refine ⟨u, ?_, ?_, ?_⟩
  · intro g
    simp [u, ha_ker, hs]
  · intro g h
    have h1 : s g * (g • s h) = a g * (g • a h) * (a (g * h))⁻¹ * s (g * h) := by
      have h_eq := ha_eq g h
      dsimp only [c] at h_eq
      calc
        s g * (g • s h) = s g * (g • s h) * (s (g * h))⁻¹ * s (g * h) := by group
        _ = a g * (g • a h) * (a (g * h))⁻¹ * s (g * h) := by rw [h_eq]
    have hga : p (g • a h) = 1 := hsmul_ker g (a h) (ha_ker h)
    have hgainv : p (g • a h)⁻¹ = 1 := by simp [hga]
    calc
      u (g * h) = (a (g * h))⁻¹ * s (g * h) := rfl
      _ = (g • a h)⁻¹ * (a g)⁻¹ * (a g * (g • a h) * (a (g * h))⁻¹ * s (g * h)) := by
            group
      _ = (g • a h)⁻¹ * (a g)⁻¹ * (s g * (g • s h)) := by rw [h1]
      _ = (a g)⁻¹ * (g • a h)⁻¹ * (s g * (g • s h)) := by
            rw [← hcomm (g • a h)⁻¹ hgainv (a g)⁻¹]
      _ = (a g)⁻¹ * (s g * (g • a h)⁻¹) * (g • s h) := by
            rw [hcomm (g • a h)⁻¹ hgainv (s g)]
            group
      _ = u g * (g • u h) := by
            simp only [u, smul_mul', smul_inv']
            group
  · intro v hv q hq
    obtain ⟨w, hw⟩ := hp q
    let v' : Γ → E := fun g => w * v g * (g • w)⁻¹
    let a' : Γ → E := fun g => v' g * (u g)⁻¹
    have hv'_coc : ∀ g h, v' (g * h) = v' g * (g • v' h) := by
      intro g h
      simp only [v', hv, smul_mul', smul_inv', mul_smul]
      group
    have ha'_ker : ∀ g, p (a' g) = 1 := by
      intro g
      simp [a', v', u, hequiv, hw, hq, ha_ker, hs]
      group
    have ha'_coc : ∀ g h, a' (g * h) = a' g * (g • a' h) := by
      intro g h
      have hga' : p (g • a' h) = 1 := hsmul_ker g (a' h) (ha'_ker h)
      have hvu : ∀ x, v' x = a' x * u x := fun x => by simp [a']
      have hu_coc : u (g * h) = u g * (g • u h) := by
        have h1 : s g * (g • s h) = a g * (g • a h) * (a (g * h))⁻¹ * s (g * h) := by
          have h_eq := ha_eq g h
          dsimp only [c] at h_eq
          calc
            s g * (g • s h) = s g * (g • s h) * (s (g * h))⁻¹ * s (g * h) := by group
            _ = a g * (g • a h) * (a (g * h))⁻¹ * s (g * h) := by rw [h_eq]
        have hga : p (g • a h) = 1 := hsmul_ker g (a h) (ha_ker h)
        have hgainv : p (g • a h)⁻¹ = 1 := by simp [hga]
        calc
          u (g * h) = (a (g * h))⁻¹ * s (g * h) := rfl
          _ = (g • a h)⁻¹ * (a g)⁻¹ * (a g * (g • a h) * (a (g * h))⁻¹ * s (g * h)) := by
                group
          _ = (g • a h)⁻¹ * (a g)⁻¹ * (s g * (g • s h)) := by rw [h1]
          _ = (a g)⁻¹ * (g • a h)⁻¹ * (s g * (g • s h)) := by
                rw [← hcomm (g • a h)⁻¹ hgainv (a g)⁻¹]
          _ = (a g)⁻¹ * (s g * (g • a h)⁻¹) * (g • s h) := by
                rw [hcomm (g • a h)⁻¹ hgainv (s g)]
                group
          _ = u g * (g • u h) := by
                simp only [u, smul_mul', smul_inv']
                group
      have hmul : a' (g * h) * u (g * h) = a' g * (g • a' h) * u (g * h) := by
        calc
          a' (g * h) * u (g * h) = v' (g * h) := (hvu (g * h)).symm
          _ = v' g * (g • v' h) := hv'_coc g h
          _ = a' g * u g * ((g • a' h) * (g • u h)) := by rw [hvu g, hvu h, smul_mul']
          _ = a' g * (u g * (g • a' h)) * (g • u h) := by group
          _ = a' g * ((g • a' h) * u g) * (g • u h) := by rw [hcomm (g • a' h) hga' (u g)]
          _ = a' g * (g • a' h) * (u g * (g • u h)) := by group
          _ = a' g * (g • a' h) * u (g * h) := by rw [hu_coc]
      exact mul_right_cancel hmul
    obtain ⟨z₀, hz₀_ker, hz₀⟩ := hH1 a' ha'_ker ha'_coc
    refine ⟨z₀ * w, ?_, ?_⟩
    · simp [hz₀_ker, hw]
    · intro g
      have hgz₀ : p (g • z₀) = 1 := hsmul_ker g z₀ hz₀_ker
      have h1 : w * v g * (g • w)⁻¹ = z₀⁻¹ * (g • z₀) * u g := by
        calc
          w * v g * (g • w)⁻¹ = a' g * u g := by simp [a', v']
          _ = z₀⁻¹ * (g • z₀) * u g := by rw [hz₀ g]
      have h2 : v g = w⁻¹ * (z₀⁻¹ * (g • z₀) * u g) * (g • w) := by
        have := congrArg (fun x => w⁻¹ * x * (g • w)) h1
        simpa [mul_assoc] using this
      calc
        v g = w⁻¹ * (z₀⁻¹ * ((g • z₀) * u g)) * (g • w) := by simpa [mul_assoc] using h2
        _ = w⁻¹ * (z₀⁻¹ * (u g * (g • z₀))) * (g • w) := by rw [hcomm (g • z₀) hgz₀ (u g)]
        _ = (z₀ * w)⁻¹ * u g * (g • (z₀ * w)) := by
              simp only [mul_inv_rev, smul_mul']
              group

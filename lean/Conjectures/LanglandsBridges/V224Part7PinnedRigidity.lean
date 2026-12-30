import Mathlib

theorem Conjectures.LanglandsBridges.V224Part7PinnedRigidity : (by
  classical
  exact
    ∀ (G D I J k : Type) [Group G] [Group D] [Field k] (B T : Subgroup G)
      (α : D →* MulAut G) (σ : D →* Equiv.Perm I) (u : I → G)
      (V : J → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
      (ρ : ∀ j, Representation k G (V j)) (r : ∀ j, Representation k D (V j))
      (a b : ∀ j, V j ≃ₗ[k] V j),
      Subgroup.center G = ⊥ → Subgroup.normalizer (B : Set G) ⊓ Subgroup.normalizer (T : Set G) ≤ T →
      Function.Injective σ → (∀ d x, (α d x ∈ B ↔ x ∈ B) ∧ (α d x ∈ T ↔ x ∈ T)) →
      (∀ d i, α d (u i) = u (σ d i)) →
      (∀ t ∈ T, ∀ i j, t*u i*t⁻¹ = u j → i = j) →
      (∀ x y, (∀ j, ρ j x = ρ j y) → x = y) →
      (∀ j d x, r j d * ρ j x = ρ j (α d x) * r j d) →
      (∀ j, ∀ x, Commute (a j).toLinearMap (ρ j x) ∧ Commute (b j).toLinearMap (ρ j x)) →
      (∃ g : G, ∃ d : D, ∀ j, (a j).toLinearMap = (b j).toLinearMap * ρ j g * r j d) →
      a = b) := by
  intro G D I J k _ _ _ B T α σ u V _ _ ρ r a b hcenter hnorm hσ_inj hα_BT hα_u ht_u
    hρ_faith hinter hcomm hex
  rcases hex with ⟨g, d, hfac⟩
  have hconj : ∀ x : G, g * α d x = x * g := by
    intro x
    apply hρ_faith
    intro j
    have hbinv_l : (b j).symm.toLinearMap * (b j).toLinearMap = 1 := by
      ext v
      simp
    have hrinv_r : r j d * r j d⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have hcomm_a : (a j).toLinearMap * ρ j x = ρ j x * (a j).toLinearMap := (hcomm j x).1.eq
    have hcomm_b : (b j).toLinearMap * ρ j x = ρ j x * (b j).toLinearMap := (hcomm j x).2.eq
    have hstep : ρ j g * r j d * ρ j x = ρ j x * (ρ j g * r j d) := by
      have h1 := congrArg (fun f => (b j).symm.toLinearMap * f) hcomm_a
      rw [hfac j] at h1
      have lhs_eq :
          (b j).symm.toLinearMap * ((b j).toLinearMap * ρ j g * r j d * ρ j x) =
            ρ j g * r j d * ρ j x := by
        simp only [mul_assoc]
        rw [← mul_assoc (b j).symm.toLinearMap (b j).toLinearMap, hbinv_l, one_mul]
      have rhs_eq :
          (b j).symm.toLinearMap * (ρ j x * ((b j).toLinearMap * ρ j g * r j d)) =
            ρ j x * (ρ j g * r j d) := by
        have htmp :
            ρ j x * ((b j).toLinearMap * ρ j g * r j d) =
              (b j).toLinearMap * (ρ j x * (ρ j g * r j d)) := by
          simp only [← mul_assoc]
          rw [hcomm_b]
        rw [htmp, ← mul_assoc, hbinv_l, one_mul]
      rw [lhs_eq, rhs_eq] at h1
      exact h1
    have hstep2 : ρ j (g * α d x) * r j d = ρ j (x * g) * r j d := by
      rw [map_mul, map_mul]
      calc
        ρ j g * ρ j (α d x) * r j d = ρ j g * (ρ j (α d x) * r j d) := by rw [mul_assoc]
        _ = ρ j g * (r j d * ρ j x) := by rw [← hinter j d x]
        _ = ρ j g * r j d * ρ j x := by rw [mul_assoc]
        _ = ρ j x * (ρ j g * r j d) := hstep
        _ = ρ j x * ρ j g * r j d := by rw [mul_assoc]
    have h3 := congrArg (fun f => f * r j d⁻¹) hstep2
    simpa only [mul_assoc, hrinv_r, mul_one] using h3
  have hα_conj : ∀ x : G, α d (g * x * g⁻¹) = x := by
    intro x
    have h1 := hconj (g * x * g⁻¹)
    have h2 : g * (α d (g * x * g⁻¹)) = g * x := by
      rw [h1]
      group
    exact mul_left_cancel h2
  have hgB : g ∈ Subgroup.normalizer (B : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [← (hα_BT d (g * x * g⁻¹)).1, hα_conj x]
  have hgT : g ∈ Subgroup.normalizer (T : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [← (hα_BT d (g * x * g⁻¹)).2, hα_conj x]
  have hg_in_T : g ∈ T := hnorm ⟨hgB, hgT⟩
  have hσ_one : σ d = 1 := by
    ext i
    have hi : g * u (σ d i) * g⁻¹ = u i := by
      rw [← hα_u d i]
      have h1 := hconj (u i)
      calc
        g * α d (u i) * g⁻¹ = (u i * g) * g⁻¹ := by rw [h1]
        _ = u i := by group
    exact ht_u g hg_in_T (σ d i) i hi
  have hd_one : d = 1 := hσ_inj (by rw [hσ_one, map_one])
  have hg_center : g ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 := hconj x
    rw [hd_one, map_one, MulAut.one_apply] at h1
    exact h1.symm
  have hg_one : g = 1 := by
    rw [hcenter] at hg_center
    exact Subgroup.mem_bot.mp hg_center
  funext j
  apply LinearEquiv.toLinearMap_injective
  have h := hfac j
  rw [hg_one, hd_one, map_one, map_one, mul_one, mul_one] at h
  exact h

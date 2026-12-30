import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.LanglandsBridges.DanusTwoCosetRetraction : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [CharZero k] [Group G]
      [AddCommGroup V] [Module k V] (ρ : Representation k G V)
      (H : Subgroup G) (s : G) (U : Submodule k V) (p : Module.End k V),
      s ∉ H → (∀ g, g ∈ H ∨ g * s⁻¹ ∈ H) →
      (∀ g, ∀ x ∈ U, ρ g x ∈ U) →
      (∀ x, p x ∈ U) → (∀ x ∈ U, p x = x) →
      (∀ g ∈ H, Commute p (ρ g)) →
      let q := (2:k)⁻¹ • (p + ρ s * p * ρ s⁻¹)
      (∀ g, Commute q (ρ g)) ∧ q * q = q ∧
        LinearMap.range q = U ∧ IsCompl U (LinearMap.ker q)) := by
  classical
  intro k G V _ _ _ _ _ ρ H s U p hsH hcov hUinv hpU hpfix hpH
  dsimp only
  let q : Module.End k V := (2 : k)⁻¹ • (p + ρ s * p * ρ s⁻¹)
  have hs2 : s * s ∈ H := by
    rcases hcov (s * s) with h | h
    · exact h
    · exfalso
      rw [mul_inv_cancel_right] at h
      exact hsH h
  have hnorm : ∀ h ∈ H, s⁻¹ * h * s ∈ H := by
    intro h hh
    rcases hcov (s⁻¹ * h * s) with h1 | h1
    · exact h1
    · exfalso
      rw [mul_inv_cancel_right] at h1
      have hs' : s⁻¹ ∈ H := by
        have := H.mul_mem h1 (H.inv_mem hh)
        simpa using this
      exact hsH (by simpa using H.inv_mem hs')
  have hρ_inv : ∀ g : G, ρ g * ρ g⁻¹ = 1 := fun g => by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hρ_inv' : ∀ g : G, ρ g⁻¹ * ρ g = 1 := fun g => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hqH : ∀ h ∈ H, Commute q (ρ h) := by
    intro h hh
    have hc1 : Commute p (ρ h) := hpH h hh
    have hc2 : Commute (ρ s * p * ρ s⁻¹) (ρ h) := by
      show (ρ s * p * ρ s⁻¹) * ρ h = ρ h * (ρ s * p * ρ s⁻¹)
      have hconj := (hpH (s⁻¹ * h * s) (hnorm h hh)).eq
      calc
        ρ s * p * ρ s⁻¹ * ρ h
            = ρ s * (p * (ρ s⁻¹ * ρ h * ρ s)) * ρ s⁻¹ := by
              simp only [mul_assoc, hρ_inv, mul_one]
        _ = ρ s * (p * ρ (s⁻¹ * h * s)) * ρ s⁻¹ := by
              simp only [map_mul, mul_assoc]
        _ = ρ s * (ρ (s⁻¹ * h * s) * p) * ρ s⁻¹ := by rw [hconj]
        _ = (ρ s * ρ s⁻¹) * ρ h * (ρ s * p * ρ s⁻¹) := by
              simp only [map_mul, mul_assoc]
        _ = ρ h * (ρ s * p * ρ s⁻¹) := by rw [hρ_inv, one_mul]
    exact (hc1.add_left hc2).smul_left (2 : k)⁻¹
  have hqs : Commute q (ρ s) := by
    show q * ρ s = ρ s * q
    dsimp only [q]
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [add_mul, mul_add]
    have h1 : ρ s * p * ρ s⁻¹ * ρ s = ρ s * p := by
      rw [mul_assoc, mul_assoc, hρ_inv', mul_one]
    have h2 : ρ s * (ρ s * p * ρ s⁻¹) = p * ρ s := by
      have hc2 := (hpH (s * s) hs2).eq
      calc
        ρ s * (ρ s * p * ρ s⁻¹)
            = (ρ (s * s) * p) * ρ s⁻¹ := by simp only [map_mul, mul_assoc]
        _ = (p * ρ (s * s)) * ρ s⁻¹ := by rw [← hc2]
        _ = p * ρ s * (ρ s * ρ s⁻¹) := by simp only [map_mul, mul_assoc]
        _ = p * ρ s := by rw [hρ_inv, mul_one]
    rw [h1, h2, add_comm]
  have hqG : ∀ g : G, Commute q (ρ g) := by
    intro g
    rcases hcov g with hg | hg
    · exact hqH g hg
    · have hfac : g = (g * s⁻¹) * s := by simp
      rw [hfac, map_mul]
      exact (hqH (g * s⁻¹) hg).mul_right hqs
  have hqU : ∀ x : V, q x ∈ U := by
    intro x
    have h1 : p x ∈ U := hpU x
    have h2 : (ρ s * p * ρ s⁻¹) x ∈ U := by
      simp only [mul_apply_eq_comp]
      exact hUinv s _ (hpU _)
    change ((2 : k)⁻¹ • (p + ρ s * p * ρ s⁻¹)) x ∈ U
    rw [LinearMap.smul_apply, LinearMap.add_apply]
    exact U.smul_mem (2 : k)⁻¹ (U.add_mem h1 h2)
  have hqfix : ∀ x ∈ U, q x = x := by
    intro x hx
    change ((2 : k)⁻¹ • (p + ρ s * p * ρ s⁻¹)) x = x
    rw [LinearMap.smul_apply, LinearMap.add_apply, hpfix x hx]
    have h2 : (ρ s * p * ρ s⁻¹) x = x := by
      simp only [mul_apply_eq_comp]
      rw [hpfix (ρ s⁻¹ x) (hUinv s⁻¹ x hx), ← mul_apply_eq_comp, hρ_inv]
      rfl
    rw [h2, ← two_smul k x, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
  have hqidem : q * q = q := by
    ext x
    rw [mul_apply_eq_comp]
    exact hqfix (q x) (hqU x)
  have hqrange : LinearMap.range q = U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hqU x
    · intro x hx
      exact ⟨x, hqfix x hx⟩
  have hcompl : IsCompl U (LinearMap.ker q) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      apply le_antisymm _ bot_le
      intro x ⟨hxU, hxker⟩
      rw [Submodule.mem_bot]
      rw [← hqfix x hxU]
      exact hxker
    · rw [codisjoint_iff]
      apply le_antisymm le_top
      intro x _
      have hdecomp : x = q x + (x - q x) := by abel
      rw [hdecomp]
      apply Submodule.add_mem_sup (hqU x)
      rw [LinearMap.mem_ker, map_sub]
      have hqq : q (q x) = q x := hqfix (q x) (hqU x)
      rw [hqq, sub_self]
  exact ⟨hqG, hqidem, hqrange, hcompl⟩

import Mathlib

theorem Conjectures.LanglandsBridges.DanusUnitaryCenterCoboundary : (by
  classical
  exact
    ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ]
      (ε : Γ →* Multiplicative (ZMod 2)) (S : Set Γ) (z : Γ → ℂˣ),
      Continuous z → ε.ker.carrier ⊆ closure S →
      (∀ g ∈ S, z g = 1) →
      (∀ g h, z (g*h) = z g * (if ε g = 1 then z h else (z h)⁻¹)) →
      ∃ b : ℂˣ, ∀ g, z g = b * (if ε g = 1 then b else b⁻¹)⁻¹) := by
  classical
  intro Γ _ _ ε S z hz hs ht hc
  have h1 (g : Γ) (hg : ε g = 1) : z g = 1 :=
    (closure_minimal (show S ⊆ {g | z g = 1} from ht) (isClosed_eq hz continuous_const)) (hs hg)
  have un (x y : Multiplicative (ZMod 2)) (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
    revert hx hy
    fin_cases x <;> fin_cases y <;> decide
  by_cases h : ∃ g, ε g ≠ 1
  · obtain ⟨g,hg⟩ := h
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z g : ℂ) (by decide : 0 < 2)
    have hw0 : w ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : 2 ≠ 0)] at hw
      exact (z g).ne_zero hw.symm
    let b := Units.mk0 w hw0
    have hb : b*b = z g := by apply Units.ext; exact (pow_two w).symm.trans hw
    use b
    intro x
    split
    · rename_i hx; simp [h1 x hx]
    · rename_i hx
      have he := h1 (g⁻¹*x) (by rw [map_mul,map_inv,un _ _ hg hx,inv_mul_cancel])
      have H := hc g (g⁻¹*x)
      simpa [hg,he,hb] using H.trans (by simp [hg,he] : _ = z g)
  · push Not at h
    exact ⟨1,fun x => by simp [h x,h1 x (h x)]⟩

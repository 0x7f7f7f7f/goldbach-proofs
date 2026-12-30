import Mathlib

theorem Conjectures.LanglandsBridges.V2ExcursionTransportIdentity : (by
  classical
  exact
    ∀ (k Z G V H C : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      [AddCommGroup H] [Module k H] [AddCommGroup C] [Module k C]
      (B : Submodule k (Z → k)) (A : Submodule k (Z → Module.Dual k V))
      (P : B →ₗ[k] Module.Dual k C) (Q : A →ₗ[k] Module.Dual k H)
      (ρ : Z → G →* Module.End k V) (δ : G →* Module.End k V)
      (R : G →* Module.End k H) (S : Set G)
      (x : V) (ξ : Module.Dual k V) (cr : C →ₗ[k] H) (an : H →ₗ[k] C)
      (a₀ : B) (L : Module.Dual k C),
      Subgroup.closure S = ⊤ → (∀ g ∈ S, g⁻¹ ∈ S) →
      (∀ g ∈ S, ∀ a : A, ∃ b : A, (∀ z, b.val z = (a.val z).comp (ρ z g)) ∧
        ∀ h, Q a (R g h) = Q b h) →
      (∀ a : A, ∃ b : B, (∀ z, b.val z = a.val z x) ∧ ∀ c, Q a (cr c) = P b c) →
      (∀ b : B, ∃ a : A, (∀ z, a.val z = b.val z • ξ) ∧ ∀ h, P b (an h) = Q a h) →
      P a₀ = L →
      (∀ z, a₀.val z ≠ 0 → ∃ u : V ≃ₗ[k] V, u x = x ∧ (∀ v, ξ (u v) = ξ v) ∧
        ∀ g v, ρ z g (u v) = u (δ g v)) →
      (∀ g, ∀ a : A, ∃ b : A, (∀ z, b.val z = (a.val z).comp (ρ z g)) ∧
        ∀ h, Q a (R g h) = Q b h) ∧
      ∀ g c, L (an (R g (cr c))) = ξ (δ g x) * L c) := by
  classical
  intro k Z G V H C _ _ _ _ _ _ _ _ B A P Q ρ δ R S x ξ cr an a₀ L hs hi ht hc ha he hu
  let D := fun g : G => ∀ a : A, ∃ b : A, (∀ z, b.val z = (a.val z).comp (ρ z g)) ∧
        ∀ h, Q a (R g h) = Q b h
  have mulD {g h} (hg : D g) (hh : D h) : D (g*h) := by
    intro a
    obtain ⟨b,hb,eb⟩ := hg a
    obtain ⟨c,hc',ec⟩ := hh b
    refine ⟨c,fun z => ?_,fun y => ?_⟩
    · rw [hc', hb, map_mul]; rfl
    · rw [map_mul, Module.End.mul_apply, eb, ec]
  have oneD : D 1 := by
    intro a
    exact ⟨a,fun z => by rw [map_one]; rfl,fun y => by rw [map_one]; rfl⟩
  have trans (g : G) : D g := by
    have mem : g ∈ Subgroup.closure S := hs.symm ▸ (Subgroup.mem_top g)
    have both : D g ∧ D g⁻¹ := by
      induction mem using Subgroup.closure_induction with
      | mem a h => exact ⟨ht a h,ht _ (hi a h)⟩
      | one => exact ⟨oneD,by simpa using oneD⟩
      | mul a b _ _ ia ib => exact ⟨mulD ia.1 ib.1,by rw [mul_inv_rev];exact mulD ib.2 ia.2⟩
      | inv a _ ia => exact ⟨ia.2,by simpa using ia.1⟩
    exact both.1
  refine ⟨trans,fun g c => ?_⟩
  obtain ⟨a,h₁,e₁⟩ := ha a₀
  obtain ⟨b,h₂,e₂⟩ := trans g a
  obtain ⟨d,h₃,e₃⟩ := hc b
  have hd : d = ξ (δ g x) • a₀ := by
    apply Subtype.ext
    funext z
    change d.val z = ξ (δ g x) * a₀.val z
    rw [h₃,h₂,LinearMap.comp_apply,h₁,LinearMap.smul_apply,smul_eq_mul]
    by_cases hz : a₀.val z = 0
    · simp [hz]
    obtain ⟨u,hx,hξ,hρ⟩ := hu z hz
    rw [← hx, hρ, hξ, hx, mul_comm]
  rw [← he,e₁,e₂,e₃,hd,map_smul,LinearMap.smul_apply,smul_eq_mul]

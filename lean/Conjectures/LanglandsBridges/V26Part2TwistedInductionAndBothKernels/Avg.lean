import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.AvgLift

/-! Pullback of twisted relations and equivariance modulo the quotient kernel. -/
noncomputable section

namespace TJ.Avg

variable {k G V ι : Type} [Field k] [Group G] [AddCommGroup V] [Module ℂ V] [Fintype ι]

theorem pullback (N : G → Prop) (ζ : G → ℂ) (ρ : G →* Module.End ℂ V)
    {C : Type} [Group C] (l : C →* G) (J₀ : Subgroup C) (β : C → ℂ)
    (hl : ∀ a, N a ↔ ∃ j ∈ J₀, l j = a) (hβ : ∀ j ∈ J₀, β j = 1) :
    Submodule.span ℂ {v : V | ∃ j ∈ J₀, ∃ w : V, v = β j • ρ (l j) w - ζ (l j) • w} =
    Rall ρ N ζ := by
  unfold Rall
  apply congrArg (Submodule.span ℂ)
  ext v
  constructor
  · rintro ⟨j, hj, w, rfl⟩
    exact ⟨l j, (hl _).mpr ⟨j, hj, rfl⟩, w, by rw [hβ j hj, one_smul]⟩
  · rintro ⟨a, ha, w, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (hl a).mp ha
    exact ⟨j, hj, w, by rw [hβ j hj, one_smul]⟩

theorem scaled_equivariance {H : Subgroup G} {S W₀ : Submodule ℂ (G → ℂ)}
    {F : (G → ℂ) →ₗ[ℂ] (↥H → ℂ)} {p : (G → ℂ) →ₗ[ℂ] V}
    {ρ : G →* Module.End ℂ V} {R₀ : Submodule ℂ V} {E : (↥H → ℂ) →ₗ[ℂ] V}
    (heq : ∀ v ∈ S, ∀ h : ↥H, ∀ x, F (right G h v) x = F v (x*h))
    (hW : W₀ ≤ S)
    (hp : ∀ v ∈ W₀, ∀ a : G, right G a v ∈ W₀ ∧ p (right G a v) = ρ a (p v))
    (hH : ∀ h : ↥H, ∀ v ∈ R₀, ρ h v ∈ R₀)
    (hE : ∀ v ∈ W₀, E (F v) - p v ∈ R₀) (h : ↥H) (c : ℂ) :
    ∀ x ∈ W₀.map F,
      let y := fun a : ↥H => c * x (a*h)
      y ∈ W₀.map F ∧ E y - c • ρ h (E x) ∈ R₀ := by
  rintro _ ⟨v, hv, rfl⟩ y
  have hy : y = c • F (right G h v) := by
    funext a
    change c * F v (a*h) = c * F (right G h v) a
    rw [heq v (hW hv)]
  obtain ⟨hm, he⟩ := hp v hv h
  rw [hy]
  refine ⟨(W₀.map F).smul_mem _ ⟨_, hm, rfl⟩, ?_⟩
  rw [map_smul, ← smul_sub]
  apply R₀.smul_mem
  have h₁ := hE _ hm
  have h₂ := hH h _ (hE v hv)
  rw [he] at h₁
  rw [map_sub] at h₂
  simpa only [sub_sub_sub_cancel_right] using R₀.sub_mem h₁ h₂

theorem lift
    (H : Subgroup G) (N : G → Prop) (ζ : G → ℂ) (S : Submodule ℂ (G → ℂ))
    (F : (G → ℂ) →ₗ[ℂ] (↥H → ℂ)) (W₀ : Submodule ℂ (G → ℂ))
    (ρ : G →* Module.End ℂ V) (p : (G → ℂ) →ₗ[ℂ] V)
    (ord : k → ℤ) (α : ι → ℂ) (diag : ↥H → ι → k)
    (hord : ord 1 = 0) (h1 : ζ 1 = 1)
    (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover (right G) N ζ S)
    (hker : ∀ v ∈ S, F v = 0 ↔ v ∈ R (right G) N ζ S)
    (heq : ∀ v ∈ S, ∀ h : ↥H, ∀ x, F (right G h v) x = F v (x*h))
    (hW : W₀ ≤ S)
    (hp : ∀ v ∈ W₀, ∀ a : G, right G a v ∈ W₀ ∧ p (right G a v) = ρ a (p v))
    (hs : ∀ w : V, ∃ v ∈ W₀, p v = w)
    (hH : ∀ h : ↥H, ∀ v ∈ Rall ρ N ζ, ρ h v ∈ Rall ρ N ζ) :
    let R₀ := Rall ρ N ζ
    ∃ E : (↥H → ℂ) →ₗ[ℂ] V,
      (∀ v ∈ W₀, E (F v) - p v ∈ R₀) ∧
      (∀ v : V, ∃ x ∈ W₀.map F, v - E x ∈ R₀) ∧
      ∀ (C : Type) [Group C] (l : C →* G) (ν : C →* kˣ)
        (b : ℂˣ) (J₀ : Subgroup C),
        (∀ a, (N a ↔ ∃ j ∈ J₀, l j = a)) →
        (∀ j ∈ J₀, ν j = 1) →
        let β := fun j => (b : ℂ) ^ ord (ν j : k)
        let act := fun j v => β j • ρ (l j) v
        Submodule.span ℂ {v : V | ∃ j ∈ J₀, ∃ w : V,
          v = act j w - ζ (l j) • w} = R₀ ∧
        ∀ (j : C) (h : ↥H), (l j = h →
          (∀ x ∈ W₀.map F,
            let y := fun a : ↥H => β j * x (a*h)
            y ∈ W₀.map F ∧ E y - act j (E x) ∈ R₀) ∧
          ((∀ i, ‖α i‖ = 1) → ‖(b : ℂ)‖ = 1 →
            ‖β j * ∏ i : ι, (α i)^ord (diag h i)‖ = 1)) := by
  intro R₀
  obtain ⟨E, he, hv⟩ := lift_core F h1 hmul hc hker hW (fun v h a => (hp v h a).2) hs
  refine ⟨E, he, hv, ?_⟩
  intro C _ l ν b J₀ hl hν β act
  constructor
  · apply pullback N ζ ρ l J₀ β hl
    intro j hj
    simp only [β, hν j hj, Units.val_one, hord, zpow_zero]
  · intro j h hj
    constructor
    · unfold act
      rw [hj]
      exact scaled_equivariance heq hW hp hH he h (β j)
    · intro hα hb
      simp only [β, norm_mul, norm_zpow, hb, one_zpow, norm_prod, hα, Finset.prod_const_one, one_mul]

end TJ.Avg

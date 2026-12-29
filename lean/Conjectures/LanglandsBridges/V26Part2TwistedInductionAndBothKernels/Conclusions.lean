import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Transport

/-! Conclusions in the original coordinates, including both original
relation spaces and the scaled pullbacks. -/
noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)


theorem un_eq : U R.setup.g = R.N := funext fun a => propext (R.setup_un a)
theorem xi_eq : R.setup.xi = R.ζ := funext R.setup_xi

def rel := Submodule.span ℂ {x : G → ℂ |
  ∃ a : G, R.N a ∧ ∃ v, R.source R.z R.s v ∧ x = Avg.right G a v - R.ζ a • v}

theorem rel_eq : R.setup.rel = R.rel := by
  unfold Setup.rel Avg.R rel
  rw [R.un_eq,R.xi_eq]
  apply congrArg (Submodule.span ℂ)
  ext x
  simp only [Set.mem_ofPred_eq,R.src_iff]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : G →* Module.End ℂ V)

def surj (z₀ s₀ : ℂ) (W : Submodule ℂ (G → ℂ)) (p : (G → ℂ) →ₗ[ℂ] V) :=
  (∀ v ∈ W, R.source z₀ s₀ v) ∧
  (∀ v ∈ W, ∀ a : G, Avg.right G a v ∈ W ∧ p (Avg.right G a v) = ρ a (p v)) ∧
  ∀ w : V, ∃ v ∈ W, p v = w

abbrev R₀ := Avg.Rall ρ R.N R.ζ

theorem relations_eq : R.setup.relations ρ = R.R₀ ρ := by
  unfold Setup.relations
  rw [R.un_eq,R.xi_eq]

theorem stable : ∀ h : ↥R.H, ∀ v ∈ R.R₀ ρ, ρ h v ∈ R.R₀ ρ := by
  rw [← R.relations_eq]
  exact R.setup.stable ρ

variable [LocallyCompactSpace k]

theorem conclusion (F : (G → ℂ) →ₗ[ℂ] (↥R.H → ℂ)) (hf : R.setup.Good F)
    (W : Submodule ℂ (G → ℂ)) (p : (G → ℂ) →ₗ[ℂ] V)
    (hs : R.surj ρ R.z R.s W p) :
    (∀ h : ↥R.H, ∀ v ∈ R.R₀ ρ, ρ h v ∈ R.R₀ ρ) ∧
    ((∃ x, R.pick x ∧ R.L x = 0 ∧ x ≠ 0 ∧ R.Q x = 0) →
      ∀ (z' : ℂ) W' p', z' ≠ 0 → R.surj ρ z' (-R.s) W' p' → R.R₀ ρ = ⊤) ∧
    ∃ E : (↥R.H → ℂ) →ₗ[ℂ] V,
      (∀ v ∈ W, E (F v) - p v ∈ R.R₀ ρ) ∧
      (∀ v : V, ∃ x ∈ W.map F, v - E x ∈ R.R₀ ρ) ∧
      ∀ (C : Type) [Group C] (l : C →* G) (ν : C →* kˣ) (b : ℂˣ) (J₀ : Subgroup C),
        (∀ a, R.N a ↔ ∃ j ∈ J₀, l j = a) →
        (∀ j ∈ J₀, ν j = 1) →
        let β := fun j => (b : ℂ) ^ R.ord (ν j : k)
        let act := fun j v => β j • ρ (l j) v
        Submodule.span ℂ {v : V | ∃ j ∈ J₀, ∃ w : V,
          v = act j w - R.ζ (l j) • w} = R.R₀ ρ ∧
        ∀ (j : C) (h : ↥R.H), l j = h →
          (∀ x ∈ W.map F,
            let y := fun a : ↥R.H => β j * x (a*h)
            y ∈ W.map F ∧ E y - act j (E x) ∈ R.R₀ ρ) ∧
          ((∀ i, ‖R.α i‖ = 1) → ‖(b : ℂ)‖ = 1 →
            ‖β j * ∏ i, (R.α i)^R.ord (R.g h (e (Inert.tail i)) (e (Inert.tail i)))‖ = 1) := by
  have hw : R.setup.Surj ρ W p := ⟨fun v hv => (R.src_iff v).mpr (hs.1 v hv),hs.2⟩
  refine ⟨R.stable ρ,?_,?_⟩
  · intro hx z' W' p' hz' hs'
    have hw' : (R.setup.other z' hz').Surj ρ W' p' :=
      ⟨fun v hv => (R.source_other _ hz' v).mpr (hs'.1 v hv),hs'.2⟩
    rw [← R.relations_eq]
    exact Setup.vanish hf hw (R.bridge.iso hx) z' hz' hw'
  have hk (v) (hv : v ∈ R.setup.S) :
      F v = 0 ↔ v ∈ Avg.R (Avg.right G) R.N R.ζ R.setup.S := by
    rw [← R.un_eq,← R.xi_eq]
    exact (hf v hv).2.1
  apply Avg.lift R.H R.N R.ζ R.setup.S F W ρ p R.ord R.α
    (fun h i => R.g h (e (Inert.tail i)) (e (Inert.tail i))) R.setup.sc.ord_one
    _ _ _ hk (fun v h => (hf v h).2.2) hw.1 hs.2.1 hs.2.2 (R.stable ρ)
  · rw [← R.xi_eq]
    exact R.setup.xi_one
  · rw [← R.xi_eq,← R.un_eq]
    exact R.setup.xi_mul
  · rw [← R.xi_eq,← R.un_eq]
    exact R.setup.cover

end TJ.Raw

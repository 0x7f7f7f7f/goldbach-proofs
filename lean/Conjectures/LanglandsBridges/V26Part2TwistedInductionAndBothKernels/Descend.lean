import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Avg
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitBasic

/-! Descent to the quotient by the twisted relations. -/
noncomputable section

namespace TJ.Avg

variable {k G V : Type} [NontriviallyNormedField k] [Group G] [AddCommGroup V] [Module ℂ V]
  {n : ℕ}

theorem top_of_trivial (R : Submodule ℂ V) (h : ∀ v : V ⧸ R, v = 0) : R = ⊤ := by
  apply top_unique
  intro v _
  exact (Submodule.Quotient.mk_eq_zero R).mp (h (R.mkQ v))

variable (H : Subgroup G) (N : G → Prop) (ζ : G → ℂ) (ρ : G →* Module.End ℂ V)
  (hH : ∀ h : ↥H, ∀ v ∈ Rall ρ N ζ, ρ h v ∈ Rall ρ N ζ)

/-- The action of the stabilizing subgroup on the twisted coinvariants. -/
def descend : ↥H →* Module.End ℂ (V ⧸ Rall ρ N ζ) where
  toFun h := (Rall ρ N ζ).mapQ (Rall ρ N ζ) (ρ h) (fun {v} hv => hH h v hv)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (Rall ρ N ζ).mkQ_surjective x
    change (Rall ρ N ζ).mkQ (ρ 1 v) = (Rall ρ N ζ).mkQ v
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (Rall ρ N ζ).mkQ_surjective x
    change (Rall ρ N ζ).mkQ (ρ (a.val*b.val) v) = (Rall ρ N ζ).mkQ (ρ a (ρ b v))
    rw [map_mul]
    rfl

/-- A presentation of a quotient of the original representation induces a
presentation of its twisted coinvariants inside the split principal series. -/
theorem presents (g : ↥H →* LiuSplit.Mat k n) (q : ℕ) (ord : k → ℤ) (α : Fin n → ℂ)
    (S : Submodule ℂ (G → ℂ)) (F : (G → ℂ) →ₗ[ℂ] (↥H → ℂ))
    (W : Submodule ℂ (G → ℂ)) (p : (G → ℂ) →ₗ[ℂ] V)
    (h1 : ζ 1 = 1)
    (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover (right G) N ζ S)
    (hker : ∀ v ∈ S, F v = 0 ↔ v ∈ R (right G) N ζ S)
    (heq : ∀ v ∈ S, ∀ h : ↥H, ∀ x, F (right G h v) x = F v (x*h))
    (hW : W ≤ S)
    (hp : ∀ v ∈ W, ∀ a : G, right G a v ∈ W ∧ p (right G a v) = ρ a (p v))
    (hs : ∀ w : V, ∃ v ∈ W, p v = w)
    (hps : ∀ v ∈ S, LiuSplit.PS g q ord α (F v)) :
    ∃ p', LiuSplit.Presents g q ord α (descend H N ζ ρ hH) (W.map F) p' := by
  obtain ⟨E, he, _⟩ := lift_core F h1 hmul hc hker hW (fun v h a => (hp v h a).2) hs
  let R₀ := Rall ρ N ζ
  let p' := R₀.mkQ.comp E
  have hp' (v : G → ℂ) (hv : v ∈ W) : p' (F v) = R₀.mkQ (p v) :=
    (Submodule.Quotient.eq R₀).mpr (he v hv)
  refine ⟨p', ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hps v (hW hv)
  · rintro _ ⟨v, hv, rfl⟩ h
    have hr : LiuSplit.rt h (F v) = F (right G h v) := (funext (heq v (hW hv) h)).symm
    obtain ⟨hm, hpv⟩ := hp v hv h
    rw [hr]
    refine ⟨⟨_, hm, rfl⟩, ?_⟩
    rw [hp' _ hm, hp' _ hv, hpv]
    rfl
  · intro x
    obtain ⟨w, rfl⟩ := R₀.mkQ_surjective x
    obtain ⟨v, hv, rfl⟩ := hs w
    exact ⟨F v, ⟨v, hv, rfl⟩, hp' v hv⟩

end TJ.Avg

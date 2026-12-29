import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Basic

private theorem wh_full {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (s : Set D) (x : D → ℂ) (hx : Continuous x)
    (hs : ∀ h ∈ s, ∀ g, x (g * h) = x g) :
    ∀ h ∈ closure (Subgroup.closure s : Set D), ∀ g, x (g * h) = x g := by
  have hgen : ∀ h ∈ Subgroup.closure s, ∀ g, x (g * h) = x g := by
    intro h hh
    refine Subgroup.closure_induction (p := fun h _ => ∀ g, x (g * h) = x g)
      hs ?_ ?_ ?_ hh
    · intro g
      rw [mul_one]
    · intro a b _ _ ha hb g
      rw [← mul_assoc, hb, ha]
    · intro a _ ha g
      simpa [mul_assoc] using (ha (g * a⁻¹)).symm
  intro h hh g
  have he : Set.EqOn (fun u => x (g * u)) (fun _ => x g)
      (Subgroup.closure s : Set D) := fun u hu => hgen u hu g
  exact he.closure (hx.comp (continuous_const.mul continuous_id)) continuous_const hh
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V25Part4DerivedRestrictionPreservesWhittakerLevel : (by
  classical
  exact
    ∀ (G D A N X V E T L H : Type)
      [Group G] [Group D] [Group A] [Group N]
      [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace D] [IsTopologicalGroup D]
      (i : D →* G) (j : N →* D) (j' : N →* G)
      (R : Subgroup G) (S : Subgroup D)
      (J : X → Subgroup G) (K : X → Subgroup D) (U : Set X)
      (sim : X → G →* A) (χ : X → A →* ℂˣ)
      (localG : V → G → E) (localD : V → D → T) (emb : V → T → E)
      (d : G) (d₁ : D)
      (ψ : N →* ℂˣ) (μ : (N → ℂ) →ₗ[ℂ] ℂ)
      (P : L → Submodule ℂ (G → ℂ)) (Q : H → Submodule ℂ (D → ℂ))
      (dual : L → H),
      let cut := fun x : G → ℂ => fun h => x (i h)
      let W := fun {B : Type} [Group B] (u : N →* B) (t : B) (x : B → ℂ) =>
        μ (fun z => x (u z*t) * (↑((ψ z)⁻¹) : ℂ))
      let fixed := fun {B : Type} [Group B] (x : B → ℂ) (h : B) =>
        ∀ g, x (g*h) = x g
      let K₀ := Subgroup.closure {h : D | ∃ v ∈ U, h ∈ K v}
      let full := fun x : D → ℂ => ∀ h ∈ closure (K₀ : Set D), fixed x h
      Function.Injective i → Continuous i → i.comp j = j' →
      (∀ s ∈ S, i s ∈ R) →
      (∀ u v, (∀ t, localG t u = localG t v) → u = v) →
      (∀ t h, localG t (i h) = emb t (localD t h)) →
      (∀ t, localG t d = emb t (localD t d₁)) →
      (∀ v ∈ U, ∀ h ∈ K v, i h ∈ J v ∧ sim v (i h) = 1) →
      (∀ θ, ∀ x ∈ P θ, cut x ∈ Q (dual θ)) →
      ∀ (σ : L) (f : G → ℂ),
        f ∈ P σ → Continuous f → (∀ r ∈ R, ∀ g, f (r*g) = f g) →
        W j' d f ≠ 0 →
        (∀ v ∈ U, ∀ h ∈ J v, ∀ g,
          f (g*h) = (↑((χ v (sim v h))⁻¹) : ℂ) * f g) →
        i d₁ = d ∧ cut f ∈ Q (dual σ) ∧
        (∀ s ∈ S, ∀ t, cut f (s*t) = cut f t) ∧
        full (cut f) ∧ (∀ v ∈ U, ∀ h ∈ K v, fixed (cut f) h) ∧
        W j d₁ (cut f) = W j' d f ∧ W j d₁ (cut f) ≠ 0 ∧ cut f ≠ 0) := by
  intro G D A N X V E T L H _ _ _ _ _ _ _ _ i j j' R S J K U sim χ
    localG localD emb d d₁ ψ μ P Q dual cut W fixed K₀ full
    _ hi hij hS hsep hlocal hd hK hdual σ f hf hcont hR hn hχ
  have he : i d₁ = d :=
    hsep _ _ (fun t => (hlocal t d₁).trans (hd t).symm)
  have hfix : ∀ v ∈ U, ∀ h ∈ K v, fixed (cut f) h := by
    intro v hv h hh g
    obtain ⟨hJ, hsim⟩ := hK v hv h hh
    change f (i (g * h)) = f (i g)
    rw [map_mul, hχ v hv (i h) hJ (i g), hsim]
    simp
  have hw : W j d₁ (cut f) = W j' d f := by
    apply congrArg μ
    funext z
    have hz : i (j z) = j' z := congrArg (fun u : N →* G => u z) hij
    change f (i (j z * d₁)) * (↑((ψ z)⁻¹) : ℂ) =
      f (j' z * d) * (↑((ψ z)⁻¹) : ℂ)
    rw [map_mul, hz, he]
  have hw' : W j d₁ (cut f) ≠ 0 := by
    rw [hw]
    exact hn
  refine ⟨he, hdual σ f hf, ?_, ?_, hfix, hw, hw', ?_⟩
  · intro s hs t
    change f (i (s * t)) = f (i t)
    rw [map_mul]
    exact hR (i s) (hS s hs) (i t)
  · apply wh_full {h : D | ∃ v ∈ U, h ∈ K v} (cut f) (hcont.comp hi)
    rintro h ⟨v, hv, hh⟩
    exact hfix v hv h hh
  · intro hz
    apply hw'
    rw [hz]
    unfold W
    rw [← map_zero μ]
    apply congrArg μ
    funext z
    exact zero_mul _

import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeLabels
import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeComp
import Conjectures.LanglandsBridges.TenParameterContactChart.Normal

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Change

variable {R : Type} [CommRing R]

private theorem cancel_three {f g f' g' u v' : I → A R}
    (h : ∀ i, bind₁ f (g i) = X i) (h' : ∀ i, bind₁ f' (g' i) = X i)
    (hv : ∀ i, bind₁ v' (u i) = X i) (i : I) :
    bind₁ (fun j => bind₁ f (bind₁ f' (v' j))) (bind₁ u (bind₁ g' (g i))) = X i := by
  rw [← bind₁_bind₁ (fun j => bind₁ f' (v' j)) f, ← bind₁_bind₁ v' f',
    bind₁_bind₁ u v', show (fun j => bind₁ v' (u j)) = X from funext hv,
    bind₁_X_left, AlgHom.id_apply,
    bind₁_bind₁ g' f', show (fun j => bind₁ f' (g' j)) = X from funext h',
    bind₁_X_left, AlgHom.id_apply, h]

private theorem transport {wt wt' : I → ℕ} {H H' : A R}
    (τ : Fin 128 ≃ Fin 128) (π : Fin 57 ≃ Fin 57) (f g : I → A R)
    (hw : ∀ i, wt (Equiv.sumCongr τ π i) = wt' i)
    (hf : Preserves wt wt' f) (hg : Preserves wt' wt g)
    (hi : ∀ i, bind₁ g (f i) = X i ∧ bind₁ f (g i) = X i)
    (hH : H = bind₁ f H') (hn : Normal wt' H') : Normal wt H := by
  obtain ⟨f₀, g₀, σ, c, r, s, M, hf₀, hg₀, hr, hs, hM, hm, hi₀, hx, hy, hc, hd, he⟩ := hn
  let ρ := Equiv.sumCongr τ π
  let u : I → A R := fun i => X (ρ i)
  let v' : I → A R := fun i => X (ρ.symm i)
  have hu : Preserves wt wt' u := by
    apply Preserves.of_inl _ τ (fun _ => rfl)
    intro i
    rw [← hw]
    exact Hom.X _ _
  have hv : Preserves wt' wt v' := by
    apply Preserves.of_inl _ τ.symm (fun _ => rfl)
    intro i
    have h : wt' (ρ.symm i) = wt i := by rw [← hw]; exact congrArg wt (ρ.apply_symm_apply i)
    rw [← h]
    exact Hom.X _ _
  have huv (i : I) : bind₁ u (v' i) = X i := by
    dsimp only [v']
    rw [bind₁_X_right]
    exact congrArg X (ρ.apply_symm_apply i)
  have hvu (i : I) : bind₁ v' (u i) = X i := by
    dsimp only [u]
    rw [bind₁_X_right]
    exact congrArg X (ρ.symm_apply_apply i)
  let F := fun i => bind₁ f (bind₁ f₀ (v' i))
  let G := fun i => bind₁ u (bind₁ g₀ (g i))
  have hF : weight wt F := (hf.comp ((Preserves.of_weight hf₀).comp hv)).weight
  have hG : weight wt G := (hu.comp ((Preserves.of_weight hg₀).comp hg)).weight
  have hτ (i : Fin 128) : wt (.inl (τ i)) = wt' (.inl i) := hw (.inl i)
  have hπ (i : Fin 57) : wt (.inr (π i)) = wt' (.inr i) := hw (.inr i)
  refine ⟨F, G, σ.trans π, fun j => τ (c j), r, s, M, hF, hG, hr, hs, hM, hm, ?_, ?_, ?_,
    τ.injective.comp hc, ?_, ?_⟩
  · intro i
    constructor
    · exact cancel_three (fun j => (hi j).2) (fun j => (hi₀ j).1) hvu i
    · exact cancel_three huv (fun j => (hi₀ j).2) (fun j => (hi j).1) i
  · exact (hπ _).trans hx
  · exact (hπ _).trans hy
  · intro j
    rw [hτ, hd]
  · have hρ (i : I) : F (ρ i) = bind₁ f (f₀ i) := by
      dsimp only [F, v']
      rw [bind₁_X_right, ρ.symm_apply_apply]
    have hleft (i : Fin 128) : F (.inl (τ i)) = bind₁ f (f₀ (.inl i)) := hρ (.inl i)
    have hright (i : Fin 57) : F (.inr (π i)) = bind₁ f (f₀ (.inr i)) := hρ (.inr i)
    dsimp only at he ⊢
    rw [hH, he]
    simp only [poly, map_add, map_sum, map_mul, map_pow, bind₁_C_right, Equiv.trans_apply,
      hleft, hright]

theorem normal_order (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R))
    (β β₀ : Fin 120 → L) (γ γ₀ : Fin 57 → L)
    (hrβ : Set.range β = {a | pos a}) (hrγ : Set.range γ = {a | pos a ∧ 0 < a 7})
    (hiβ₀ : Function.Injective β₀) (hβ₀ : ∀ i, pos (β₀ i))
    (hiγ₀ : Function.Injective γ₀) (hγ₀ : ∀ i, pos (γ₀ i) ∧ 0 < γ₀ i 7)
    (htop : γ₀ 56 = θ) :
    Normal (wt₀ β₀ γ₀) (potential (R := R) β₀ γ₀) →
      Normal (wt₀ β γ) (potential (R := R) β γ) := by
  obtain ⟨τ, π, f, g, hw, hf, hg, hd, hd', hi, hH⟩ :=
    change_order hR β β₀ γ γ₀ hrβ hrγ hiβ₀ hβ₀ hiγ₀ hγ₀ htop
  exact transport τ π f g hw (Preserves.of_inl hf τ hd) (Preserves.of_inl hg τ.symm hd') hi hH

end TC.Change

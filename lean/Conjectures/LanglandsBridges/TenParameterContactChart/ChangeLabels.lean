import Conjectures.LanglandsBridges.TenParameterContactChart.ChangePush
import Conjectures.LanglandsBridges.TenParameterContactChart.ShiftEquiv

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Change

variable {R : Type} [CommRing R]

private theorem align {n : ℕ} (κ κ₀ : Fin n → L) {P : L → Prop}
    (hr : Set.range κ = {a | P a}) (hi : Function.Injective κ₀) (hp : ∀ i, P (κ₀ i)) :
    ∃ π : Fin n ≃ Fin n, ∀ i, κ (π i) = κ₀ i := by
  have hx (i : Fin n) : ∃ j, κ j = κ₀ i := by
    change κ₀ i ∈ Set.range κ
    rw [hr]
    exact hp i
  choose f hf using hx
  have hfi : Function.Injective f := by
    intro i j he
    apply hi
    rw [← hf i, ← hf j, he]
  exact ⟨Equiv.ofBijective f hfi.bijective_of_finite, hf⟩

private def extend (τ : Fin 120 ≃ Fin 120) : Fin 128 ≃ Fin 128 :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 8)) τ).trans finSumFinEquiv)

private theorem ext_left (τ : Fin 120 ≃ Fin 120) (i : Fin 8) :
    extend τ (Fin.castAdd 120 i) = Fin.castAdd 120 i := by
  rw [extend, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd (n := 120) i]
  rfl

private theorem ext_right (τ : Fin 120 ≃ Fin 120) (i : Fin 120) :
    extend τ (Fin.natAdd 8 i) = Fin.natAdd 8 (τ i) := by
  rw [extend, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd (m := 8) i]
  rfl

private theorem ext_weight (β β₀ : Fin 120 → L) (γ γ₀ : Fin 57 → L)
    (τ : Fin 120 ≃ Fin 120) (π : Fin 57 ≃ Fin 57)
    (hβ : ∀ i, β (τ i) = β₀ i) (hγ : ∀ i, γ (π i) = γ₀ i) (i : I) :
    wt₀ β γ (Equiv.sumCongr (extend τ) π i) = wt₀ β₀ γ₀ i := by
  rcases i with i | i
  · refine Fin.addCases (m := 8) (n := 120) ?_ ?_ i
    · intro j
      rw [Equiv.sumCongr_apply, Sum.map_inl, ext_left, wt₀_cartan, wt₀_cartan]
    · intro j
      rw [Equiv.sumCongr_apply, Sum.map_inl, ext_right, wt₀_beta, wt₀_beta, hβ]
  · rw [Equiv.sumCongr_apply, Sum.map_inr, wt₀_gamma, wt₀_gamma, hγ]

private theorem field_push (β β₀ : Fin 120 → L) (hβ₀ : ∀ i, pos (β₀ i))
    (τ : Fin 120 ≃ Fin 120) (hβ : ∀ i, β (τ i) = β₀ i)
    (f : I → A R) (hd : ∀ i, f (.inl i) = X (.inl (extend τ i)))
    (p p₀ : (Fin 8 → A R) × (L → A R)) (hp : proj p = push f (proj p₀)) :
    field β p = bind₁ f (field β₀ p₀) := by
  have hcart (i : Fin 8) : p.1 i = bind₁ f (p₀.1 i) :=
    congrArg (fun y => y.1 i) hp
  have hcoord (a : L) (ha : EIC.Rt a) : p.2 a = bind₁ f (p₀.2 a) := by
    rw [← coord_proj _ ha, hp, coord_push, coord_proj _ ha]
  unfold field
  rw [map_add, map_sum, map_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    have hi : EIC.Rt (e i) := by rw [e_eq]; exact EIC.rt_e _
    rw [hcart, hcoord _ hi, map_add, map_mul, d, bind₁_X_right, hd, ext_left]
  · rw [← τ.sum_comp (fun i => d (Fin.natAdd 8 i) * p.2 (-(β i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [hβ, hcoord _ (EIC.rt_neg (hβ₀ i).1), map_mul, d, d, bind₁_X_right, hd, ext_right]

theorem change_order (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R))
    (β β₀ : Fin 120 → L) (γ γ₀ : Fin 57 → L)
    (hrβ : Set.range β = {a | pos a}) (hrγ : Set.range γ = {a | pos a ∧ 0 < a 7})
    (hiβ₀ : Function.Injective β₀) (hβ₀ : ∀ i, pos (β₀ i))
    (hiγ₀ : Function.Injective γ₀) (hγ₀ : ∀ i, pos (γ₀ i) ∧ 0 < γ₀ i 7)
    (htop : γ₀ 56 = θ) :
    ∃ (τ : Fin 128 ≃ Fin 128) (π : Fin 57 ≃ Fin 57) (f g : I → A R),
      (∀ i, wt₀ β γ (Equiv.sumCongr τ π i) = wt₀ β₀ γ₀ i) ∧
      (∀ i, Hom (wt₀ β γ) (f i) 0 (wt₀ β₀ γ₀ i)) ∧
      (∀ i, Hom (wt₀ β₀ γ₀) (g i) 0 (wt₀ β γ i)) ∧
      (∀ i, f (.inl i) = X (.inl (τ i))) ∧
      (∀ i, g (.inl i) = X (.inl (τ.symm i))) ∧
      (∀ i, bind₁ g (f i) = X i ∧ bind₁ f (g i) = X i) ∧
      potential β γ = bind₁ f (potential β₀ γ₀) := by
  obtain ⟨τ, hτ⟩ := align β β₀ hrβ hiβ₀ hβ₀
  obtain ⟨π, hπ⟩ := align γ γ₀ hrγ hiγ₀ hγ₀
  have hγ (i : Fin 57) : pos (γ i) ∧ 0 < γ i 7 := by
    have h : γ i ∈ Set.range γ := ⟨i, rfl⟩
    rw [hrγ] at h
    exact h
  have h2R : IsUnit (2 : R) := by simpa using hR 2 (by decide)
  have h2A : IsUnit (2 : A R) := by simpa only [map_ofNat] using h2R.map (C : R →+* A R)
  obtain ⟨half, h2⟩ := h2A.exists_left_inv
  have ht : γ (π 56) = θ := (hπ _).trans htop
  obtain ⟨c, hc, he⟩ := reorder h2 hγ (wt₀_gamma β γ) ht (Equiv.Perm.map_finRange_perm π).symm
  have hw := ext_weight β β₀ γ γ₀ τ π hτ hπ
  obtain ⟨f, g, hf, hg, hd, hd', hi, hv⟩ := shift_equiv (extend τ) π hw hc
  exact ⟨extend τ, π, f, g, hw, hf, hg, hd, hd', hi,
    field_push β β₀ hβ₀ τ hτ f hd _ _ (act_push γ γ₀ hγ hγ₀ π hπ _ ht h2 c f hv he)⟩

end TC.Change

import Mathlib
import Conjectures.LanglandsBridges.CentralDegreeNormalization

theorem Conjectures.LanglandsBridges.DanusWeilCenterRecovery : (by
  classical
  exact
    ∀ (W J Q : Type) [Group W] [Group J] [CommGroup Q]
      (d : W → ℤ) (φ : W) (ρ : W →* J) (q : J →* Q)
      (S : Subgroup J) (m : ℕ) (a : J),
      (∀ u v, d (u*v) = d u + d v) → d φ = 1 →
      (∀ w, d w = 0 → q (ρ w) = 1) →
      S.Normal → (∀ x ∈ S, ∀ y ∈ S, x*y = y*x) →
      (∀ n : ℕ, 0 < n → ∀ x ∈ S, ∃ y ∈ S, y ^ n = x) →
      Set.Finite {x : J | x ∈ S ∧ q x = 1} →
      0 < m → a ∈ S → q (ρ φ) ^ m = q a →
      ∃ s ∈ S, ∃ ψ : W →* J,
        (∀ w, ρ w = s ^ d w * ψ w) ∧
        (∀ w, d w = 0 → ψ w = ρ w) ∧
        Set.Finite (Set.range (fun w => q (ψ w))) ∧
        Subgroup.centralizer (Set.range ψ) = Subgroup.centralizer (Set.range ρ) ∧
        ∀ (L : Type) [Group L] (i : J →* L) (g : L),
          Commute g (i s) →
          ((∀ w, Commute g (i (ψ w))) ↔ (∀ w, Commute g (i (ρ w))))) := by
  intro W J Q _ _ _ d φ ρ q S m a hd hφ hd0 hSn hSc hdiv hfin hm ha hq
  obtain ⟨hcen, s, hs, _, ψ, hψ, hψ0, hψm, hψq, _⟩ :=
    Conjectures.LanglandsBridges.CentralDegreeNormalization W J Q d φ ρ q S m a hd hφ hd0 hSn hSc
      hdiv hfin hm ha hq
  have hρ : ∀ w, ρ w = s ^ d w * ψ w := by
    intro w; rw [hψ, zpow_neg, mul_inv_cancel_left]
  have hsc : ∀ j : J, Commute j s := fun j => hcen s hs j
  have key : ∀ (L : Type) [Group L] (i : J →* L) (g : L), Commute g (i s) →
      ((∀ w, Commute g (i (ψ w))) ↔ (∀ w, Commute g (i (ρ w)))) := by
    intro L _ i g hg
    constructor
    · intro h w; rw [hρ, map_mul, map_zpow]; exact (hg.zpow_right _).mul_right (h w)
    · intro h w; rw [hψ, map_mul, map_zpow]; exact (hg.zpow_right _).mul_right (h w)
  refine ⟨s, hs, ψ, hρ, hψ0, ?_, ?_, key⟩
  · have hfo : IsOfFinOrder (q (ψ φ)) := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hψm⟩
    have := hfo.finite_zpowers
    refine (Set.toFinite (Subgroup.zpowers (q (ψ φ)) : Set Q)).subset ?_
    rintro _ ⟨w, rfl⟩
    change q (ψ w) ∈ _
    rw [hψq w]; exact Subgroup.zpow_mem_zpowers (q (ψ φ)) (d w)
  · ext g
    simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
    have := key J (MonoidHom.id J) g (hsc g)
    simp only [MonoidHom.id_apply] at this
    exact ⟨fun h w => ((this.1 fun w => (h w).symm) w).eq.symm,
      fun h w => ((this.2 fun w => (h w).symm) w).eq.symm⟩

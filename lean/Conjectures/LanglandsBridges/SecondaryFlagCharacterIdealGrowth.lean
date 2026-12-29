import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Count
import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Growth
import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Lift

theorem Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth : (by
  classical
  exact
    ∃ C : ℕ, ∀ (r : Fin 13), (r.val = 11 ∨ r.val = 12) →
      ∀ c : ℕ, 1 ≤ c → c < r.val + 1 →
        ∃ m₀ : ℕ, ∀ (m M D : ℕ) (μ : Fin 13 → ℕ),
          0 < m → Antitone μ → (∑ i, μ i) = m →
          μ 0 ≤ M → M ≤ μ r + 14 →
          D * (∏ i, Nat.factorial (μ i + (12-i.val))) =
            Nat.factorial m * (∏ i, ∏ j ∈ Finset.univ.filter (fun j : Fin 13 => i < j),
              (μ i + j.val - (μ j + i.val))) →
          (r.val+1)^m ≤ D * (m+1)^C ∧
          (m₀ ≤ m → c^m < D ∧
            ∀ (k Γ J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ]
              [AddCommGroup J] [Module k J] [FiniteDimensional k J]
              (τ : Γ →* Equiv.Perm (Fin m)) (R : Γ →* Module.End k J),
              Function.Surjective τ →
              let V := Fin D → k
              ∀ (U : Equiv.Perm (Fin m) →* Module.End k V)
                (H : Submodule k J) (f : J →ₗ[k] V),
                (∀ W : Submodule k V, (∀ g, ∀ x ∈ W, U g x ∈ W) → W = ⊥ ∨ W = ⊤) →
                (∀ g, ∀ x ∈ H, R g x ∈ H ∧ f (R g x) = U (τ g) (f x)) →
                (∀ y, ∃ x ∈ H, f x = y) →
                let d := (c ^ m)^2 + 1
                ∀ alt : (Fin d → Γ) → (Fin (d+1) → Γ) → Module.End k J,
                  alt = (fun X Y =>
                    ∑ σ : Equiv.Perm (Fin d),
                      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) •
                        (R (Y 0) * (List.ofFn (fun i : Fin d =>
                          R (X (σ i)) * R (Y i.succ))).prod)) →
                  ∀ b : ℕ, 0 < b →
                    ∃ (x : Fin b → Fin d → Γ) (y : Fin b → Fin (d+1) → Γ),
                      (List.ofFn (fun i : Fin b => alt (x i) (y i))).prod ≠ 0)) := by
  refine ⟨832, ?_⟩
  intro r _ c _ hc
  obtain ⟨m₀, hlarge⟩ := FlagGrowth.eventual c (r.val+1) 832 hc
  refine ⟨m₀, ?_⟩
  intro m M D μ hm hμ hs h₁ h₂ hd
  have bound := FlagGrowth.dimension r m M D μ hm hμ hs h₁ h₂ hd
  refine ⟨bound, fun h₀ => ?_⟩
  have strict : c^m < D := by
    by_contra! h
    exact (hlarge m h₀).not_ge (bound.trans (Nat.mul_le_mul_right _ h))
  refine ⟨strict, ?_⟩
  intro k Γ J _ _ _ _ _ _ _ τ R onto V U H f irr action surj d alt halt b _
  subst alt
  let ρ := U.comp τ
  have irr' : ∀ W : Submodule k V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W h
    apply irr W
    intro σ
    obtain ⟨g, rfl⟩ := onto σ
    exact h g
  have size : d ≤ D^2 := Nat.succ_le_of_lt (Nat.pow_lt_pow_left strict (by decide))
  obtain ⟨x, y, nz⟩ := FlagGrowth.witness ρ irr' (Nat.zero_lt_of_lt strict) size b
  refine ⟨x, y, ?_⟩
  have pass : ∀ g, FlagGrowth.descends H f (R g) (ρ g) := action
  exact FlagGrowth.descends.nonzero
    (FlagGrowth.descends.prod (fun i => FlagGrowth.descends.alt pass (x i) (y i))) surj nz

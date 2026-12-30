import Mathlib

theorem Conjectures.LanglandsBridges.DanusTwistScalarSections : (by
  classical
  exact
    ∀ (G : Type) [Group G] (D K : Subgroup G) (χ : G →* ℂˣ)
      (U : Submodule ℂ (G → ℂ)),
      let R := fun g (f : G → ℂ) x => f (x*g)
      let twist := fun (f : G → ℂ) x => (χ x).val * f x
      let stable := fun W : Submodule ℂ (G → ℂ) => ∀ g f, f ∈ W → R g f ∈ W
      let irr := fun W : Submodule ℂ (G → ℂ) =>
        W ≠ ⊥ ∧ stable W ∧ ∀ L : Submodule ℂ (G → ℂ), L ≤ W → stable L → L = ⊥ ∨ L = W
      D ≤ χ.ker → K ≤ χ.ker → irr U →
      (∀ f ∈ U, ∀ d ∈ D, ∀ x, f (d*x) = f x) →
      ∃ W : Submodule ℂ (G → ℂ), (W : Set _) = twist '' (U : Set _) ∧ irr W ∧
        (∀ f ∈ W, ∀ d ∈ D, ∀ x, f (d*x) = f x) ∧
        (∀ f ∈ U, (∀ k ∈ K, R k (twist f) = twist f) ↔ (∀ k ∈ K, R k f = f)) ∧
        ∀ f ∈ U, ∀ g, R g (twist f) = (χ g).val • twist (R g f)) := by
  intro G _ D K χ U R twist stable irr hD hK hU hUD
  obtain ⟨hU0, hUs, hUi⟩ := hU
  let T : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := twist
      invFun := fun f x => (χ x)⁻¹.val * f x
      map_add' := fun f g => by ext x; simp [twist, mul_add]
      map_smul' := fun c f => by ext x; simp [twist]; ring
      left_inv := fun f => by ext x; simp [twist]
      right_inv := fun f => by ext x; simp [twist] }
  have hT : ∀ f, T f = twist f := fun _ => rfl
  have hR : ∀ g f, R g (twist f) = (χ g).val • twist (R g f) := by
    intro g f
    ext x
    simp [R, twist]
    ring
  have hR' : ∀ g f, twist (R g f) = ((χ g)⁻¹).val • R g (twist f) := by
    intro g f
    rw [hR, smul_smul]
    simp
  refine ⟨U.map T.toLinearMap, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, fun f _ g => hR g f⟩
  · intro h
    apply hU0
    rw [eq_bot_iff]
    intro f hf
    have : T f ∈ U.map T.toLinearMap := ⟨f, hf, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simpa using this
  · rintro g _ ⟨f, hf, rfl⟩
    change R g (twist f) ∈ _
    rw [hR]
    exact Submodule.smul_mem _ _ ⟨R g f, hUs g f hf, rfl⟩
  · intro L hL hLs
    have hLle : L.comap T.toLinearMap ≤ U := by
      intro f hf
      obtain ⟨f', hf', e⟩ := hL hf
      have : f' = f := T.injective e
      exact this ▸ hf'
    have hLst : stable (L.comap T.toLinearMap) := by
      intro g f hf
      change twist (R g f) ∈ L
      rw [hR']
      exact L.smul_mem _ (hLs g _ hf)
    have hLeq : L = (L.comap T.toLinearMap).map T.toLinearMap :=
      (Submodule.map_comap_eq_of_surjective T.surjective L).symm
    rcases hUi _ hLle hLst with h | h
    · left; rw [hLeq, h, Submodule.map_bot]
    · right; rw [hLeq, h]
  · rintro _ ⟨f, hf, rfl⟩ d hd x
    change twist f (d * x) = twist f x
    have : χ d = 1 := hD hd
    simp [twist, this, hUD f hf d hd x]
  · intro f _
    refine forall₂_congr fun k hk => ?_
    have : χ k = 1 := hK hk
    rw [hR, this]
    simp only [Units.val_one, one_smul]
    exact T.injective.eq_iff

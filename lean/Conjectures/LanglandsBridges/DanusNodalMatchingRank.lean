import Mathlib

theorem Conjectures.LanglandsBridges.DanusNodalMatchingRank : (by
  classical
  exact
    ∀ (k D : Type) [Field k] [Fintype D] [Nonempty D] (t : D → kˣ)
      (δ : (k × k) →ₗ[k] (D → k)),
      (∀ x d, δ x d = x.1 - (t d).val * x.2) →
      let flat := ∀ d e, t d = t e
      (Function.Injective δ ↔ ¬ flat) ∧
      Module.finrank k (LinearMap.ker δ) = (if flat then 1 else 0) ∧
      Module.finrank k ((D → k) ⧸ LinearMap.range δ) + (if flat then 1 else 2) =
        Fintype.card D) := by
  intro k D _ _ _ t δ hδ flat
  classical
  have hker_not : ¬ flat → LinearMap.ker δ = ⊥ := by
    intro hnf
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    obtain ⟨d, e, hde⟩ : ∃ d e, t d ≠ t e := by
      by_contra h
      push Not at h
      exact hnf h
    have hd : x.1 - (t d : k) * x.2 = 0 := by
      simpa [hδ] using congrFun hx d
    have he : x.1 - (t e : k) * x.2 = 0 := by
      simpa [hδ] using congrFun hx e
    have h2 : ((t d : k) - t e) * x.2 = 0 := by
      linear_combination he - hd
    have hne : (t d : k) - t e ≠ 0 := sub_ne_zero.mpr (fun h => hde (Units.ext h))
    have hx2 : x.2 = 0 := (mul_eq_zero.mp h2).resolve_left hne
    have hx1 : x.1 = 0 := by simpa [hx2] using hd
    exact Prod.ext hx1 hx2
  let ι : (d0 : D) → k →ₗ[k] k × k := fun d0 =>
    { toFun := fun a : k => ((t d0 : k) * a, a)
      map_add' := by intro a b; ext <;> simp [mul_add]
      map_smul' := by intro c a; ext <;> simp [mul_left_comm] }
  have hker_flat : flat → ∃ d0 : D, LinearMap.ker δ = LinearMap.range (ι d0) := by
    intro hf
    obtain ⟨d0⟩ := ‹Nonempty D›
    refine ⟨d0, ?_⟩
    ext x
    constructor
    · intro hx
      have hd : x.1 - (t d0 : k) * x.2 = 0 := by simpa [hδ] using congrFun hx d0
      refine ⟨x.2, ?_⟩
      apply Prod.ext
      · change (t d0 : k) * x.2 = x.1
        linear_combination -hd
      · rfl
    · rintro ⟨a, rfl⟩
      change δ ((t d0 : k) * a, a) = 0
      ext d
      have : t d = t d0 := hf d d0
      simp [hδ, this]
  have hinj : Function.Injective δ ↔ ¬ flat := by
    constructor
    · intro hinj hf
      obtain ⟨d0⟩ := ‹Nonempty D›
      have h0 : δ ((t d0 : k), 1) = 0 := by
        ext d
        have : t d = t d0 := hf d d0
        simp [hδ, this]
      have : ((t d0 : k), (1 : k)) = 0 := hinj (h0.trans (map_zero δ).symm)
      exact one_ne_zero (congrArg Prod.snd this)
    · intro hnf
      exact LinearMap.ker_eq_bot.mp (hker_not hnf)
  have hfin : Module.finrank k (LinearMap.ker δ) = if flat then 1 else 0 := by
    by_cases hf : flat
    · obtain ⟨d0, hke⟩ := hker_flat hf
      have hinj' : Function.Injective (ι d0) := by
        intro a b h
        exact congrArg Prod.snd h
      have hr : Module.finrank k (LinearMap.range (ι d0)) = 1 := by
        rw [LinearMap.finrank_range_of_inj hinj', Module.finrank_self]
      rw [if_pos hf, hke, hr]
    · rw [if_neg hf, hker_not hf, finrank_bot]
  have hquot : Module.finrank k ((D → k) ⧸ LinearMap.range δ) + (if flat then 1 else 2) =
      Fintype.card D := by
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
    have hrk : Module.finrank k (LinearMap.range δ) + Module.finrank k (LinearMap.ker δ) =
        Module.finrank k (k × k) := LinearMap.finrank_range_add_finrank_ker δ
    have hdom : Module.finrank k (k × k) = 2 := by simp
    have hamb : Module.finrank k (D → k) = Fintype.card D := by simp
    rw [hamb] at hsum
    rw [hdom] at hrk
    rw [hfin] at hrk
    by_cases hf : flat
    · rw [if_pos hf] at hrk ⊢
      omega
    · rw [if_neg hf] at hrk ⊢
      omega
  exact ⟨hinj, hfin, hquot⟩

import Mathlib

theorem Conjectures.LanglandsBridges.DanusPrescribedInductionSection : (by
  classical
  exact
    ∀ (G M V I : Type) [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (π : ↥P →* M) (δ : ↥P →* ℂˣ)
      (τ : Representation ℂ M V) (v : V)
      (T : I → Module.End ℂ (G → V)) (c : I → ℂ),
      let E := fun s : G → V =>
        (∀ (p : ↥P) (x : G), s (p.val * x) = (δ p).val • τ (π p) (s x)) ∧
        (∀ x, ∀ j ∈ J, s (x*j) = s x) ∧
        (∀ x, s x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val)
      v ≠ 0 →
      (∀ p : ↥P, p.val ∈ J → δ p = 1 ∧ τ (π p) v = v) →
      (∀ i s, E s → E (T i s)) →
      (∀ i s, E s → s 1 = v → T i s 1 = c i • v) →
      (∃! s, E s ∧ s 1 = v) ∧
      ∃ s, E s ∧ s 1 = v ∧ s ≠ 0 ∧ ∀ i, T i s = c i • s) := by
  classical
  intro G M V I _ _ _ _ P J π δ τ v T c E hv hPJ hT hT1
  have hwd : ∀ (p₁ p₂ : ↥P) (j₁ j₂ : ↥J), p₁.val * j₁.val = p₂.val * j₂.val →
      (δ p₁).val • τ (π p₁) v = (δ p₂).val • τ (π p₂) v := by
    intro p₁ p₂ j₁ j₂ heq
    have hq_val : (p₂⁻¹ * p₁).val = j₂.val * j₁.val⁻¹ := by
      change p₂.val⁻¹ * p₁.val = j₂.val * j₁.val⁻¹
      have h1 : p₂.val⁻¹ * (p₁.val * j₁.val) = p₂.val⁻¹ * (p₂.val * j₂.val) :=
        congrArg (p₂.val⁻¹ * ·) heq
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul] at h1
      have h2 := congrArg (· * j₁.val⁻¹) h1
      rwa [mul_assoc, mul_inv_cancel, mul_one] at h2
    have hqJ : (p₂⁻¹ * p₁).val ∈ J := by
      rw [hq_val]
      exact J.mul_mem j₂.property (J.inv_mem j₁.property)
    obtain ⟨hδq, hτq⟩ := hPJ (p₂⁻¹ * p₁) hqJ
    have hδ : δ p₁ = δ p₂ := by
      have h := congrArg (fun u => δ p₂ * u) hδq
      simpa [map_mul, map_inv] using h
    have hτ : τ (π p₁) v = τ (π p₂) v := by
      have h1 : p₁ = p₂ * (p₂⁻¹ * p₁) := by group
      rw [h1, map_mul, map_mul, Module.End.mul_apply, hτq]
    rw [hδ, hτ]
  have huniq : ∀ s₁ s₂ : G → V, E s₁ → E s₂ → s₁ 1 = s₂ 1 → s₁ = s₂ := by
    intro s₁ s₂ h₁ h₂ h1eq
    funext x
    by_cases hx : ∃ (p : ↥P) (j : ↥J), x = p.val * j.val
    · obtain ⟨p, j, rfl⟩ := hx
      have eval_eq : ∀ s, E s → s (p.val * j.val) = (δ p).val • τ (π p) (s 1) := by
        intro s hs
        rw [hs.1 p j.val]
        have hj := hs.2.1 1 j.val j.property
        rw [one_mul] at hj
        rw [hj]
      rw [eval_eq s₁ h₁, eval_eq s₂ h₂, h1eq]
    · have z₁ : s₁ x = 0 := by_contra fun hne => hx (h₁.2.2 x hne)
      have z₂ : s₂ x = 0 := by_contra fun hne => hx (h₂.2.2 x hne)
      rw [z₁, z₂]
  let s₀ : G → V := fun x =>
    if h : ∃ (p : ↥P) (j : ↥J), x = p.val * j.val
    then (δ h.choose).val • τ (π h.choose) v
    else 0
  have hs₀_eq : ∀ (p : ↥P) (j : ↥J), s₀ (p.val * j.val) = (δ p).val • τ (π p) v := by
    intro p j
    have hex : ∃ (p' : ↥P) (j' : ↥J), p.val * j.val = p'.val * j'.val := ⟨p, j, rfl⟩
    simp only [s₀, dif_pos hex]
    obtain ⟨j', hj'⟩ := hex.choose_spec
    exact hwd hex.choose p j' j hj'.symm
  have hs₀_E : E s₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro p x
      by_cases hx : ∃ (p₀ : ↥P) (j₀ : ↥J), x = p₀.val * j₀.val
      · obtain ⟨p₀, j₀, rfl⟩ := hx
        have hmul : p.val * (p₀.val * j₀.val) = (p * p₀).val * j₀.val := by
          change p.val * (p₀.val * j₀.val) = p.val * p₀.val * j₀.val
          group
        rw [hmul, hs₀_eq, hs₀_eq]
        simp [map_mul, Module.End.mul_apply, map_smul, smul_smul]
      · have hpx : ¬ ∃ (p₀ : ↥P) (j₀ : ↥J), p.val * x = p₀.val * j₀.val := by
          rintro ⟨p₀, j₀, heq⟩
          refine hx ⟨p⁻¹ * p₀, j₀, ?_⟩
          change x = p.val⁻¹ * p₀.val * j₀.val
          rw [mul_assoc, ← heq, ← mul_assoc, inv_mul_cancel, one_mul]
        simp only [s₀, dif_neg hx, dif_neg hpx, map_zero, smul_zero]
    · intro x j hj
      by_cases hx : ∃ (p₀ : ↥P) (j₀ : ↥J), x = p₀.val * j₀.val
      · obtain ⟨p₀, j₀, rfl⟩ := hx
        have hmul : p₀.val * j₀.val * j = p₀.val * (j₀ * ⟨j, hj⟩).val := by
          change p₀.val * j₀.val * j = p₀.val * (j₀.val * j)
          group
        rw [hmul, hs₀_eq, hs₀_eq]
      · have hxj : ¬ ∃ (p₀ : ↥P) (j₀ : ↥J), x * j = p₀.val * j₀.val := by
          rintro ⟨p₀, j₀, heq⟩
          refine hx ⟨p₀, j₀ * ⟨j⁻¹, J.inv_mem hj⟩, ?_⟩
          change x = p₀.val * (j₀.val * j⁻¹)
          rw [← mul_assoc, ← heq, mul_assoc, mul_inv_cancel, mul_one]
        simp only [s₀, dif_neg hx, dif_neg hxj]
    · intro x hx
      by_contra hnot
      exact hx (dif_neg hnot)
  have hs₀_1 : s₀ 1 = v := by
    have h1 : (1 : G) = (1 : ↥P).val * (1 : ↥J).val := by simp
    rw [h1, hs₀_eq]
    simp
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    have : s₀ 1 = 0 := congrFun h0 1
    exact hv (hs₀_1 ▸ this)
  refine ⟨⟨s₀, ⟨hs₀_E, hs₀_1⟩, fun s ⟨hsE, hs1⟩ => huniq s s₀ hsE hs₀_E (hs1.trans hs₀_1.symm)⟩,
    s₀, hs₀_E, hs₀_1, hs₀_ne, ?_⟩
  intro i
  have hcE : E (c i • s₀) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p x
      simp only [Pi.smul_apply, hs₀_E.1 p x, map_smul]
      exact smul_comm _ _ _
    · intro x j hj
      simp only [Pi.smul_apply, hs₀_E.2.1 x j hj]
    · intro x hx
      exact hs₀_E.2.2 x (fun h0 => hx (by simp [h0]))
  refine huniq (T i s₀) (c i • s₀) (hT i s₀ hs₀_E) hcE ?_
  rw [hT1 i s₀ hs₀_E hs₀_1]
  simp [hs₀_1]

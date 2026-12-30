import Mathlib

theorem Conjectures.LanglandsBridges.V28Part6OddDescentDomain : (by
  classical
  exact
    ∀ (G C N : Type) [Group G] [Group C] [Group N]
      (i : C →* G) (j : N →* G) (A : Subgroup C) (B : Subgroup N)
      (Γ : Subgroup G) (S : Set C) (T : Set N),
      Function.Bijective (fun p : C × N => i p.1 * j p.2) →
      (∀ n c, ∃ d, j n * i c * (j n)⁻¹ = i d) →
      (∀ g, g ∈ Γ ↔ ∃ a ∈ A, ∃ b ∈ B, g = i a * j b) →
      (∀ c, ∃! s, s ∈ S ∧ c*s⁻¹ ∈ A) →
      (∀ n, ∃! t, t ∈ T ∧ n*t⁻¹ ∈ B) →
      let U := Set.image (fun p : C × N => i p.1 * j p.2) (S ×ˢ T)
      (∀ g, ∃! u, u ∈ U ∧ g*u⁻¹ ∈ Γ) ∧
      ∀ (f : G → ℂ) (χ : G →* ℂˣ),
        (∀ γ ∈ Γ, ∀ g, f (γ*g) = f g) → (∀ γ ∈ Γ, χ γ = 1) →
        ∀ g c n, ∃! p : C × N, p ∈ S ×ˢ T ∧
          (i c*j n)*(i p.1*j p.2)⁻¹ ∈ Γ ∧
          f (i c*j n*g) / (χ (i c*j n)).val =
            f (i p.1*j p.2*g) / ((χ (i p.1)).val * (χ (j p.2)).val)) := by
  classical
  intro G C N _ _ _ i j A B Γ S T hbij hnorm hΓ hS hT U
  have hinj : ∀ c n c' n', i c * j n = i c' * j n' → c = c' ∧ n = n' := by
    intro c n c' n' h
    have h1 : ((c, n) : C × N) = (c', n') := hbij.1 h
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hiA : ∀ a ∈ A, i a ∈ Γ := fun a ha => (hΓ _).2 ⟨a, ha, 1, B.one_mem, by rw [map_one, mul_one]⟩
  have hjB : ∀ b ∈ B, j b ∈ Γ := fun b hb => (hΓ _).2 ⟨1, A.one_mem, b, hb, by rw [map_one, one_mul]⟩
  have hex : ∀ c n, ∃ s ∈ S, ∃ t ∈ T, (i c * j n) * (i s * j t)⁻¹ ∈ Γ := by
    intro c n
    obtain ⟨t, ⟨ht, htB⟩, _⟩ := hT n
    obtain ⟨d, hd⟩ := hnorm (n * t⁻¹)⁻¹ c
    obtain ⟨s, ⟨hs, hsA⟩, _⟩ := hS d
    refine ⟨s, hs, t, ht, ?_⟩
    have e : (i c * j n) * (i s * j t)⁻¹ = j (n * t⁻¹) * i (d * s⁻¹) := by
      rw [map_mul i, ← hd]
      simp only [map_mul, map_inv]
      group
    rw [e]
    exact Γ.mul_mem (hjB _ htB) (hiA _ hsA)
  have huni : ∀ s ∈ S, ∀ t ∈ T, ∀ s' ∈ S, ∀ t' ∈ T, (i s * j t) * (i s' * j t')⁻¹ ∈ Γ → s = s' ∧ t = t' := by
    intro s hs t ht s' hs' t' ht' h
    obtain ⟨a, ha, b, hb, hab⟩ := (hΓ _).1 h
    obtain ⟨d, hd⟩ := hnorm b s'
    have h1 : i s * j t = i (a * d) * j (b * t') := by
      rw [map_mul i, ← hd, map_mul j]
      have h2 := eq_mul_of_mul_inv_eq hab
      rw [h2]
      group
    obtain ⟨h3, h4⟩ := hinj _ _ _ _ h1
    obtain ⟨t0, _, hu⟩ := hT t
    have h5 : t = t' := (hu t ⟨ht, by rw [mul_inv_cancel]; exact B.one_mem⟩).trans (hu t' ⟨ht', by rw [h4, mul_inv_cancel_right]; exact hb⟩).symm
    have hb1 : b = 1 := by
      rw [h5] at h4
      exact mul_eq_right.1 h4.symm
    have hds : d = s' := by
      rw [hb1, map_one, one_mul, inv_one, mul_one] at hd
      refine (hinj d 1 s' 1 ?_).1
      rw [hd]
    rw [hds] at h3
    obtain ⟨s0, _, hu'⟩ := hS s
    exact ⟨(hu' s ⟨hs, by rw [mul_inv_cancel]; exact A.one_mem⟩).trans (hu' s' ⟨hs', by rw [h3, mul_inv_cancel_right]; exact ha⟩).symm, h5⟩
  have hdiv : ∀ g u u' : G, g * u⁻¹ ∈ Γ → g * u'⁻¹ ∈ Γ → u * u'⁻¹ ∈ Γ := by
    intro g u u' h h'
    have h1 := Γ.mul_mem (Γ.inv_mem h) h'
    have e : (g * u⁻¹)⁻¹ * (g * u'⁻¹) = u * u'⁻¹ := by group
    rwa [e] at h1
  constructor
  · intro g
    obtain ⟨⟨c, n⟩, rfl⟩ := hbij.2 g
    obtain ⟨s, hs, t, ht, h⟩ := hex c n
    refine ⟨i s * j t, ⟨⟨(s, t), ⟨hs, ht⟩, rfl⟩, h⟩, ?_⟩
    rintro _ ⟨⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩, h'⟩
    obtain ⟨e1, e2⟩ := huni s' hs' t' ht' s hs t ht (hdiv _ _ _ h' h)
    change i s' * j t' = _
    rw [e1, e2]
  · intro f χ hf hχ g c n
    obtain ⟨s, hs, t, ht, h⟩ := hex c n
    refine ⟨(s, t), ⟨⟨hs, ht⟩, h, ?_⟩, ?_⟩
    · have e1 : i c * j n * g = ((i c * j n) * (i s * j t)⁻¹) * (i s * j t * g) := by group
      have e2 : χ (i c * j n) = χ (i s) * χ (j t) := by
        have h1 := hχ _ h
        rw [map_mul, map_inv, mul_inv_eq_one] at h1
        rw [h1, map_mul]
      rw [e1, hf _ h, e2, Units.val_mul]
    · rintro ⟨s', t'⟩ ⟨⟨hs', ht'⟩, h', _⟩
      obtain ⟨e1, e2⟩ := huni s' hs' t' ht' s hs t ht (hdiv _ _ _ h' h)
      rw [e1, e2]

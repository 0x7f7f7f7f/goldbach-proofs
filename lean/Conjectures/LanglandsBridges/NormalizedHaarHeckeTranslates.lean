import Mathlib

theorem Conjectures.LanglandsBridges.NormalizedHaarHeckeTranslates : (by
  classical
  exact
    ∀ (G H V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      [Group H] [AddCommGroup V] [Module ℂ V] (ι : G →* H)
      (π : Representation ℂ H V) (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (K : Subgroup G) (a : G) (x : V),
      IsCompact (K : Set G) → IsOpen (K : Set G) → μ (K : Set G) = 1 →
      (∀ k ∈ K, π (ι k) x = x) →
      let D := DoubleCoset.doubleCoset a K K
      let reps := fun (n : ℕ) (g : Fin n → G) =>
        (∀ b : G, Iff (b ∈ D) (∃ i, (g i)⁻¹ * b ∈ K)) ∧
        (∀ i j, (g i)⁻¹ * g j ∈ K → i = j)
      (∃ n g, reps n g) ∧ ∃ y : V, (∀ k ∈ K, π (ι k) y = y) ∧
        (∀ n g, reps n g → y = ∑ j, π (ι (g j)) x) ∧
        ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ y = ∫ b in D, ℓ (π (ι b) x) ∂μ) := by
  classical
  intro G H V _ _ _ _ _ _ _ _ _ ι π μ _ K a x hKc hKo hμK hfix D reps
  have hD_mul_right : ∀ {b k : G}, b ∈ D → k ∈ K → b * k ∈ D := by
    intro b k hb hk
    rw [DoubleCoset.mem_doubleCoset] at hb ⊢
    rcases hb with ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    exact ⟨k₁, hk₁, k₂ * k, K.mul_mem hk₂ hk, by group⟩
  have hD_mul_left : ∀ {k b : G}, k ∈ K → b ∈ D → k * b ∈ D := by
    intro k b hk hb
    rw [DoubleCoset.mem_doubleCoset] at hb ⊢
    rcases hb with ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    exact ⟨k * k₁, K.mul_mem hk hk₁, k₂, hk₂, by group⟩
  have hDc : IsCompact D := by
    have hEq : D = (fun p : G × G => p.1 * a * p.2) '' ((K : Set G) ×ˢ (K : Set G)) := by
      ext b
      simp only [D, DoubleCoset.mem_doubleCoset, Set.mem_image, Set.mem_prod, Prod.exists,
        SetLike.mem_coe]
      constructor
      · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩; exact ⟨k₁, k₂, ⟨hk₁, hk₂⟩, rfl⟩
      · rintro ⟨k₁, k₂, ⟨hk₁, hk₂⟩, rfl⟩; exact ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    rw [hEq]
    exact (hKc.prod hKc).image (by fun_prop)
  have hex : ∃ n g, reps n g := by
    obtain ⟨t, ht⟩ := hDc.elim_finite_subcover
      (fun b : D => (fun z => (b : G)⁻¹ * z) ⁻¹' (K : Set G))
      (fun b => hKo.preimage (continuous_const.mul continuous_id))
      (fun b hb => Set.mem_iUnion.mpr ⟨⟨b, hb⟩, by simp [K.one_mem]⟩)
    have hprune : ∀ s : Finset D,
        ∃ l : List D, (∀ b ∈ s, ∃ c ∈ l, (c : G)⁻¹ * (b : G) ∈ K) ∧
          l.Pairwise (fun c₁ c₂ : D => (c₁ : G)⁻¹ * (c₂ : G) ∉ K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨[], by simp, by simp⟩
      | @insert b s _ ih =>
        rcases ih with ⟨l, hl1, hl2⟩
        by_cases h : ∃ c ∈ l, (c : G)⁻¹ * (b : G) ∈ K
        · refine ⟨l, ?_, hl2⟩
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact h
          · exact hl1 d hd'
        · refine ⟨b :: l, ?_, ?_⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hd'
            · exact ⟨d, List.mem_cons_self, by simp [K.one_mem]⟩
            · rcases hl1 d hd' with ⟨c, hc, hcd⟩
              exact ⟨c, List.mem_cons_of_mem b hc, hcd⟩
          · refine List.pairwise_cons.mpr ⟨?_, hl2⟩
            intro c hc hbc
            exact h ⟨c, hc, by simpa [mul_inv_rev] using K.inv_mem hbc⟩
    rcases hprune t with ⟨l, hl1, hl2⟩
    refine ⟨l.length, fun i => (l.get i : G), ?_, ?_⟩
    · intro b
      constructor
      · intro hb
        have hmem := ht hb
        simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at hmem
        rcases hmem with ⟨d, hdt, hdb⟩
        rcases hl1 d hdt with ⟨c, hcl, hcd⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hcl
        refine ⟨i, ?_⟩
        dsimp only
        rw [hi]
        have hmul : (c : G)⁻¹ * b = ((c : G)⁻¹ * (d : G)) * ((d : G)⁻¹ * b) := by group
        rw [hmul]
        exact K.mul_mem hcd hdb
      · rintro ⟨i, hi⟩
        have hbEq : b = (l.get i : G) * ((l.get i : G)⁻¹ * b) := by group
        rw [hbEq]
        exact hD_mul_right (l.get i).property hi
    · intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (List.pairwise_iff_get.mp hl2 i j hlt hij)
      · rfl
      · exact False.elim (List.pairwise_iff_get.mp hl2 j i hgt
          (by simpa [mul_inv_rev] using K.inv_mem hij))
  have hint : ∀ (n : ℕ) (g : Fin n → G), reps n g →
      ∀ ℓ : V →ₗ[ℂ] ℂ,
        ∫ b in D, ℓ (π (ι b) x) ∂μ = ℓ (∑ i : Fin n, π (ι (g i)) x) := by
    intro n g hg ℓ
    let S : Fin n → Set G := fun i => (fun z => (g i)⁻¹ * z) ⁻¹' (K : Set G)
    have hS_meas : ∀ i, MeasurableSet (S i) :=
      fun i => (hKo.preimage (continuous_const.mul continuous_id)).measurableSet
    have hS_union : D = ⋃ i : Fin n, S i := by
      ext b
      simp only [S, Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
      exact hg.1 b
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro b hbi hbj
      apply hij
      apply hg.2
      have hmul : (g i)⁻¹ * g j = ((g i)⁻¹ * b) * ((g j)⁻¹ * b)⁻¹ := by group
      rw [hmul]
      exact K.mul_mem hbi (K.inv_mem hbj)
    have hS_mu : ∀ i, μ (S i) = 1 := by
      intro i
      change μ ((fun z => (g i)⁻¹ * z) ⁻¹' (K : Set G)) = 1
      rw [MeasureTheory.measure_preimage_mul μ (g i)⁻¹ (K : Set G), hμK]
    have hS_eq : ∀ i, ∀ b ∈ S i, ℓ (π (ι b) x) = ℓ (π (ι (g i)) x) := by
      intro i b hb
      have hbEq : b = g i * ((g i)⁻¹ * b) := by group
      have hact : π (ι b) x = π (ι (g i)) x := by
        conv_lhs => rw [hbEq]
        rw [map_mul, map_mul, mul_apply_eq_comp, hfix _ hb]
      rw [hact]
    have hS_int : ∀ i, MeasureTheory.IntegrableOn (fun b => ℓ (π (ι b) x)) (S i) μ := by
      intro i
      have hfin : μ (S i) ≠ ⊤ := by rw [hS_mu i]; exact ENNReal.one_ne_top
      exact (MeasureTheory.integrableOn_const hfin).congr_fun
        (fun b hb => (hS_eq i b hb).symm) (hS_meas i)
    have hS_eval : ∀ i, ∫ b in S i, ℓ (π (ι b) x) ∂μ = ℓ (π (ι (g i)) x) := by
      intro i
      rw [MeasureTheory.setIntegral_congr_fun (hS_meas i) (hS_eq i),
        MeasureTheory.setIntegral_const]
      simp [MeasureTheory.Measure.real, hS_mu i]
    rw [hS_union, MeasureTheory.integral_iUnion_fintype hS_meas hS_disj hS_int]
    simp_rw [hS_eval]
    rw [map_sum]
  have hsep : ∀ {v w : V}, (∀ ℓ : V →ₗ[ℂ] ℂ, ℓ v = ℓ w) → v = w := by
    intro v w h
    by_contra hne
    have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
    let b := Module.Basis.ofVectorSpace ℂ V
    have hrepr : b.repr (v - w) ≠ 0 := by
      intro hz
      exact hsub (b.repr.injective (by simpa using hz))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
    have hval := h (b.coord i)
    apply hi
    change b.coord i (v - w) = 0
    rw [map_sub, hval, sub_self]
  rcases hex with ⟨n₀, g₀, hg₀⟩
  let y : V := ∑ j : Fin n₀, π (ι (g₀ j)) x
  have huniq : ∀ (n : ℕ) (g : Fin n → G), reps n g → y = ∑ j, π (ι (g j)) x := by
    intro n g hg
    apply hsep
    intro ℓ
    rw [← hint n₀ g₀ hg₀ ℓ, hint n g hg ℓ]
  refine ⟨⟨n₀, g₀, hg₀⟩, y, ?_, huniq, ?_⟩
  · intro k hk
    have hkg : reps n₀ (fun j => k * g₀ j) := by
      constructor
      · intro b
        constructor
        · intro hb
          have hkb : k⁻¹ * b ∈ D := hD_mul_left (K.inv_mem hk) hb
          rcases (hg₀.1 (k⁻¹ * b)).mp hkb with ⟨i, hi⟩
          exact ⟨i, by simpa [mul_assoc] using hi⟩
        · rintro ⟨i, hi⟩
          have hkb : k⁻¹ * b ∈ D := (hg₀.1 (k⁻¹ * b)).mpr ⟨i, by simpa [mul_assoc] using hi⟩
          have hbEq : b = k * (k⁻¹ * b) := by group
          rw [hbEq]
          exact hD_mul_left hk hkb
      · intro i j hij
        apply hg₀.2
        simpa [mul_assoc] using hij
    have hsum : π (ι k) y = ∑ j : Fin n₀, π (ι (k * g₀ j)) x := by
      simp only [y, map_sum, map_mul, mul_apply_eq_comp]
    rw [hsum]
    exact (huniq n₀ (fun j => k * g₀ j) hkg).symm
  · intro ℓ
    exact (hint n₀ g₀ hg₀ ℓ).symm

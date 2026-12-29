import Mathlib

section
namespace LocalChar

theorem project : (by
  classical
  exact
    ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], (p ≠ l →
      ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E]
        [LocallyCompactSpace E] [CharP E p]
        (c : E ≃+* E) (v : Eˣ →* Multiplicative ℤ) (π : Eˣ),
        let bar : Eˣ →* Eˣ := Units.map c.toRingHom.toMonoidHom
        let split := ∀ x : E, c x = x
        let U := v.ker
        let ratio : Eˣ →* Eˣ := MonoidHom.id Eˣ / bar
        let T := if split then U else (MonoidHom.id Eˣ * bar).ker
        let proj := fun u : U => if split then u.val else ratio u.val
        (∀ x : Eˣ, (v x = 1 ↔ ‖(x : E)‖ = 1)) →
        Function.Involutive c → Continuous c → bar π = π →
        v π = Multiplicative.ofAdd (1 : ℤ) → (∀ x : Eˣ, v (bar x) = v x) →
        ∃ q : U →* T, Continuous q ∧ Function.Surjective q ∧ ∀ u : U, (q u).val = proj u)) := by
  classical
  intro p l _ _ _ E _ _ _ _ c v π bar split U ratio T proj _ hc hcont hπ hvπ _
  have hbar (x : Eˣ) : bar (bar x) = x := Units.ext (hc (x : E))
  let q0 : U →* Eˣ := if split then U.subtype else ratio.comp U.subtype
  have eq0 (u : U) : q0 u = proj u := by
    by_cases h : split <;> simp [q0, proj, h]
  have mem (u : U) : q0 u ∈ T := by
    rw [eq0]
    by_cases h : split
    · simpa only [T, proj, ite_eq_left h] using u.property
    · simp only [T, proj, ite_eq_right h, MonoidHom.mem_ker, MonoidHom.mul_apply,
        MonoidHom.id_apply, ratio, MonoidHom.div_apply, map_div, hbar]
      rw [mul_comm u.val (bar u.val), div_self']
  refine ⟨q0.codRestrict T mem, ?_, ?_, eq0⟩
  · have hq0 : Continuous q0 := by
      by_cases h : split
      · rw [show q0 = U.subtype from ite_eq_left h]
        exact continuous_subtype_val
      · rw [show q0 = ratio.comp U.subtype from ite_eq_right h]
        have hb : Continuous bar := Units.continuous_map (f := c.toRingHom.toMonoidHom) hcont
        exact continuous_subtype_val.div' (hb.comp continuous_subtype_val)
    exact hq0.subtype_mk mem
  intro t
  have ht := t.property
  by_cases h : split
  · simp only [T, ite_eq_left h] at ht
    refine ⟨⟨t.val, ht⟩, Subtype.ext ?_⟩
    change q0 _ = t.val
    simp only [eq0, proj, ite_eq_left h]
  simp only [T, ite_eq_right h, MonoidHom.mem_ker, MonoidHom.mul_apply,
    MonoidHom.id_apply] at ht
  have hn : (t.val : E) * c (t.val : E) = 1 := congrArg Units.val ht
  have hex : ∃ w : E, w ≠ 0 ∧ w = (t.val : E) * c w := by
    by_cases he : 1 + (t.val : E) = 0
    · have htneg : (t.val : E) = -1 := eq_neg_of_add_eq_zero_right he
      obtain ⟨x, hx⟩ := not_forall.mp h
      refine ⟨x - c x, sub_ne_zero.mpr (Ne.symm hx), ?_⟩
      rw [map_sub, hc x, htneg]
      ring
    · refine ⟨1 + (t.val : E), he, ?_⟩
      rw [map_add, map_one, mul_add, mul_one, hn, add_comm]
  obtain ⟨x, hx, he⟩ := hex
  let w := Units.mk0 x hx
  have hw : ratio w = t.val := by
    change w / bar w = t.val
    exact div_eq_iff_eq_mul.mpr (Units.ext he)
  let m := -(v w).toAdd
  have hmem : π^m * w ∈ U := by
    change v (π^m * w) = 1
    rw [map_mul, map_zpow, hvπ]
    change m • (1 : ℤ) + (v w).toAdd = 0
    simp [m]
  refine ⟨⟨π^m * w, hmem⟩, Subtype.ext ?_⟩
  change q0 _ = t.val
  simp only [eq0, proj, ite_eq_right h]

  have hone : ratio π = 1 := by
    change π / bar π = 1
    rw [hπ, div_self']
  rw [map_mul, map_zpow, hone, one_zpow, one_mul, hw]

end LocalChar
end

section
namespace LocalChar

theorem normpow (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (F : Type) [NormedField F] [NormedAlgebra (Padic l) F] [FiniteDimensional (Padic l) F] :
    ∀ a : F, ‖a-1‖ < 1 → ‖a^p-1‖ = ‖a-1‖ := by
  let _ : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra (Padic l)
  have hp : ‖(p : F)‖ = 1 := by
    rw [← map_natCast (algebraMap (Padic l) F), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Fact.out).mpr hne.symm
  have near (x y : F) (hy : ‖y‖ = 1) (hx : ‖x-y‖ < 1) : ‖x‖ = 1 := by
    have h : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by
      rw [← sub_eq_add_neg, norm_neg, hy]
      exact hx.trans_le (le_max_right _ _)
    exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max h).trans ((norm_neg y).trans hy)
  intro a ha
  have ha' := near a 1 norm_one ha
  have hsum (m : ℕ) : ‖∑ i ∈ Finset.range m, a^i‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    rw [norm_pow, ha', one_pow]
  have hdiff : ‖(∑ i ∈ Finset.range p, a^i) - (p : F)‖ < 1 := by
    have hconst : (∑ _i ∈ Finset.range p, (1:F)) = p := by simp
    rw [← hconst, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (a-1)) ?_) ha
    intro i _
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hsum i)
  rw [← geom_sum_mul, norm_mul, near _ _ hp hdiff, one_mul]

end LocalChar
end

section
namespace LocalChar

open Filter Topology

theorem level (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (_hne : p ≠ l)
    {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [LocallyCompactSpace E]
    [CharP E p] (U : Subgroup Eˣ) {F : Type} [NormedField F] [NormedAlgebra (Padic l) F]
    [FiniteDimensional (Padic l) F] (χ : U →* Fˣ) (hc : Continuous χ)
    (hd : ∀ a : F, ‖a-1‖ < 1 → ‖a^p-1‖=‖a-1‖) : IsOpen (χ.ker : Set U) := by
  have h1 : Continuous (fun x : U => ((x : Eˣ) : E)) :=
    Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous (fun x : U => (χ x : F)) := Units.continuous_val.comp hc
  have hsrc : ∀ᶠ x : U in 𝓝 (1 : U), ‖((x : Eˣ) : E) - 1‖ < 1 := by
    have ht := (h1.sub (continuous_const (y := (1:E)))).norm.tendsto (1 : U)
    exact ht.eventually (gt_mem_nhds (by simp))
  have htgt : ∀ᶠ x : U in 𝓝 (1 : U), ‖(χ x : F) - 1‖ < 1 := by
    have ht := (h2.sub (continuous_const (y := (1:F)))).norm.tendsto (1 : U)
    exact ht.eventually (gt_mem_nhds (by simp))
  apply χ.ker.isOpen_of_mem_nhds (g := (1 : U))
  filter_upwards [hsrc, htgt] with x hx hy
  have ht : Tendsto (fun n : ℕ => x^(p^n)) atTop (𝓝 (1 : U)) := by
    have hs := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
    rw [tendsto_subtype_rng, Units.isEmbedding_val₀.tendsto_nhds_iff,
      ← tendsto_sub_nhds_zero_iff]
    simpa only [Function.comp_def, sub_pow_char_pow, one_pow, Subgroup.coe_pow,
      Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one] using hs
  have hu : Tendsto (fun n : ℕ => (χ x : F)^(p^n)) atTop (𝓝 (1:F)) := by
    simpa only [Function.comp_def, map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one]
      using (h2.tendsto (1 : U)).comp ht
  have hconst (n : ℕ) : ‖(χ x : F)^(p^n) - 1‖ = ‖(χ x : F) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, hd _ (ih.trans_lt hy), ih]
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mp hu
  simp only [hconst] at hzero
  have he : ‖(χ x : F) - 1‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
  exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp he))

end LocalChar
end

section
namespace LocalChar

open scoped Classical

theorem scalar {Γ : Type} [Group Γ] [TopologicalSpace Γ] (H I : Subgroup Γ) (hle : I ≤ H)
    {F : Type} [NormedField F] (n : ℕ) (hn : 3 ≤ n) (J : Matrix (Fin n) (Fin n) F)
    (ρ : Γ → Matrix (Fin n) (Fin n) F) (h1 : ρ 1 = 1) (hdet : ∀ g, (ρ g).det ≠ 0)
    (hcont : ∀ i j, Continuous (fun g => ρ g i j))
    (hmul : ∀ g h, ρ (g*h) = ρ g *
      (if g ∈ H then ρ h else J * ((ρ h)⁻¹).transpose * J⁻¹))
    (hs : ∀ i : I, ∃ a : Fˣ, ρ i.val = (a:F) • (1 : Matrix (Fin n) (Fin n) F)) :
    ∃ χ : I →* Fˣ, Continuous χ ∧
      (∀ i : I, ρ i.val = (χ i : F) • (1 : Matrix (Fin n) (Fin n) F)) ∧
      ∀ g : Γ, ∀ i j : I, j.val = g*i.val*g⁻¹ → χ j = if g ∈ H then χ i else (χ i)⁻¹ := by
  choose a ha using hs
  let l : Fin n := ⟨0, by omega⟩
  have read (i : I) : (a i : F) = ρ i.val l l := by
    rw [ha]
    simp
  let χ : I →* Fˣ :=
    { toFun := a
      map_one' := by
        apply Units.ext
        rw [read]
        change ρ 1 l l = _
        simp [h1]
      map_mul' := by
        intro i j
        apply Units.ext
        rw [read, Units.val_mul]
        change ρ (i.val * j.val) l l = _
        rw [hmul, ite_eq_left (hle i.property), ha, ha, Matrix.smul_mul, one_mul]
        simp }
  refine ⟨χ, ?_, ha, ?_⟩
  · have hc : Continuous (fun i : I => (a i : F)) := by
      simp_rw [read]
      exact (hcont l l).comp continuous_subtype_val
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    simp only [Units.val_inv_eq_inv_val]
    exact hc.inv₀ (fun i => (a i).ne_zero)
  intro g i j hj
  have hg : IsUnit (ρ g) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet g))
  have ht : ρ j.val = (if g ∈ H then ρ i.val else J * ((ρ i.val)⁻¹).transpose * J⁻¹) := by
    apply hg.mul_left_cancel
    calc
      ρ g * ρ j.val = ρ j.val * ρ g := by
        rw [ha, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
      _ = ρ (j.val * g) := by rw [hmul, ite_eq_left (hle j.property)]
      _ = ρ (g * i.val) := by rw [hj, inv_mul_cancel_right]
      _ = _ := hmul g i.val
  by_cases hgH : g ∈ H
  · rw [ite_eq_left hgH] at ht ⊢
    apply Units.ext
    change (a j : F) = (a i : F)
    rw [read, read, ht]
  · rw [ite_eq_right hgH] at ht ⊢
    have hJ : J * J⁻¹ = 1 := by
      have hh := hmul g 1
      rw [mul_one, ite_eq_right hgH, h1, Matrix.inv_eq_right_inv (one_mul 1),
        Matrix.transpose_one, mul_one] at hh
      apply hg.mul_left_cancel
      rw [mul_one]
      exact hh.symm
    have hinv : (ρ i.val)⁻¹ = ((a i)⁻¹ : Fˣ).val • (1 : Matrix (Fin n) (Fin n) F) := by
      apply Matrix.inv_eq_right_inv
      rw [ha, Matrix.smul_mul, one_mul, smul_smul, Units.mul_inv, one_smul]
    rw [hinv, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, hJ] at ht
    apply Units.ext
    change (a j : F) = ((a i)⁻¹ : Fˣ).val
    rw [read, ht]
    simp

end LocalChar
end

section
namespace LocalChar

theorem kills {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (H I : Subgroup Γ) [CompactSpace ↥I] (hn : ∀ (g : Γ) (i : I), g*i.val*g⁻¹ ∈ I)
    {F : Type} [NormedField F] (χ : I →* Fˣ) (hc : Continuous χ)
    (hconj : ∀ g ∈ H, ∀ i j : I, j.val = g*i.val*g⁻¹ → χ j = χ i)
    (i : I) (h : i.val ∈ closure (↑(Subgroup.closure
      {z : Γ | ∃ (g : H) (j : I), z = g.val*j.val*g.val⁻¹*j.val⁻¹}) : Set Γ)) :
    χ i = 1 := by
  have hle : Subgroup.closure
      {z : Γ | ∃ (g : H) (j : I), z = g.val*j.val*g.val⁻¹*j.val⁻¹} ≤
      χ.ker.map I.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,j,rfl⟩
    let u : I := ⟨g.val*j.val*g.val⁻¹, hn g.val j⟩
    have hu : χ u = χ j := hconj g.val g.property j u rfl
    refine Subgroup.mem_map.mpr ⟨u * j⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_mul, map_inv, hu, mul_inv_cancel]
  have hclosed : IsClosed (χ.ker : Set I) := isClosed_eq hc (continuous_const (y := (1 : Fˣ)))
  have hi : i ∈ closure (χ.ker : Set I) := by
    rw [closure_subtype]
    exact closure_mono (show _ ⊆ (χ.ker.map I.subtype : Set Γ) from hle) h
  rw [hclosed.closure_eq] at hi
  exact MonoidHom.mem_ker.mp hi

end LocalChar
end

section
namespace LocalChar

theorem descend {A B C : Type} [Group A] [Group B] [Group C]
    (f : A →* B) (hs : Function.Surjective f)
    (χ : A →* C) (h : ∀ a, f a = 1 → χ a = 1) :
    ∃ ψ : B →* C, ∀ a, ψ (f a) = χ a := by
  let t : {g : A →* C // f.ker ≤ g.ker} := ⟨χ, fun x hx => h x hx⟩
  obtain ⟨s, hh⟩ := hs.hasRightInverse
  refine ⟨f.liftOfRightInverse s hh t, ?_⟩
  intro a
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem cont {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [CompactSpace A] [T2Space B] {f : A → B} (hc : Continuous f) (hs : Function.Surjective f)
    {ψ : B → C} {χ : A → C} (hχ : Continuous χ) (h : ∀ a, ψ (f a) = χ a) :
    Continuous ψ := by
  apply (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
  rwa [show ψ ∘ f = χ from funext h]

theorem open_down {A B C : Type} [Group A] [Group B] [Group C] [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace A] [T2Space B]
    {f : A →* B} (hc : Continuous f) (hs : Function.Surjective f)
    {ψ : B →* C} {χ : A →* C} (hχ : IsOpen (χ.ker : Set A)) (h : ∀ a, ψ (f a) = χ a) :
    IsOpen (ψ.ker : Set B) := by
  have he : f ⁻¹' (ψ.ker : Set B) = (χ.ker : Set A) := by
    ext a
    change ψ (f a) = 1 ↔ χ a = 1
    rw [h]
  rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage]
  rwa [he]

theorem finite_image {A B : Type} [Group A] [Group B] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] (χ : A →* B) (ho : IsOpen (χ.ker : Set A)) :
    (Set.range χ).Finite := by
  apply IsLocallyConstant.range_finite
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro x
  have he : χ ⁻¹' {χ x} = (fun y => y / x) ⁻¹' (χ.ker : Set A) := by
    ext y
    change χ y = χ x ↔ χ (y / x) = 1
    rw [map_div, div_eq_one]
  rw [he]
  apply ho.preimage
  fun_prop

end LocalChar
end

theorem Conjectures.LanglandsBridges.ScalarInertiaUnitaryLevelCharacter : (by
  classical
  exact
    ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], (p ≠ l →
      ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E]
        [LocallyCompactSpace E] [CharP E p]
        (c : E ≃+* E) (v : Eˣ →* Multiplicative ℤ) (π : Eˣ),
        let bar : Eˣ →* Eˣ := Units.map c.toRingHom.toMonoidHom
        let split := ∀ x : E, c x = x
        let U := v.ker
        let ratio : Eˣ →* Eˣ := MonoidHom.id Eˣ / bar
        let T := if split then U else (MonoidHom.id Eˣ * bar).ker
        let proj := fun u : U => if split then u.val else ratio u.val
        (∀ x : Eˣ, (v x = 1 ↔ ‖(x : E)‖ = 1)) →
        Function.Involutive c → Continuous c → bar π = π →
        v π = Multiplicative.ofAdd (1 : ℤ) → (∀ x : Eˣ, v (bar x) = v x) →
        (∀ u : U, (¬split → bar u.val = u.val →
          ∃ w : U, w.val * bar w.val = u.val)) →
        ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
          (H I : Subgroup Γ) [CompactSpace ↥I] (σ : Γ),
          I ≤ H → (split ↔ H = ⊤) →
          (∀ g : Γ, g ∈ H ∨ g * σ⁻¹ ∈ H) →
          (∀ (g : Γ) (i : I), g * i.val * g⁻¹ ∈ I) →
          ∀ r : I →* U, Continuous r → Function.Surjective r →
            (∀ i : I, (r i = 1 →
              i.val ∈ closure (↑(Subgroup.closure {z : Γ |
                ∃ (g : H) (j : I), z = g.val * j.val * g.val⁻¹ * j.val⁻¹}) : Set Γ))) →
            (∀ i j : I, (j.val = σ * i.val * σ⁻¹ → (r j).val = bar (r i).val)) →
            ∀ (F : Type) [NormedField F] [NormedAlgebra (Padic l) F]
              [FiniteDimensional (Padic l) F] (ι : F →+* ℂ) (n : ℕ), 3 ≤ n →
              let M := Matrix (Fin n) (Fin n) F
              let J : M := Matrix.of fun i j =>
                if i.val + j.val + 1 = n then (-1 : F) ^ i.val else 0
              ∀ ρ : Γ → M, ρ 1 = 1 → (∀ g, (ρ g).det ≠ 0) →
                (∀ i j, Continuous (fun g => ρ g i j)) →
                (∀ g h, ρ (g*h) = ρ g *
                  (if g ∈ H then ρ h else J * ((ρ h)⁻¹).transpose * J⁻¹)) →
                (∀ i : I, ∃ a : Fˣ, ρ i.val = (a : F) • (1 : M)) →
                ∃! η : T →* ℂˣ,
                  (∀ (i : I) (a : Fˣ) (t : T),
                    (ρ i.val = (a : F) • (1 : M) → t.val = proj (r i) →
                      (η t : ℂ) = ι (a : F))) ∧
                  IsOpen (η.ker : Set T) ∧ (Set.range η).Finite ∧
                  (η = 1 ↔ ∀ i : I, ρ i.val = 1))) := by
  classical
  intro p l _ _ hne E _ _ _ _ c v π bar spl U ratio T proj hv hinv hc hπ hvπ hvb hnorm
    Γ _ _ _ H I _ σ hle hsp hcos hn r hr hs hker hσ
    F _ _ _ ι n hn3 M J ρ h1 hdet hcont hmul hscalar
  obtain ⟨q,hqc,hqs,hq⟩ := LocalChar.project p l hne E c v π hv hinv hc hπ hvπ hvb
  obtain ⟨χ,hχc,hχ,hconj⟩ := LocalChar.scalar H I hle n hn3 J ρ h1 hdet hcont hmul hscalar
  have hk (i : I) (hi : r i = 1) : χ i = 1 := by
    refine LocalChar.kills H I hn χ hχc ?_ i (hker i hi)
    intro g hg u w hw
    rw [hconj g u w hw, ite_eq_left hg]
  obtain ⟨ψ,hψ⟩ := LocalChar.descend r hs χ hk
  have hψc : Continuous ψ := LocalChar.cont hr hs hχc hψ
  have hop := LocalChar.level p l hne U ψ hψc (LocalChar.normpow p l hne F)
  have hqk (u : U) (hu : q u = 1) : ψ u = 1 := by
    have hp : proj u = 1 := (hq u).symm.trans (congrArg Subtype.val hu)
    by_cases h : spl
    · have he : u = 1 := by
        apply Subtype.ext
        change u.val = (1:Eˣ)
        simpa only [proj, ite_eq_left h] using hp
      rw [he,map_one]
    have hout : σ ∉ H := by
      intro hmem
      apply h
      apply hsp.mpr
      apply top_unique
      intro g _
      rcases hcos g with hg | hg
      · exact hg
      simpa using H.mul_mem hg hmem
    have he : bar u.val = u.val := by
      dsimp only [proj,ratio] at hp
      rw [ite_eq_right h, MonoidHom.div_apply, MonoidHom.id_apply, div_eq_one] at hp
      exact hp.symm
    obtain ⟨w, hw⟩ := hnorm u h he
    obtain ⟨i, hi⟩ := hs w
    let j : I := ⟨σ*i.val*σ⁻¹, hn σ i⟩
    have hj := hσ i j rfl
    have heq : u = r i * r j := Subtype.ext (by
      change u.val = (r i).val * (r j).val
      rw [hj, hi, hw])
    rw [heq, map_mul, hψ, hψ, hconj σ i j rfl, ite_eq_right hout, mul_inv_cancel]
  obtain ⟨φ,hφ⟩ := LocalChar.descend q hqs ψ hqk
  let _ : CompactSpace ↥U := hs.compactSpace hr
  let _ : CompactSpace ↥T := hqs.compactSpace hqc
  have hopen := LocalChar.open_down hqc hqs hop hφ
  let η : T →* ℂˣ := (Units.map ι.toMonoidHom).comp φ
  have hval (u : T) : (η u : ℂ) = ι (φ u : F) := rfl
  have hη (i : I) : (η (q (r i)) : ℂ) = ι (χ i : F) := by rw [hval, hφ, hψ]
  have hηker : (η.ker : Set T) = (φ.ker : Set T) := by
    ext u
    change η u = 1 ↔ φ u = 1
    rw [← Units.val_inj, hval, Units.val_one, ← map_one ι, ι.injective.eq_iff, ← Units.val_inj]
    rfl
  have hηopen : IsOpen (η.ker : Set T) := hηker.symm ▸ hopen
  let i₀ : Fin n := ⟨0, by omega⟩
  have hread (i : I) : ρ i.val i₀ i₀ = (χ i : F) := by
    rw [hχ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  refine ⟨η, ⟨?_, hηopen, LocalChar.finite_image η hηopen, ?_⟩, ?_⟩
  · intro i a t ha ht
    have ht' : t = q (r i) := Subtype.ext (ht.trans (hq _).symm)
    rw [ht', hη, ← hread, ha, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · constructor
    · intro he i
      have hi := hη i
      rw [he, MonoidHom.one_apply, Units.val_one, ← map_one ι] at hi
      rw [hχ, ← ι.injective hi, one_smul]
    · intro hi
      apply MonoidHom.ext
      intro u
      obtain ⟨w,rfl⟩ := hqs u
      obtain ⟨i,rfl⟩ := hs w
      apply Units.ext
      rw [hη, ← hread, hi i, Matrix.one_apply_eq, map_one, MonoidHom.one_apply, Units.val_one]
  · intro η' hη'
    apply MonoidHom.ext
    intro u
    obtain ⟨w,rfl⟩ := hqs u
    obtain ⟨i,rfl⟩ := hs w
    exact Units.ext ((hη'.1 i (χ i) _ (hχ i) (hq _)).trans (hη i).symm)

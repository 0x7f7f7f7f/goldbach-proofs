import Mathlib

theorem Conjectures.LanglandsBridges.DanusGlobalDegreeTwist : (by
  classical
  exact
    ∀ (G I X Y : Type) [Group G] [TopologicalSpace G] [Fintype I]
      (ord : I → X → G →* Multiplicative ℤ) (d : X → ℕ)
      (b : I → ℂˣ) (R : Subgroup G) (u : X → Y → G) (pair : I → Y → ℤ),
      let deg := fun i g => ∑ᶠ x, (d x : ℤ) * (ord i x g).toAdd
      (∀ i g, {x | ord i x g ≠ 1}.Finite) →
      (∀ i, Continuous (deg i)) →
      (∀ i, ∀ g ∈ R, deg i g = 0) →
      (∀ i x y z, (ord i z (u x y)).toAdd = if z = x then pair i y else 0) →
      ∃ χ : G →* ℂˣ, Continuous χ ∧ R ≤ χ.ker ∧
        (∀ K : Subgroup G, IsCompact (K : Set G) → K ≤ χ.ker) ∧
        (∀ g, χ g = ∏ i, b i ^ deg i g) ∧
        ∀ x y, χ (u x y) = ∏ i, (b i ^ d x) ^ pair i y) := by
  intro G I X Y _ _ _ ord d b R u pair deg hfin hcont hR hu
  have hdeg_mul : ∀ i g₁ g₂, deg i (g₁ * g₂) = deg i g₁ + deg i g₂ := by
    intro i g₁ g₂
    simp only [deg, map_mul, toAdd_mul, mul_add]
    have hsupp : ∀ g, (Function.support fun x => (d x : ℤ) * (ord i x g).toAdd).Finite :=
      fun g => (hfin i g).subset fun x hx h1 => hx (by simp [h1])
    exact finsum_add_distrib (hsupp g₁) (hsupp g₂)
  have hdeg_one : ∀ i, deg i 1 = 0 := fun i => by simp [deg]
  let degHom : I → G →* Multiplicative ℤ := fun i =>
    { toFun := fun g => Multiplicative.ofAdd (deg i g)
      map_one' := by simp [hdeg_one]
      map_mul' := fun g₁ g₂ => by simp [hdeg_mul] }
  have hdeg_zpow : ∀ i g (n : ℤ), deg i (g ^ n) = n * deg i g := by
    intro i g n
    have h := congrArg Multiplicative.toAdd (map_zpow (degHom i) g n)
    simpa [degHom, toAdd_zpow] using h
  let χ : G →* ℂˣ :=
    { toFun := fun g => ∏ i, b i ^ deg i g
      map_one' := by simp [hdeg_one]
      map_mul' := fun g₁ g₂ => by simp [hdeg_mul, zpow_add, Finset.prod_mul_distrib] }
  refine ⟨χ, ?_, ?_, ?_, fun g => rfl, ?_⟩
  · classical
    change Continuous fun g => ∏ i : I, b i ^ deg i g
    exact Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih => by
      have hterm : Continuous fun g => b i ^ deg i g :=
        (continuous_of_discreteTopology (f := fun k : ℤ => b i ^ k)).comp (hcont i)
      simp_rw [Finset.prod_insert hi]
      exact hterm.mul ih
  · intro g hg
    change χ g = 1
    simp [χ, hR _ g hg]
  · intro K hK g hg
    change χ g = 1
    apply Finset.prod_eq_one
    intro i _
    have hfin_im : (deg i '' (K : Set G)).Finite := (hK.image (hcont i)).finite_of_discrete
    have hdeg0 : deg i g = 0 := by
      by_contra hne
      have hinj : Function.Injective (fun n : ℤ => n * deg i g) :=
        fun m n h => mul_right_cancel₀ hne h
      have hsub : Set.range (fun n : ℤ => n * deg i g) ⊆ deg i '' (K : Set G) := by
        rintro _ ⟨n, rfl⟩
        exact ⟨g ^ n, K.zpow_mem hg n, hdeg_zpow i g n⟩
      exact Set.infinite_range_of_injective hinj (hfin_im.subset hsub)
    simp [hdeg0]
  · intro x y
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdeg_u : deg i (u x y) = (d x : ℤ) * pair i y := by
      simp only [deg, hu, mul_ite, mul_zero]
      rw [finsum_eq_single _ x (fun z hz => by simp [hz])]
      simp
    rw [hdeg_u, zpow_mul, zpow_natCast]

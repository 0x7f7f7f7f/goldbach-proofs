import Mathlib

theorem Conjectures.LanglandsBridges.CentralJetExtensionPlanes : (
by
  classical
  exact
    ∀ (k Y V H : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
      [FiniteDimensional k H] (m w : ℕ), 0 < w → 12*w < m →
      let I := Fin m
      let D := Fin 8 → k
      let A := I → D
      let P := A × A
      let ht : Fin 8 → ℕ := ![5,6,7,8,8,9,10,11]
      ∀ (u : Finset I) (site : I × Bool → Y) (coord : V → Fin 8 → Y → k)
        (ev : V →ₗ[k] P) (δ : P →ₗ[k] H),
        Function.Injective site →
        (∀ v : V, v ≠ 0 → ∃ i : Fin 8,
          Set.Finite {x : Y | coord v i x = 0} ∧
          Set.ncard {x : Y | coord v i x = 0} ≤ 2 * ht i * w) →
        (∀ v, (ev v).1 = 0 → ∀ i j, coord v i (site j) = 0) →
        LinearMap.ker δ = LinearMap.range ev →
        let encode := fun p : k × k => (![p.2,0,0,p.1,p.1,0,0,0] : D)
        let put := fun (T : I → D ≃ₗ[k] D) (x : ↥u → k × k) =>
          fun i : I => if h : i ∈ u then T i (encode (x ⟨i,h⟩)) else 0
        (∃ L : H →ₗ[k] A,
          (∀ z : A, L (δ (0,z)) = z) ∧
          (∀ (T : I → D ≃ₗ[k] D) (x : ↥u → k × k) (i : ↥u),
            let a := (T i.val).symm (L (δ (0, put T x)) i.val)
            (a 3, a 0) = x i)) ∧
        (∀ T : I → D ≃ₗ[k] D,
          ∃ f : (↥u → k × k) →ₗ[k] H,
            (∀ x, f x = δ (0, put T x)) ∧ Function.Injective f ∧
            Module.finrank k ↥(LinearMap.range f) = 2 * u.card ∧
            (u = Finset.univ → Module.finrank k ↥(LinearMap.range f) = 2*m))
) := by
  classical
  intro k Y V H hk hkac hkchar hVadd hVmod hHadd hHmod hHfd m w hw hm
    I D A P ht u site coord ev δ hsite hcoord hcond hker encode put
  have hht : ∀ i : Fin 8, ht i ≤ 11 := by
    intro i
    fin_cases i <;> simp [ht]
  have hzero : ∀ v : V, (ev v).1 = 0 → v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨i, hfin, hle⟩ := hcoord v hne
    let S : Set Y := {x : Y | coord v i x = 0}
    have hSsub : ((Finset.univ.image site : Finset Y) : Set Y) ⊆ S := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨j, -, rfl⟩ := hy
      exact hcond v hv i j
    have hcard_image : (Finset.univ.image site : Finset Y).card = 2 * m := by
      rw [Finset.card_image_of_injective _ hsite, Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool]
      change Fintype.card (Fin m) * 2 = 2 * m
      simp [mul_comm]
    have hle_image : (Finset.univ.image site : Finset Y).card ≤ hfin.toFinset.card := by
      apply Finset.card_le_card
      intro y hy
      rw [Set.Finite.mem_toFinset]
      exact hSsub (Finset.mem_coe.mpr hy)
    have hncard : Set.ncard S = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
    have h2m : 2 * m ≤ Set.ncard S := by
      calc 2 * m = (Finset.univ.image site : Finset Y).card := hcard_image.symm
        _ ≤ hfin.toFinset.card := hle_image
        _ = Set.ncard S := hncard.symm
    have h22 : Set.ncard S ≤ 22 * w := by
      nlinarith [hle, hht i, hw]
    omega
  let g : A →ₗ[k] P := LinearMap.inr k A A
  have hδg_ker : LinearMap.ker (δ.comp g) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hmem : (0, z) ∈ LinearMap.range ev := by
      rw [← hker]
      rw [LinearMap.mem_ker]
      exact hz
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hmem
    have hv1 : (ev v).1 = 0 := by rw [hv]
    have hv0 : v = 0 := hzero v hv1
    have hpair : ((0 : A), z) = (0 : P) := by
      calc ((0 : A), z) = ev v := hv.symm
        _ = ev (0 : V) := by rw [hv0]
        _ = 0 := map_zero ev
    have hz0 := congrArg Prod.snd hpair
    simpa using hz0
  have hδg_inj : Function.Injective (δ.comp g) := LinearMap.ker_eq_bot.mp hδg_ker
  obtain ⟨L, hL⟩ := (δ.comp g).exists_leftInverse_of_injective hδg_ker
  have hLz : ∀ z : A, L (δ (0, z)) = z := by
    intro z
    have h := LinearMap.congr_fun hL z
    exact h
  constructor
  · refine ⟨L, hLz, ?_⟩
    intro T x i
    dsimp only
    rw [hLz (put T x)]
    have hi : i.val ∈ u := i.property
    simp [put, hi, encode]
  · intro T
    have henc_add : ∀ p q : k × k, encode (p + q) = encode p + encode q := by
      intro p q
      funext j
      fin_cases j <;> simp [encode]
    have henc_smul : ∀ (c : k) (p : k × k), encode (c • p) = c • encode p := by
      intro c p
      funext j
      fin_cases j <;> simp [encode]
    have henc_inj : Function.Injective encode := by
      intro p q h
      have h0 := congrFun h 0
      have h3 := congrFun h 3
      simp [encode] at h0 h3
      exact Prod.ext h3 h0
    have hput_add : ∀ x y : ↥u → k × k, put T (x + y) = put T x + put T y := by
      intro x y
      funext i
      by_cases h : i ∈ u
      · simp [put, h, henc_add, map_add]
      · simp [put, h]
    have hput_smul : ∀ (c : k) (x : ↥u → k × k), put T (c • x) = c • put T x := by
      intro c x
      funext i
      by_cases h : i ∈ u
      · simp [put, h, henc_smul, map_smul]
      · simp [put, h]
    let putLin : (↥u → k × k) →ₗ[k] A :=
      { toFun := fun x => put T x
        map_add' := hput_add
        map_smul' := hput_smul }
    let f : (↥u → k × k) →ₗ[k] H := (δ.comp g).comp putLin
    have hput_inj : Function.Injective (put T) := by
      intro x y hxy
      funext i
      have hi : i.val ∈ u := i.property
      have h1 : put T x i.val = put T y i.val := congrFun hxy i.val
      simp [put, hi] at h1
      exact henc_inj h1
    have hf_inj : Function.Injective f := by
      have h := hδg_inj.comp hput_inj
      simpa [f, putLin] using h
    have hfr : Module.finrank k ↥(LinearMap.range f) = 2 * u.card := by
      rw [LinearMap.finrank_range_of_inj hf_inj]
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_prod, Module.finrank_self, mul_comm]
    refine ⟨f, ?_, hf_inj, hfr, ?_⟩
    · intro x
      rfl
    · intro hu
      rw [hfr, hu]
      change 2 * (Finset.univ : Finset (Fin m)).card = 2 * m
      simp

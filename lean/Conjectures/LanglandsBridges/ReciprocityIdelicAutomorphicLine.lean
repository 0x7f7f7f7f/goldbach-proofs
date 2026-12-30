import Mathlib

theorem Conjectures.LanglandsBridges.ReciprocityIdelicAutomorphicLine : (by
  classical
  exact
    ∀ (I : Type) (L : I → Type) [∀ i, CommGroup (L i)] [∀ i, TopologicalSpace (L i)]
      [∀ i, IsTopologicalGroup (L i)] (K : ∀ i, Subgroup (L i))
      (v : ∀ i, L i →* Multiplicative ℤ) (U : Set I) (α : I → ℂˣ),
      let A := RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite
      ∀ (P : Subgroup A) (χ : A →* ℂˣ),
      (∀ i, IsOpen (K i : Set (L i)) ∧ (v i).ker = K i) →
      IsLocallyConstant χ → (∀ x ∈ P, χ x = 1) →
      (∀ i ∈ U, ∀ g, χ (RestrictedProduct.mulSingle K i g) = α i ^ (v i g).toAdd) →
      ∃ V : Submodule ℂ (A → ℂ), Module.finrank ℂ V = 1 ∧
        ∃ ρ : Representation ℂ A V,
          (∀ a f x, (ρ a f).val x = f.val (x * a)) ∧
          (∀ f : V, IsLocallyConstant f.val ∧ ∀ p ∈ P, ∀ x, f.val (p*x) = f.val x) ∧
          (∀ f : V, f ≠ 0 → Submodule.span ℂ (Set.range (fun a => ρ a f)) = ⊤) ∧
          (∀ f : V, ∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → ρ a f = f) ∧
          (∀ i ∈ U, ∀ g, ∀ f, ρ (RestrictedProduct.mulSingle K i g) f =
            ((α i ^ (v i g).toAdd : ℂˣ) : ℂ) • f)) := by
  classical
  intro I L _ _ _ K v U α A P χ hk hl hp hu
  let e : A → ℂ := fun x => χ x
  have he : e ≠ 0 := fun h => (χ 1).ne_zero (congrFun h 1)
  let V := Submodule.span ℂ ({e} : Set (A → ℂ))
  have hd : Module.finrank ℂ V = 1 := finrank_span_singleton he
  let ρ : Representation ℂ A V :=
    { toFun := fun a => (χ a : ℂ) • (1 : Module.End ℂ V)
      map_one' := by simp
      map_mul' := by intros; simp [smul_smul, mul_comm] }
  have hρ (a : A) (f : V) : ρ a f = (χ a : ℂ) • f := rfl
  refine ⟨V, hd, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a f x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp f.property
    rw [hρ, Submodule.coe_smul_of_tower, ← hc]
    simp [e, mul_left_comm, mul_comm]
  · intro f
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp f.property
    rw [← hc]
    refine ⟨hl.comp (fun z => c * (z : ℂ)), ?_⟩
    intro p h x
    simp [e, hp p h]
  · intro f hf
    apply top_unique
    rw [← (finrank_eq_one_iff_of_ne_zero f hf).mp hd]
    apply Submodule.span_mono
    exact Set.singleton_subset_iff.mpr ⟨1, by simp⟩
  · intro f a ha hb
    suffices χ a = 1 by rw [hρ, this]; simp
    have hmem (i : I) : a i ∈ K i := by
      by_cases h : i ∈ U
      · exact ha i h
      rw [hb i h]
      exact (K i).one_mem
    let φ : (∀ i, K i) → A := RestrictedProduct.structureMap L (fun i => (K i : Set (L i))) Filter.cofinite
    let z : ∀ i, K i := fun i => ⟨a i, hmem i⟩
    let F : Finset I → ∀ i, K i := fun s i => if i ∈ s then z i else 1
    have hφ : Continuous φ := RestrictedProduct.isEmbedding_structureMap.continuous
    have ht : Filter.Tendsto F Filter.atTop (nhds z) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop ({i} : Finset I)] with s hs
      simp [F, show i ∈ s from hs (Finset.mem_singleton_self i)]
    have hv (i : I) : χ (RestrictedProduct.mulSingle K i (a i)) = 1 := by
      by_cases h : i ∈ U
      · have h1 : v i (a i) = 1 := MonoidHom.mem_ker.mp (by rw [(hk i).2]; exact hmem i)
        rw [hu i h, h1]
        simp
      rw [hb i h, RestrictedProduct.mulSingle_one, map_one]
    have hF (s : Finset I) : χ (φ (F s)) = 1 := by
      induction s using Finset.induction_on with
      | empty =>
        have h : φ (F ∅) = 1 := by
          ext i
          change ((F ∅ i : K i) : L i) = 1
          simp [F]
        rw [h, map_one]
      | @insert i s hi ih =>
        have h : φ (F (insert i s)) = RestrictedProduct.mulSingle K i (a i) * φ (F s) := by
          ext j
          change ((F (insert i s) j : K j) : L j) = RestrictedProduct.mulSingle K i (a i) j * ((F s j : K j) : L j)
          by_cases hij : j = i
          · subst j
            simp [F, z, hi]
          simp [F, hij, RestrictedProduct.mulSingle_eq_of_ne _ _ hij]
        rw [h, map_mul, hv, ih, one_mul]
    obtain ⟨s, hs⟩ := (ht.eventually ((hl.comp_continuous hφ).eventually_eq z)).exists
    exact hs.symm.trans (hF s)
  · intro i hi g f
    rw [hρ, hu i hi]



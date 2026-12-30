import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyCompactLevel : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I) (V : Type) [AddCommGroup V] [Module ℂ V],
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      ∀ (τ : Representation ℂ A V) (L : ∀ i, Subgroup (G i)),
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (Uᶜ).Finite →
      (∀ x : V, IsLocallyConstant (fun a => τ a x)) →
      (∀ M : Subgroup A, IsOpen (M : Set A) → IsCompact (M : Set A) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ a ∈ M, τ a x = x)) →
      (∀ i ∈ U, L i = K i) →
      (∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) →
      ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
        (∀ x, x ∈ E ↔ ∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
        (∀ x ∈ E, ∀ g : A, (∀ i ∈ U, g i ∈ K i) → (∀ i ∉ U, g i = 1) → τ g x = x) ∧
        ∀ (J : Type) (T : J → Module.End ℂ V) (c : J → ℂ),
          ∃ F : Finset J, ∀ x ∈ E, Iff (∀ j ∈ F, T j x = c j • x) (∀ j, T j x = c j • x)) := by
  classical
  intro I G _ _ _ _ K U V _ _ A τ L hK hU hlc hadm hLK hL
  let KS : ∀ i, Set (G i) := fun i => (K i : Set (G i))
  let M : Subgroup A :=
    { carrier := {a | ∀ i, a i ∈ L i}
      one_mem' := fun i => (L i).one_mem
      mul_mem' := fun ha hb i => (L i).mul_mem (ha i) (hb i)
      inv_mem' := fun ha i => (L i).inv_mem (ha i) }
  have hLc : ∀ i, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)) := fun i => by
    by_cases hi : i ∈ U
    · rw [hLK i hi]; exact hK i
    · exact hL i hi
  have hUc : Filter.cofinite ≤ Filter.principal U := Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr hU)
  have hMo : IsOpen (M : Set A) := by
    haveI : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
    haveI : IsTopologicalGroup A := inferInstanceAs (IsTopologicalGroup (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite))
    refine Subgroup.isOpen_of_mem_nhds M (g := 1) ?_
    have h1 : IsOpen {f : A | ∀ i, f.1 i ∈ KS i} := RestrictedProduct.isOpen_forall_mem fun i => (hK i).1
    have h2 : IsOpen (⋂ i ∈ (Uᶜ : Set I), (fun f : A => f i) ⁻¹' (L i : Set (G i))) :=
      hU.isOpen_biInter fun i _ => (hLc i).1.preimage (RestrictedProduct.continuous_eval i)
    refine Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨fun i => (K i).one_mem, Set.mem_iInter₂.mpr fun i _ => (L i).one_mem⟩) ?_
    rintro f ⟨hf1, hf2⟩ i
    by_cases hi : i ∈ U
    · rw [hLK i hi]; exact hf1 i
    · exact Set.mem_iInter₂.mp hf2 i hi
  have hMc : IsCompact (M : Set A) := by
    let P := RestrictedProduct G KS (Filter.principal U)
    let co : P → ∀ i, G i := fun f i => f i
    have hco : Topology.IsEmbedding co := RestrictedProduct.isEmbedding_coe_of_principal
    have h1 : IsCompact (Set.pi Set.univ fun i => (L i : Set (G i))) := isCompact_univ_pi fun i => (hLc i).2
    have h2 : IsCompact (co ⁻¹' (Set.pi Set.univ fun i => (L i : Set (G i)))) := by
      refine (hco.isInducing.isCompact_preimage_iff ?_).mpr h1
      intro f hf
      refine ⟨⟨f, Filter.mem_principal.mpr fun i hi => ?_⟩, rfl⟩
      have h3 : f i ∈ L i := hf i (Set.mem_univ i)
      rw [hLK i hi] at h3
      exact h3
    have h4 := h2.image (RestrictedProduct.continuous_inclusion (R := G) (A := KS) hUc)
    refine (congrArg IsCompact ?_).mp h4
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i (Set.mem_univ i)
    · intro ha
      refine ⟨⟨a.1, Filter.mem_principal.mpr fun i hi => ?_⟩, fun i _ => ha i, rfl⟩
      have h3 : a i ∈ L i := ha i
      rw [hLK i hi] at h3
      exact h3
  obtain ⟨E, hEfd, hE⟩ := hadm M hMo hMc
  have hfin : ∀ x : V, (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) →
      ∀ S : Finset I, ∀ a : A, (∀ i ∈ S, a i ∈ L i) → (∀ i ∉ S, a i = 1) → τ a x = x := by
    intro x hx S
    induction S using Finset.induction_on with
    | empty =>
      intro a _ h
      have : a = 1 := RestrictedProduct.ext _ _ fun i => h i (Finset.notMem_empty i)
      rw [this, map_one]; rfl
    | insert j S hj ih =>
      intro a h1 h2
      have h3 : τ ((RestrictedProduct.mulSingle K j (a j))⁻¹ * a) x = x := by
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          have : ((RestrictedProduct.mulSingle K j (a j))⁻¹ * a : A) i = a i := by
            change (RestrictedProduct.mulSingle K j (a j) i)⁻¹ * a i = a i
            rw [RestrictedProduct.mulSingle_eq_of_ne K _ hij, inv_one, one_mul]
          rw [this]; exact h1 i (Finset.mem_insert_of_mem hi)
        · change (RestrictedProduct.mulSingle K j (a j) i)⁻¹ * a i = 1
          by_cases hij : i = j
          · subst hij
            rw [RestrictedProduct.mulSingle_eq_same, inv_mul_cancel]
          · rw [RestrictedProduct.mulSingle_eq_of_ne K _ hij, inv_one, one_mul]
            exact h2 i fun h => (Finset.mem_insert.mp h).elim hij hi
      have h4 := hx j (a j) (h1 j (Finset.mem_insert_self j S))
      have h5 : a = RestrictedProduct.mulSingle K j (a j) * ((RestrictedProduct.mulSingle K j (a j))⁻¹ * a) :=
        (mul_inv_cancel_left _ _).symm
      rw [h5, map_mul]
      change τ _ (τ _ x) = x
      rw [h3, h4]
  have hall : ∀ x : V, (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) → ∀ a ∈ M, τ a x = x := by
    intro x hx a ha
    have haK : ∀ i ∈ U, a i ∈ K i := fun i hi => hLK i hi ▸ ha i
    let a0 : A := ⟨fun i => if i ∈ U then 1 else a i, Filter.mem_of_superset (Filter.mem_cofinite.mpr hU) fun i hi => by
      change (if i ∈ U then 1 else a i) ∈ K i
      rw [if_pos hi]; exact (K i).one_mem⟩
    let b : ∀ i, KS i := fun i => if h : i ∈ U then ⟨a i, haK i h⟩ else ⟨1, (K i).one_mem⟩
    let sm : (∀ i, KS i) → A := RestrictedProduct.structureMap G KS Filter.cofinite
    have hsm : Continuous sm := RestrictedProduct.isEmbedding_structureMap.continuous
    have hbL : ∀ i, (b i : G i) ∈ L i := fun i => by
      by_cases hi : i ∈ U
      · have : b i = ⟨a i, haK i hi⟩ := dif_pos hi
        rw [this]; exact ha i
      · have : b i = ⟨1, (K i).one_mem⟩ := dif_neg hi
        rw [this]; exact (L i).one_mem
    let ks : Finset I → ∀ i, KS i := fun S i => if i ∈ S then b i else ⟨1, (K i).one_mem⟩
    have hks : Filter.Tendsto ks Filter.atTop (nhds b) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ({i} : Finset I)] with S hS
      exact (if_pos (hS (Finset.mem_singleton_self i))).symm
    have ho : IsOpen {g : A | τ g x = τ (sm b) x} := (hlc x).isOpen_fiber _
    have hev := ((hsm.tendsto b).comp hks).eventually (ho.mem_nhds rfl)
    obtain ⟨S, hS⟩ := hev.exists
    have h1 : τ (sm (ks S)) x = x := by
      refine hfin x hx S _ (fun i hi => ?_) (fun i hi => ?_)
      · change ((ks S i : KS i) : G i) ∈ L i
        have : ks S i = b i := if_pos hi
        rw [this]; exact hbL i
      · change ((ks S i : KS i) : G i) = 1
        have : ks S i = ⟨1, (K i).one_mem⟩ := if_neg hi
        rw [this]
    have h2 : τ (sm b) x = x := by
      have h3 : τ (sm (ks S)) x = τ (sm b) x := hS
      rw [← h3, h1]
    have h4 : τ a0 x = x := by
      refine hfin x hx hU.toFinset _ (fun i hi => ?_) (fun i hi => ?_)
      · have : a0 i = a i := if_neg (hU.mem_toFinset.mp hi)
        rw [this]; exact ha i
      · exact if_pos (not_not.mp fun h => hi (hU.mem_toFinset.mpr h))
    have h5 : a = a0 * sm b := by
      refine RestrictedProduct.ext _ _ fun i => ?_
      change a i = a0 i * (b i : G i)
      by_cases hi : i ∈ U
      · have e1 : b i = ⟨a i, haK i hi⟩ := dif_pos hi
        have e2 : a0 i = 1 := if_pos hi
        rw [e1, e2, one_mul]
      · have e1 : b i = ⟨1, (K i).one_mem⟩ := dif_neg hi
        have e2 : a0 i = a i := if_neg hi
        rw [e1, e2, mul_one]
    rw [h5, map_mul]
    change τ _ (τ _ x) = x
    rw [h2, h4]
  refine ⟨E, hEfd, fun x => ⟨fun hx i k hk => (hE x).mp hx _ fun j => ?_, fun h => (hE x).mpr (hall x h)⟩,
    fun x hx g h1 h2 => (hE x).mp hx g fun i => ?_, fun J T c => ?_⟩
  · by_cases hij : j = i
    · subst hij
      rw [RestrictedProduct.mulSingle_eq_same]; exact hk
    · rw [RestrictedProduct.mulSingle_eq_of_ne K _ hij]; exact (L j).one_mem
  · by_cases hi : i ∈ U
    · rw [hLK i hi]; exact h1 i hi
    · rw [h2 i hi]; exact (L i).one_mem
  · let W : Finset J → Submodule ℂ E := fun F => ⨅ j ∈ F, LinearMap.ker ((T j - c j • LinearMap.id).comp E.subtype)
    have hW : ∀ F (x : E), x ∈ W F ↔ ∀ j ∈ F, T j x = c j • (x : V) := fun F x => by
      simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]
      refine forall₂_congr fun j _ => ?_
      change T j x - c j • (x : V) = 0 ↔ _
      exact sub_eq_zero
    let f : Finset J → ℕ := fun F => Module.finrank ℂ (W F)
    refine ⟨Function.argmin f, fun x hx => ⟨fun h j => ?_, fun h j _ => h j⟩⟩
    have h1 : W (insert j (Function.argmin f)) ≤ W (Function.argmin f) := fun y hy =>
      (hW _ y).mpr fun i hi => (hW _ y).mp hy i (Finset.mem_insert_of_mem hi)
    have h2 := Submodule.eq_of_le_of_finrank_le h1 (Function.argmin_le f _)
    have h3 : (⟨x, hx⟩ : E) ∈ W (Function.argmin f) := (hW _ _).mpr h
    rw [← h2] at h3
    exact (hW _ _).mp h3 j (Finset.mem_insert_self _ _)

import Mathlib

theorem Conjectures.LanglandsBridges.V215Part6MonodromyAffineAnnihilator : (by
  classical
  exact
    ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ Γ V),
      let stable := fun U : Submodule ℂ V => ∀ g : Γ, ∀ v ∈ U, ρ g v ∈ U
      ((¬ ∃ U W : Submodule ℂ V, U < W ∧ stable U ∧ stable W ∧
        ∀ g : Γ, ∀ v ∈ W, ρ g v - v ∈ U) ↔
       (∃ (s : Finset Γ) (a : Γ → ℂ),
          s.card ≤ (Module.finrank ℂ V)^2 + 1 ∧
          ∑ g ∈ s, a g = 1 ∧ ∑ g ∈ s, a g • ρ g = 0))) := by
  classical
  intro Γ V _ _ _ _ ρ stable
  constructor
  · intro hno
    let J : Submodule ℂ (Module.End ℂ V) := Submodule.span ℂ (Set.range fun g => ρ g - 1)
    have hgJ : ∀ g, ρ g - 1 ∈ J := fun g => Submodule.subset_span ⟨g, rfl⟩
    have hJl : ∀ g, ∀ x ∈ J, (ρ g - 1) * x ∈ J := by
      intro g x hx
      have h : J ≤ J.comap (LinearMap.mulLeft ℂ (ρ g - 1)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨h, rfl⟩
        change (ρ g - 1) * (ρ h - 1) ∈ J
        have e : (ρ g - 1) * (ρ h - 1) = (ρ (g * h) - 1) - (ρ g - 1) - (ρ h - 1) := by
          rw [map_mul]
          noncomm_ring
        rw [e]
        exact J.sub_mem (J.sub_mem (hgJ _) (hgJ _)) (hgJ _)
      exact h hx
    have hJJ : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J := by
      intro x hx y hy
      have h : J ≤ J.comap (LinearMap.mulRight ℂ y) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨h, rfl⟩
        exact hJl h y hy
      exact h hx
    have hfix : ∀ w : V, ∃ j ∈ J, j w = w := by
      intro w
      by_contra hcon
      let U : Submodule ℂ V := J.map (LinearMap.applyₗ w)
      have hU : ∀ g, ∀ v ∈ U, ρ g v - v ∈ U := by
        rintro g _ ⟨j, hj, rfl⟩
        exact ⟨(ρ g - 1) * j, hJl g j hj, rfl⟩
      have hw : ∀ g, ρ g w - w ∈ U := fun g => ⟨ρ g - 1, hgJ g, rfl⟩
      have hW : ∀ g, ∀ v ∈ (Submodule.span ℂ {w} ⊔ U), ρ g v - v ∈ U := by
        intro g v hv
        obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have e : ρ g (r • w + u) - (r • w + u) = r • (ρ g w - w) + (ρ g u - u) := by
          rw [map_add, map_smul, smul_sub]
          abel
        rw [e]
        exact U.add_mem (U.smul_mem _ (hw g)) (hU g u hu)
      refine hno ⟨U, Submodule.span ℂ {w} ⊔ U, ?_, ?_, ?_, hW⟩
      · refine lt_of_le_of_ne le_sup_right fun h => hcon ?_
        have h1 : w ∈ U := by
          rw [h]
          exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self w)
        exact h1
      · intro g v hv
        have := U.add_mem (hU g v hv) hv
        rwa [sub_add_cancel] at this
      · intro g v hv
        have := (Submodule.span ℂ {w} ⊔ U).add_mem (Submodule.mem_sup_right (hW g v hv)) hv
        rwa [sub_add_cancel] at this
    have h1J : (1 : Module.End ℂ V) ∈ J := by
      obtain ⟨_, ⟨T, hT, rfl⟩, hmax⟩ := (wellFounded_gt (α := Submodule ℂ V)).has_min
        {K | ∃ T : Module.End ℂ V, 1 - T ∈ J ∧ LinearMap.ker T = K} ⟨_, 1, by rw [sub_self]; exact J.zero_mem, rfl⟩
      by_cases h0 : T = 0
      · rw [h0, sub_zero] at hT
        exact hT
      · exfalso
        obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
          by_contra hcon
          exact h0 (LinearMap.ext fun v => not_not.1 fun h => hcon ⟨v, h⟩)
        obtain ⟨j, hj, hjv⟩ := hfix (T v)
        refine hmax (LinearMap.ker ((1 - j) * T)) ⟨(1 - j) * T, ?_, rfl⟩ ?_
        · have e : 1 - (1 - j) * T = (1 - T) + j - j * (1 - T) := by noncomm_ring
          rw [e]
          exact J.sub_mem (J.add_mem hT hj) (hJJ _ hj _ hT)
        · refine lt_of_le_of_ne (fun x hx => ?_) fun h => hv ?_
          · change (1 - j) (T x) = 0
            rw [LinearMap.mem_ker.1 hx, map_zero]
          · have h2 : v ∈ LinearMap.ker ((1 - j) * T) := by
              change T v - j (T v) = 0
              rw [hjv, sub_self]
            rw [← h] at h2
            exact h2
    have h0 : (0 : Module.End ℂ V) ∈ affineSpan ℂ (Set.range ρ) := by
      have h1 : (1 : Module.End ℂ V) ∈ affineSpan ℂ (Set.range ρ) := subset_affineSpan ℂ _ ⟨1, map_one ρ⟩
      have h2 : J ≤ (affineSpan ℂ (Set.range ρ)).direction := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, rfl⟩
        exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℂ _ ⟨g, rfl⟩) h1
      have h3 := AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ (h2 h1J)) h1
      rw [vadd_eq_add, neg_add_cancel] at h3
      exact h3
    obtain ⟨t, hts, hspan, hind⟩ := exists_affineIndependent ℂ (Module.End ℂ V) (Set.range ρ)
    haveI : Finite t := finite_of_fin_dim_affineIndependent ℂ hind
    letI : Fintype t := Fintype.ofFinite t
    choose g hg using fun x : t => hts x.2
    have hginj : Function.Injective g := fun x y h => Subtype.ext (by rw [← hg, ← hg, h])
    rw [← hspan, ← Subtype.range_coe (s := t)] at h0
    obtain ⟨w, hw, hw0⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h0
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hw0
    refine ⟨Finset.univ.image g, Function.extend g w 0, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      have h1 := hind.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℂ (Set.range ((↑) : t → Module.End ℂ V)))
      have h3 : Module.finrank ℂ (Module.End ℂ V) = (Module.finrank ℂ V)^2 := by
        rw [Module.finrank_linearMap, pow_two]
      exact le_trans (le_of_eq (Fintype.card_congr (Equiv.refl _))) (h1.trans (Nat.succ_le_succ (h2.trans h3.le)))
    · rw [Finset.sum_image fun x _ y _ h => hginj h, ← hw]
      exact Finset.sum_congr rfl fun x _ => hginj.extend_apply _ _ _
    · rw [Finset.sum_image fun x _ y _ h => hginj h, hw0]
      exact Finset.sum_congr rfl fun x _ => by rw [hginj.extend_apply, hg]
  · rintro ⟨s, a, _, ha1, ha0⟩ ⟨U, W, hUW, _, _, htr⟩
    refine hUW.not_ge fun v hv => ?_
    have h1 : v = -∑ g ∈ s, a g • (ρ g v - v) := by
      have h2 : (∑ g ∈ s, a g • ρ g) v = 0 := by rw [ha0]; rfl
      rw [LinearMap.sum_apply] at h2
      have h3 : ∑ g ∈ s, a g • (ρ g v - v) = (∑ g ∈ s, (a g • ρ g) v) - (∑ g ∈ s, a g) • v := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun g _ => smul_sub _ _ _
      rw [h3, h2, ha1, one_smul, zero_sub, neg_neg]
    rw [h1]
    exact U.neg_mem (U.sum_mem fun g _ => U.smul_mem _ (htr g v hv))

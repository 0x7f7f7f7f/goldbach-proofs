import Mathlib

theorem Conjectures.LanglandsBridges.DanusHalfSiteJetTransversality : (by
  classical
  exact
    ∀ (k W : Type) [Field k] [AddCommGroup W] [Module k W]
      [FiniteDimensional k W] (d e : ℕ) (J : W →ₗ[k] (Fin d → k × k)),
      Module.finrank k (LinearMap.ker J) + e ≤ Module.finrank k W →
      ∃ U : Submodule k W, Module.finrank k U = e ∧
        ∀ l : U →ₗ[k] k, ∃ c : Fin d → k × k, ∀ x : U,
          l x = ∑ i, ((c i).1 * (J x.val i).1 + (c i).2 * (J x.val i).2)) := by
  intro k W _ _ _ _ d e J h
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker J)
  have hr := Submodule.finrank_add_eq_of_isCompl hC
  have he : e ≤ Module.finrank k C := by omega
  obtain ⟨b, hb⟩ : ∃ b : Fin e → C, LinearIndependent k b :=
    ⟨fun i => Module.finBasis k C (Fin.castLE he i),
      (Module.finBasis k C).linearIndependent.comp _ (Fin.castLE_injective he)⟩
  have hb' : LinearIndependent k (fun i => (b i : W)) := hb.map' C.subtype (Submodule.ker_subtype C)
  have hUC : Submodule.span k (Set.range fun i => (b i : W)) ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b i).2
  refine ⟨Submodule.span k (Set.range fun i => (b i : W)), ?_, ?_⟩
  · rw [finrank_span_eq_card hb', Fintype.card_fin]
  · intro l
    obtain ⟨j, hj⟩ : ∃ j : ↥(Submodule.span k (Set.range fun i => (b i : W))) →ₗ[k] (Fin d → k × k), ∀ x, j x = J x.val :=
      ⟨J.comp (Submodule.subtype _), fun x => rfl⟩
    have hinj : LinearMap.ker j = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have h1 : x.val ∈ LinearMap.ker J := by rw [LinearMap.mem_ker, ← hj, hx]
      have h2 : x.val ∈ LinearMap.ker J ⊓ C := ⟨h1, hUC x.2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
      exact Subtype.ext h2
    obtain ⟨s, hs⟩ := j.exists_leftInverse_of_injective hinj
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin d → k × k) →ₗ[k] k, ∀ y, φ y = l (s y) := ⟨l.comp s, fun y => rfl⟩
    refine ⟨fun i => (φ (Pi.single i (1,0)), φ (Pi.single i (0,1))), fun x => ?_⟩
    have h3 : l x = φ (j x) := by
      rw [hφ]
      exact congrArg l (LinearMap.congr_fun hs x).symm
    have h4 : ∀ y : Fin d → k × k, φ y = ∑ i, (φ (Pi.single i (1,0)) * (y i).1 + φ (Pi.single i (0,1)) * (y i).2) := by
      intro y
      have h5 : y = ∑ i, ((y i).1 • (Pi.single i (1,0) : Fin d → k × k) + (y i).2 • (Pi.single i (0,1) : Fin d → k × k)) := by
        conv_lhs => rw [← Finset.univ_sum_single y]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
        congr 1
        ext <;> simp
      conv_lhs => rw [h5]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (y i).2]
    rw [h3, h4, hj]

import Mathlib

theorem Conjectures.LanglandsBridges.DanusConstantTermExtension : (by
  classical
  exact
    ∀ (E Q X : Type) [Group E] [Group Q] [MeasurableSpace X]
      (p : E →* Q) (R J : Subgroup E) (h : ↥p.ker → ℂ) (f : E → ℂ)
      (μ : MeasureTheory.Measure X) (u : X → ↥p.ker),
      (∀ r : ↥R, ∀ x : ↥p.ker, ∀ j : ↥J, f (r.val*x.val*j.val) = h x) →
      (∀ x, f x ≠ 0 → ∃ r : ↥R, ∃ y : ↥p.ker, ∃ j : ↥J, x = r.val*y.val*j.val) →
      (∀ r : ↥R, ∃ (v : X → ↥p.ker) (e : X ≃ᵐ X)
        (ν : MeasureTheory.Measure X) (c : ENNReal),
        c ≠ 0 ∧ c ≠ ⊤ ∧ MeasureTheory.Measure.map e μ = c • ν ∧
        (∀ t, (v (e t)).val = r.val⁻¹ * (u t).val * r.val) ∧
        ∀ y, MeasureTheory.Integrable (fun t => h (v t * y)) ν ∧
          (∫ t, h (v t * y) ∂ν) = 0) →
      ∀ x : E, MeasureTheory.Integrable (fun t => f ((u t).val*x)) μ ∧
        (∫ t, f ((u t).val*x) ∂μ) = 0) := by
  intro E Q X _ _ _ p R J h f μ u hf hsupp hR x
  by_cases hx : ∃ r : ↥R, ∃ y : ↥p.ker, ∃ j : ↥J, x = r.val * y.val * j.val
  · obtain ⟨r, y, j, rfl⟩ := hx
    obtain ⟨v, e, ν, c, hc0, hcT, hmap, hv, hν⟩ := hR r
    obtain ⟨hI, h0⟩ := hν y
    have e1 : (fun t => f ((u t).val * (r.val * y.val * j.val))) = fun t => h (v (e t) * y) := by
      funext t
      rw [← hf r (v (e t) * y) j, Subgroup.coe_mul, hv]
      congr 1; group
    rw [e1]
    have hI' : MeasureTheory.Integrable (fun t => h (v t * y)) (μ.map e) := by
      rw [hmap]; exact hI.smul_measure hcT
    refine ⟨(e.measurableEmbedding.integrable_map_iff).1 hI', ?_⟩
    rw [← MeasureTheory.integral_map_equiv e (fun t => h (v t * y)), hmap,
      MeasureTheory.integral_smul_measure, h0, smul_zero]
  · have e1 : (fun t => f ((u t).val * x)) = fun _ => 0 := by
      funext t
      by_contra hne
      obtain ⟨r, y, j, hy⟩ := hsupp _ hne
      let k : ↥p.ker := ⟨r.val⁻¹ * (u t).val * r.val, by
        have := (u t).2
        rw [MonoidHom.mem_ker] at this ⊢
        simp [this]⟩
      refine hx ⟨r, k⁻¹ * y, j, ?_⟩
      have : x = (u t).val⁻¹ * ((u t).val * x) := by group
      rw [this, hy]
      simp only [k, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [e1]; simp

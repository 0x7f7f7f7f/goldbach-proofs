import Mathlib

theorem Conjectures.LanglandsBridges.V224Part3GluingDiagonalCokernel : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] [Nonempty I] (s : I → Rˣ)
      (a : (I → R) →ₗ[R] R × R),
      (∀ v, a v = (∑ i, v i, -∑ i, (s i : R) * v i)) →
      let J := Ideal.span {x : R | ∃ i j, x = (s i : R) - s j}
      ∃ e : ((R × R) ⧸ LinearMap.range a) ≃ₗ[R] R ⧸ J,
        ∀ u v : R, ∀ i, e ((LinearMap.range a).mkQ (u,v)) =
          Ideal.Quotient.mk J (v + (s i : R) * u)) := by
  classical
  intro R I _ _ hI s a ha J
  obtain ⟨i₀⟩ := hI
  let f : (R × R) →ₗ[R] R ⧸ J :=
    J.mkQ.comp (LinearMap.snd R R R + (s i₀ : R) • LinearMap.fst R R R)
  have hf_apply : ∀ p : R × R, f p = Ideal.Quotient.mk J (p.2 + (s i₀ : R) * p.1) := by
    intro p
    rfl
  have hsingle : ∀ (i : I) (r : R), a (Pi.single i r) = (r, -((s i : R) * r)) := by
    intro i r
    rw [ha]
    ext
    · simp [Pi.single_apply]
    · simp [Pi.single_apply]
  have hpair_mem : ∀ x ∈ J, (0, x) ∈ LinearMap.range a := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, rfl⟩
      refine ⟨Pi.single j (1 : R) - Pi.single i (1 : R), ?_⟩
      rw [map_sub, hsingle, hsingle]
      ext <;> simp [sub_eq_add_neg, add_comm]
    · exact ⟨0, by rw [map_zero]; rfl⟩
    · rintro y z _ _ ⟨wy, hwy⟩ ⟨wz, hwz⟩
      refine ⟨wy + wz, ?_⟩
      rw [map_add, hwy, hwz]
      ext <;> simp
    · rintro r y _ ⟨wy, hwy⟩
      refine ⟨r • wy, ?_⟩
      rw [map_smul, hwy]
      ext <;> simp
  have hker : LinearMap.ker f = LinearMap.range a := by
    ext ⟨u, v⟩
    constructor
    · intro h
      have hmem : v + (s i₀ : R) * u ∈ J := by
        rw [LinearMap.mem_ker, hf_apply] at h
        exact Ideal.Quotient.eq_zero_iff_mem.mp h
      obtain ⟨w, hw⟩ := hpair_mem _ hmem
      refine ⟨Pi.single i₀ u + w, ?_⟩
      rw [map_add, hsingle, hw]
      ext <;> simp
    · rintro ⟨w, hw⟩
      rw [LinearMap.mem_ker, ← hw, ha, hf_apply]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hrewrite :
          -∑ i, (s i : R) * w i + (s i₀ : R) * ∑ i, w i =
            ∑ i, ((s i₀ : R) - s i) * w i := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        congr 1 with i
        ring
      rw [hrewrite]
      refine Submodule.sum_mem J fun i _ => ?_
      exact J.mul_mem_right (w i) (Ideal.subset_span ⟨i₀, i, rfl⟩)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨(0, r), ?_⟩
    simp [hf_apply]
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj), ?_⟩
  intro u v i
  have hval :
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj))
        ((LinearMap.range a).mkQ (u, v)) = f (u, v) := rfl
  rw [hval, hf_apply]
  apply Ideal.Quotient.eq.mpr
  have hsub : v + (s i₀ : R) * u - (v + (s i : R) * u) = ((s i₀ : R) - s i) * u := by ring
  rw [hsub]
  exact J.mul_mem_right u (Ideal.subset_span ⟨i₀, i, rfl⟩)

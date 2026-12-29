import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common

noncomputable section
open scoped Classical Matrix
open MvPowerSeries
namespace EMF

variable {K σ : Type} [Field K]

section

variable [Fintype σ]

/-- Assign each nonconstant monomial to one of its variables. This gives a
decomposition with prescribed linear part, including over fields of positive
characteristic. -/
theorem split_coords (p : MvPowerSeries σ K) (hz : constantCoeff p = 0) :
    ∃ g : σ → MvPowerSeries σ K, p = ∑ i, g i * X i ∧
      ∀ i, constantCoeff (g i) = coeff (Finsupp.single i 1) p := by
  let idx (d : σ →₀ ℕ) (hd : d ≠ 0) := (Finsupp.ne_iff.mp hd).choose
  have hidx (d : σ →₀ ℕ) (hd : d ≠ 0) : d (idx d hd) ≠ 0 :=
    (Finsupp.ne_iff.mp hd).choose_spec
  let part (i : σ) : MvPowerSeries σ K :=
    fun d => if hd : d ≠ 0 then if idx d hd = i then coeff d p else 0 else 0
  have hpart (d : σ →₀ ℕ) (i : σ) : coeff d (part i) =
      if hd : d ≠ 0 then if idx d hd = i then coeff d p else 0 else 0 := rfl
  have hs : p = ∑ i, part i := by
    apply MvPowerSeries.ext
    intro d
    rw [map_sum]
    simp only [hpart]
    by_cases hd : d = 0
    · subst d
      simp [hz]
    · simp [hd]
  have hdiv (i : σ) : X i ∣ part i := by
    rw [X_dvd_iff]
    intro d hd
    rw [hpart]
    split
    · rename_i hh
      apply ite_eq_right
      intro he
      exact hidx d hh (by rw [he, hd])
    · rfl
  choose g hg using hdiv
  refine ⟨g, ?_, ?_⟩
  · simpa only [hg, X_mul] using hs
  · intro i
    have hn : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have he : idx (Finsupp.single i 1) hn = i := by
      by_contra hne
      exact hidx _ hn (by rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)])
    have hc : coeff (Finsupp.single i 1) (part i) = coeff (Finsupp.single i 1) p := by
      rw [hpart, dite_eq_left hn, ite_eq_left he]
    rw [hg i, X_def, coeff_monomial_mul, ite_eq_left le_rfl, tsub_self, one_mul,
      coeff_zero_eq_constantCoeff_apply] at hc
    exact hc

private theorem mem_var_span {p : MvPowerSeries σ K} (hz : constantCoeff p = 0) :
    p ∈ Ideal.span (Set.range X) := by
  obtain ⟨g, hg, _⟩ := split_coords p hz
  rw [hg]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The series form an invertible matrix times the variables. Testing its
determinant on the constant coefficient matrix suffices. -/
private theorem span_coords (f : σ → MvPowerSeries σ K)
    (hz : ∀ i, constantCoeff (f i) = 0)
    (hinj : Function.Injective (fun v : σ → K =>
      fun i => ∑ j, coeff (Finsupp.single j 1) (f i) * v j)) :
    Ideal.span (Set.range f) = Ideal.span (Set.range X) := by
  choose g hg hc using fun i => split_coords (f i) (hz i)
  let A : Matrix σ σ (MvPowerSeries σ K) := Matrix.of g
  have hf : f = A *ᵥ X := funext hg
  have hd : IsUnit A.det := by
    have he : constantCoeff.mapMatrix A =
        Matrix.of (fun i j => coeff (Finsupp.single j 1) (f i)) := by
      apply Matrix.ext
      exact hc
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, he]
    exact hinj
  have hinv : X = A⁻¹ *ᵥ f := by
    rw [hf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hd, Matrix.one_mulVec]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_var_span (hz i)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have he : (X i : MvPowerSeries σ K) = ∑ j, A⁻¹ i j * f j := congrFun hinv i
    rw [he]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Choose a maximal kernel of a surjective endomorphism. Composing with
another surjection cannot enlarge it. -/
private theorem surj_endo_inj {R : Type} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  let S := {I : Ideal R | ∃ g : R →+* R, Function.Surjective g ∧ RingHom.ker g = I}
  obtain ⟨_, ⟨g, hg, rfl⟩, hm⟩ := wellFounded_gt.has_min S ⟨_, f, hf, rfl⟩
  have hle : RingHom.ker g ≤ RingHom.ker (f.comp g) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have he : RingHom.ker (f.comp g) = RingHom.ker g :=
    (eq_of_le_of_not_lt hle (hm _ ⟨f.comp g, hf.comp hg, rfl⟩)).symm
  intro x y h
  obtain ⟨u, rfl⟩ := hg x
  obtain ⟨v, rfl⟩ := hg y
  have hu : u - v ∈ RingHom.ker (f.comp g) := by
    rw [RingHom.mem_ker, map_sub, RingHom.comp_apply, RingHom.comp_apply, h, sub_self]
  rwa [he, RingHom.mem_ker, map_sub, sub_eq_zero] at hu

/-- The variable ideal is fixed, so lifting constants from the residue
ring and completeness give surjectivity. -/
private theorem coord_surj (F : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K)
    (hm : Ideal.map F.toRingHom (Ideal.span (Set.range X)) = Ideal.span (Set.range X)) :
    Function.Surjective F := by
  let I : Ideal (MvPowerSeries σ K) := Ideal.span (Set.range X)
  have hHaus : IsHausdorff (I.map F.toRingHom) (MvPowerSeries σ K) := by
    rw [show I.map F.toRingHom = I from hm]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := I) F.toRingHom
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨C (constantCoeff p), ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, show I.map F.toRingHom = I from hm]
  have hC : F.toRingHom (C (constantCoeff p)) = C (constantCoeff p) := F.commutes _
  rw [hC]
  exact mem_var_span (by simp)

theorem inverse_coords_subst (f : σ → MvPowerSeries σ K)
    (hz : ∀ i, constantCoeff (f i) = 0)
    (hinj : Function.Injective (fun v : σ → K =>
      fun i => ∑ j, coeff (Finsupp.single j 1) (f i) * v j)) :
    ∃ φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K, ∀ p, φ p = subst f p := by
  have hs := hasSubst_of_constantCoeff_zero hz
  let F := substAlgHom (R := K) hs
  have hm : Ideal.map F.toRingHom (Ideal.span (Set.range X)) = Ideal.span (Set.range X) := by
    have he : F.toRingHom ∘ X = f := funext (substAlgHom_X hs)
    rw [Ideal.map_span, ← Set.range_comp, he, span_coords f hz hinj]
  have hsur := coord_surj F hm
  refine ⟨AlgEquiv.ofBijective F ⟨surj_endo_inj F.toRingHom hsur, hsur⟩, ?_⟩
  exact substAlgHom_apply hs

theorem inverse_coords (f : σ → MvPowerSeries σ K)
    (hz : ∀ i, constantCoeff (f i) = 0)
    (hinj : Function.Injective (fun v : σ → K =>
      fun i => ∑ j, coeff (Finsupp.single j 1) (f i) * v j)) :
    ∃ φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K, ∀ i, φ (X i) = f i := by
  obtain ⟨φ, hφ⟩ := inverse_coords_subst f hz hinj
  exact ⟨φ, fun i => (hφ _).trans (subst_X (hasSubst_of_constantCoeff_zero hz) i)⟩

theorem inverse_coords_comm (f : σ → MvPowerSeries σ K)
    (hz : ∀ i, constantCoeff (f i) = 0)
    (hinj : Function.Injective (fun v : σ → K =>
      fun i => ∑ j, coeff (Finsupp.single j 1) (f i) * v j)) :
    ∃ φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K, (∀ i, φ (X i) = f i) ∧
      ∀ x : MvPowerSeries σ K, constantCoeff x = 0 → ∀ l : PowerSeries K,
        φ (PowerSeries.subst x l) = PowerSeries.subst (φ x) l := by
  obtain ⟨φ, hφ⟩ := inverse_coords_subst f hz hinj
  have hs := hasSubst_of_constantCoeff_zero hz
  refine ⟨φ, fun i => (hφ _).trans (subst_X hs i), ?_⟩
  intro x hx l
  rw [hφ, hφ]
  exact subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hx).const hs l

end

variable {τ : Type}

/-- Subtracting the constant coefficient of the image produces a nonunit in
the target, so the original difference must also be a nonunit. -/
theorem series_hom_constantCoeff (F : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (p : MvPowerSeries σ K) : constantCoeff (F p) = constantCoeff p := by
  by_contra he
  have hu : IsUnit (p - C (constantCoeff (F p))) := by
    rw [isUnit_iff_constantCoeff, map_sub, constantCoeff_C]
    exact (sub_ne_zero.mpr (Ne.symm he)).isUnit
  have hm := isUnit_iff_constantCoeff.mp (hu.map F)
  have hc : F (C (constantCoeff (F p))) = C (constantCoeff (F p)) := F.commutes _
  rw [map_sub, hc, map_sub, constantCoeff_C, sub_self] at hm
  exact not_isUnit_zero hm

theorem equiv_constantCoeff (φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries τ K)
    (p : MvPowerSeries σ K) : constantCoeff (φ p) = constantCoeff p :=
  series_hom_constantCoeff φ.toAlgHom p

variable [Fintype σ] [Fintype τ]

/-- Agreement on the variables implies agreement modulo each power of the
variable ideal. Separatedness then gives equality of algebra homomorphisms. -/
theorem series_hom_ext (F G : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (hX : ∀ i, F (X i) = G (X i)) : F = G := by
  let I : Ideal (MvPowerSeries τ K) := Ideal.span (Set.range X)
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' I
  intro n p
  rw [Ideal.Quotient.eq]
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, hg, _⟩ := split_coords (p - C (constantCoeff p)) (by simp)
    have hc : F (C (constantCoeff p)) = G (C (constantCoeff p)) :=
      (F.commutes _).trans (G.commutes _).symm
    have he : F p - G p = F (p - C (constantCoeff p)) - G (p - C (constantCoeff p)) := by
      rw [map_sub, map_sub, hc, sub_sub_sub_cancel_right]
    rw [he, hg, map_sum, map_sum, ← Finset.sum_sub_distrib, pow_succ]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul, map_mul, hX, ← sub_mul]
    have hmem : G (X i) ∈ I := mem_var_span (by rw [series_hom_constantCoeff, constantCoeff_X])
    exact Ideal.mul_mem_mul (ih (g i)) hmem

theorem series_hom_eq_subst (F : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (p : MvPowerSeries σ K) : F p = subst (fun i => F (X i)) p := by
  have hs : HasSubst (fun i => F (X i)) :=
    hasSubst_of_constantCoeff_zero (by intro i; rw [series_hom_constantCoeff, constantCoeff_X])
  have he : F = substAlgHom (R := K) hs :=
    series_hom_ext _ _ (fun i => (substAlgHom_X hs i).symm)
  exact (DFunLike.congr_fun he p).trans (substAlgHom_apply hs p)

theorem equiv_powerSeries_subst (φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries τ K)
    {x : MvPowerSeries σ K} (hx : constantCoeff x = 0) (l : PowerSeries K) :
    φ (PowerSeries.subst x l) = PowerSeries.subst (φ x) l := by
  have hs : HasSubst (fun i => φ (X i)) :=
    hasSubst_of_constantCoeff_zero (by intro i; rw [equiv_constantCoeff, constantCoeff_X])
  change φ.toAlgHom (PowerSeries.subst x l) = PowerSeries.subst (φ.toAlgHom x) l
  rw [series_hom_eq_subst, series_hom_eq_subst]
  exact subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hx).const hs l

end EMF

import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Descent
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.DenClear

noncomputable section
open scoped Classical
namespace MCV

private theorem fibre_det_ne : gen.det ≠ 0 := by
  have h : (ev 1).mapMatrix gen = (1 : Mat ℚ) := by
    ext i j
    change MvPolynomial.aeval (fun p : I × I => (1 : Mat ℚ) p.1 p.2)
      (MvPolynomial.X (i,j)) = _
    exact MvPolynomial.aeval_X _ _
  intro he
  have hd := (ev 1).map_det gen
  rw [h, Matrix.det_one, he, map_zero] at hd
  exact zero_ne_one hd

-- When all conjugates coincide, their average gives a scalar over K.
private theorem fibre_trace {K L Ω : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (x : L) (y : Ω)
    (h : ∀ σ : L →ₐ[K] Ω, σ x = y) :
    ∃ z : K, x = algebraMap K L z ∧ y = algebraMap K Ω z := by
  let σ : L →ₐ[K] Ω := IsAlgClosed.lift
  have hd : (Module.finrank K L : Ω) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  let z := Algebra.trace K L x / (Module.finrank K L : K)
  have hz : algebraMap K Ω z = y := by
    unfold z
    rw [map_div₀, map_natCast, trace_eq_sum_embeddings Ω]
    simp only [h, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hd
  refine ⟨z, σ.injective ?_, hz.symm⟩
  exact (h σ).trans (hz.symm.trans (σ.commutes _).symm)

private theorem fibre_compare (R₀ : Subalgebra ℚ P) (K : Type) [Field K] [CharZero K]
    [Algebra R₀ K] {Ω L : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field L] [CharZero L] [Algebra K L] [FiniteDimensional K L]
    (f : P →ₐ[ℚ] Ω) (hf : f gen.det ≠ 0)
    (hc : ∀ r : R₀, f r.val = algebraMap K Ω (algebraMap R₀ K r))
    (y : P →ₐ[ℚ] L) (hy : y gen.det ≠ 0)
    (hyc : ∀ r : R₀, y r.val = algebraMap K L (algebraMap R₀ K r))
    (p : P) (hp : Descends R₀ p) :
    ∃ z : K, y p = algebraMap K L z ∧ f p = algebraMap K Ω z := by
  apply fibre_trace
  intro σ
  let g := (σ.toRingHom.comp y.toRingHom).toRatAlgHom
  refine hp Ω g f ((map_ne_zero σ).mpr hy) hf ?_
  intro x hx
  let r : R₀ := ⟨x, hx⟩
  exact (congrArg σ (hyc r)).trans ((σ.commutes _).trans (hc r).symm)

private theorem fibre_den (R₀ : Subalgebra ℚ P) (K Ω : Type)
    [Field K] [CharZero K] [Algebra R₀ K] [IsFractionRing R₀ K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (f : P →ₐ[ℚ] Ω) (hf : Function.Injective f)
    (hc : ∀ r : R₀, f r.val = algebraMap K Ω (algebraMap R₀ K r)) :
    LinearDen R₀ := by
  have hd : f gen.det ≠ 0 := fun h => fibre_det_ne (hf (h.trans (map_zero f).symm))
  -- Adjoining the inverse determinant keeps the matrix invertible in every residue field.
  let t : Set Ω := insert (f gen.det)⁻¹ (Set.range (fun i : I × I => f (MvPolynomial.X i)))
  let S := Algebra.adjoin K t
  have ht : t.Finite := (Set.finite_range _).insert _
  have : Algebra.FiniteType K S := Algebra.FiniteType.adjoin_of_finite ht
  have hm (p : P) : f p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C q =>
      let r : R₀ := ⟨MvPolynomial.C q, R₀.algebraMap_mem q⟩
      change f r.val ∈ S
      rw [hc r]
      exact S.algebraMap_mem _
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact S.mul_mem hp (Algebra.subset_adjoin (show f (MvPolynomial.X i) ∈ t from
        Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  let g : P →+* S := f.toRingHom.codRestrict S hm
  have hg (r : R₀) : g r.val = algebraMap K S (algebraMap R₀ K r) := Subtype.ext (hc r)
  have hu : IsUnit (g gen.det) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(f gen.det)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hd)⟩
    exact Algebra.subset_adjoin (show (f gen.det)⁻¹ ∈ t from Set.mem_insert _ _)
  obtain ⟨m, hmmax⟩ := Ideal.exists_maximal S
  -- The residue field is finite over K by Zariski's lemma.
  let L := S ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : FiniteDimensional K L := finite_of_finite_type_of_isJacobsonRing K L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let π : S →ₐ[K] L := Ideal.Quotient.mkₐ K m
  let y : P →ₐ[ℚ] L := (π.toRingHom.comp g).toRatAlgHom
  have hy : y gen.det ≠ 0 := (hu.map π).ne_zero
  have hyc (r : R₀) : y r.val = algebraMap K L (algebraMap R₀ K r) := by
    change π (g r.val) = _
    rw [hg, π.commutes]
  obtain ⟨q, hq, hden⟩ := den_clear R₀ K y
  -- The point and its common denominator have been fixed before choosing p or n.
  refine ⟨q.val, q.property, fun h => hq (Subtype.ext h), ?_⟩
  intro n p hdeg hdesc
  obtain ⟨z, hzy, hzf⟩ := fibre_compare R₀ K f hd hc y hy hyc p hdesc
  obtain ⟨r, hr⟩ := hden n p hdeg z hzy
  have he : q.val ^ n * p = r.val := by
    apply hf
    rw [map_mul, map_pow, hc q, hc r, hr, map_mul, map_pow, hzf]
  rw [he]
  exact r.property

theorem linear_den (R₀ : Subalgebra ℚ P) : LinearDen R₀ := by
  let K := FractionRing R₀
  let F := FractionRing P
  let Ω := AlgebraicClosure F
  let f : P →ₐ[ℚ] Ω := ((algebraMap F Ω).comp (algebraMap P F)).toRatAlgHom
  have hf : Function.Injective f :=
    (algebraMap F Ω).injective.comp (IsFractionRing.injective P F)
  let g : R₀ →+* Ω := f.toRingHom.comp R₀.val.toRingHom
  have hg : Function.Injective g := hf.comp Subtype.val_injective
  let : Algebra K Ω := (IsFractionRing.lift hg : K →+* Ω).toAlgebra
  exact fibre_den R₀ K Ω f hf fun r => (IsFractionRing.lift_algebraMap (K := K) hg r).symm

end MCV

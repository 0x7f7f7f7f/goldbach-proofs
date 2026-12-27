import Mathlib
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Arithmetic
import Conjectures.GeneralizedRamanujan.InnerAdelicPresentation
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

section
/- SPDX-License-Identifier: Apache-2.0
   Compare a model's geometric ideal with its finite-dimensional matrix
   presentation, then apply the smoothness and prime ideal results from
   InnerAdelicPresentation. Contraction to the ground field uses the
   coefficient functional of IdealCoeffGR. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MvPolynomial

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

theorem model_van :
    InnerForms.van (H.geom : Set (C3.MatGroup n (AlgebraicClosure F))) =
      Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations) := by
  apply le_antisymm
  · intro p hp
    exact H.geometricIdeal p (InnerForms.mem_van.mp hp)
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    apply InnerForms.mem_van.mpr
    intro x hx
    rw [← eval₂_eq_eval_map]
    exact (H.cut _ _).mp hx p hp

theorem smooth_model (hi : C3.ZIrreducible H.geom) :
    Algebra.Smooth F (C3.Reg n F ⧸ Ideal.span H.equations) := by
  have h := InnerForms.smooth_geom H.geom hi (C3.modelClosed H)
  rw [model_van H] at h
  exact InnerForms.smooth_descend (K := AlgebraicClosure F) H.equations

theorem model_contraction :
    Ideal.span H.equations =
      Ideal.comap (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))
        (InnerForms.van (H.geom : Set (C3.MatGroup n (AlgebraicClosure F)))) := by
  rw [model_van]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    exact Ideal.subset_span (Set.mem_image_of_mem _ hp)
  obtain ⟨ℓ,hℓ⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F (AlgebraicClosure F)).injective)
  intro p hp
  have e : coefficientMap ℓ (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) = p := by
    ext m
    rw [coeff_coefficientMap,coeff_map]
    exact DFunLike.congr_fun hℓ (p.coeff m)
  rw [← e]
  exact coefficientMap_mem_span ℓ (Ideal.mem_comap.mp hp)

theorem prime_model (hi : C3.ZIrreducible H.geom) : (Ideal.span H.equations).IsPrime := by
  have : (InnerForms.van (H.geom : Set (C3.MatGroup n (AlgebraicClosure F)))).IsPrime :=
    InnerForms.irr_prime hi H.geom.one_mem
  rw [model_contraction]
  exact Ideal.comap_isPrime _ _

theorem irreducible_over {K : Type} [Field K] [Algebra F K]
    (hi : C3.ZIrreducible H.geom) :
    C3.ZIrreducible (H.points (AlgebraicClosure K)) :=
  InnerForms.irr_ext H hi

theorem model_cut_smooth {K : Type} [Field K] (s : Set (C3.Reg n K))
    (D : Subgroup (C3.MatGroup n (AlgebraicClosure K)))
    (hi : C3.ZIrreducible D) (hc : C3.ZClosed D)
    (eq : Ideal.span (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' s) =
      InnerForms.van (D : Set (C3.MatGroup n (AlgebraicClosure K)))) :
    Algebra.Smooth K (C3.Reg n K ⧸ Ideal.span s) ∧ (Ideal.span s).IsPrime := by
  constructor
  · have hs := InnerForms.smooth_geom D hi hc
    rw [← eq] at hs
    exact InnerForms.smooth_descend (K := AlgebraicClosure K) s
  · have : (InnerForms.van (D : Set (C3.MatGroup n (AlgebraicClosure K)))).IsPrime :=
      InnerForms.irr_prime hi D.one_mem
    have hcon : Ideal.span s = Ideal.comap (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))
        (InnerForms.van (D : Set (C3.MatGroup n (AlgebraicClosure K)))) := by
      rw [← eq]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        intro p hp
        exact Ideal.subset_span (Set.mem_image_of_mem _ hp)
      obtain ⟨ℓ,hℓ⟩ := (Algebra.linearMap K (AlgebraicClosure K)).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (algebraMap K (AlgebraicClosure K)).injective)
      intro p hp
      have e : coefficientMap ℓ (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) = p := by
        ext m
        rw [coeff_coefficientMap,coeff_map]
        exact DFunLike.congr_fun hℓ (p.coeff m)
      rw [← e]
      exact coefficientMap_mem_span ℓ (Ideal.mem_comap.mp hp)
    rw [hcon]
    exact Ideal.comap_isPrime _ _

theorem base_smooth_prime (hi : C3.ZIrreducible H.geom)
    (K : Type) [Field K] [Algebra F K]
    (eq : let _ : Algebra F (AlgebraicClosure K) :=
        ((algebraMap K (AlgebraicClosure K)).comp (algebraMap F K)).toAlgebra
      Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure K)) '' H.equations) =
        InnerForms.van (H.points (AlgebraicClosure K) :
          Set (C3.MatGroup n (AlgebraicClosure K)))) :
    Algebra.Smooth K (C3.Reg n K ⧸ Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)) ∧
      (Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)).IsPrime := by
  let _ : Algebra F (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap F K)).toAlgebra
  refine model_cut_smooth _ (H.points (AlgebraicClosure K)) (InnerForms.irr_ext H hi)
    (C3.modelClosed H) ?_
  have hm : (fun x : C3.Reg n F => MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (MvPolynomial.map (algebraMap F K) x)) =
      MvPolynomial.map (algebraMap F (AlgebraicClosure K)) := by
    funext p
    rw [MvPolynomial.map_map]
    rfl
  rw [Set.image_image, hm]
  exact eq

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Membership in an extended ideal is detected by ground-field linear
functionals. Only finitely many basis vectors occur in the coefficients. -/
namespace GRNormalization
open MvPolynomial

variable {σ F K : Type} [Field F] [Field K] [Algebra F K]

theorem coefficient_reconstruct {ι : Type} (b : Module.Basis ι F K)
    (q : MvPolynomial σ K) : ∃ t : Finset ι,
      q = ∑ i ∈ t, C (b i) * MvPolynomial.map (algebraMap F K) (coefficientMap (b.coord i) q) := by
  classical
  let t := q.support.biUnion fun m => (b.repr (q.coeff m)).support
  refine ⟨t, ?_⟩
  ext m
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_coefficientMap]
  have hsub : (b.repr (q.coeff m)).support ⊆ t := by
    intro i hi
    have hm : m ∈ q.support := by
      apply mem_support_iff.mpr
      intro eq
      simp [eq] at hi
    exact Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
  calc
    q.coeff m = ∑ i ∈ (b.repr (q.coeff m)).support, b.repr (q.coeff m) i • b i := by
      have h := b.linearCombination_repr (q.coeff m)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      exact h.symm
    _ = ∑ i ∈ t, b.repr (q.coeff m) i • b i := by
      refine Finset.sum_subset hsub fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, mul_comm]
      rfl

theorem extend_ideal_iff (s : Set (MvPolynomial σ F)) (q : MvPolynomial σ K) :
    q ∈ Ideal.span (MvPolynomial.map (algebraMap F K) '' s) ↔
      ∀ ℓ : K →ₗ[F] F, coefficientMap ℓ q ∈ Ideal.span s := by
  refine ⟨fun h ℓ => coefficientMap_mem_span ℓ h, ?_⟩
  intro h
  let b := Module.Free.chooseBasis F K
  obtain ⟨t, he⟩ := coefficient_reconstruct b q
  rw [he]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
  rw [← Ideal.map_span]
  exact Ideal.mem_map_of_mem _ (h (b.coord i))

theorem eval_coeff_pull (ℓ : K →ₗ[F] F) (q : MvPolynomial σ K) (x : σ → F) :
    MvPolynomial.eval x (coefficientMap ℓ q) =
      ℓ (MvPolynomial.eval (fun i => algebraMap F K (x i)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [coefficientMap_C, eval_C, eval_C]
  | add q r hq hr => rw [map_add, map_add, map_add, map_add, hq, hr]
  | mul_X q i hq =>
    have hX : coefficientMap ℓ (q * X i) = coefficientMap ℓ q * X i := by
      simpa only [map_X] using coefficientMap_mul_map ℓ q (X i)
    rw [hX, map_mul, eval_X, map_mul, eval_X, hq]
    rw [mul_comm, mul_comm (MvPolynomial.eval _ q), ← Algebra.smul_def, map_smul, smul_eq_mul]

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The given geometric ideal remains the defining ideal after enlarging
the algebraically closed coefficient field. One contracts each
polynomial along all linear functionals over the original closure. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix MvPolynomial
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

theorem geometric_base (L : Type) [Field L] [Algebra F L] [IsAlgClosed L] :
    Ideal.span (MvPolynomial.map (algebraMap F L) '' H.equations) =
      InnerForms.van (H.points L : Set (C3.MatGroup n L)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    apply InnerForms.mem_van.mpr
    intro g hg
    rw [eval_map]
    exact (H.cut L g).mp hg _ hp
  intro q hq
  let i : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) L := i.toRingHom.toAlgebra
  have e : MvPolynomial.map (algebraMap F L) '' H.equations =
      MvPolynomial.map (algebraMap (AlgebraicClosure F) L) ''
        (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations) := by
    rw [Set.image_image]
    congr 1
    funext p
    rw [MvPolynomial.map_map]
    have t : (algebraMap (AlgebraicClosure F) L).comp (algebraMap F (AlgebraicClosure F)) =
        algebraMap F L := RingHom.ext fun x => i.commutes x
    rw [t]
  rw [e,extend_ideal_iff]
  intro ℓ
  apply H.geometricIdeal
  intro g hg
  rw [eval_coeff_pull]
  let y := Matrix.GeneralLinearGroup.map i.toRingHom g
  have hy : y ∈ H.points L := (C3.modelBaseChange H i g).mpr hg
  have he : (fun t => algebraMap (AlgebraicClosure F) L (C3.entriesInv g t)) =
      C3.entriesInv y := by
    funext t
    unfold y C3.entriesInv
    rw [← map_inv]
    rcases t with ⟨b,i,j⟩
    cases b <;> rfl
  rw [he, InnerForms.mem_van.mp hq y hy, map_zero]

theorem model_base_regular (hi : C3.ZIrreducible H.geom)
    (K : Type) [Field K] [Algebra F K] :
    Algebra.Smooth K (C3.Reg n K ⧸ Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)) ∧
      (Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)).IsPrime := by
  apply base_smooth_prime H hi K
  let _ : Algebra F (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap F K)).toAlgebra
  exact geometric_base H (AlgebraicClosure K)

end GRNormalization
end

section
namespace GRNormalization
open Filter
open scoped Topology

variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

private theorem strict_coeff (a : MvPolynomial (Fin n) F) (x : Fin n → K) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun z => MvPolynomial.eval₂Hom (algebraMap F K) z a) L x := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact ⟨_, hasStrictFDerivAt_const _ _⟩
  | add a b ha hb =>
    obtain ⟨L,hL⟩ := ha
    obtain ⟨M,hM⟩ := hb
    simp only [map_add]
    exact ⟨_, hL.add hM⟩
  | mul_X a i ha =>
    obtain ⟨L,hL⟩ := ha
    simp only [map_mul, MvPolynomial.eval₂Hom_X']
    exact ⟨_, hL.mul (hasStrictFDerivAt_apply i x)⟩

private noncomputable def paramEval (f : Polynomial (MvPolynomial (Fin n) F))
    (z : (Fin n → K) × K) : K :=
  f.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) z.1) z.2

private theorem strict_param (f : Polynomial (MvPolynomial (Fin n) F))
    (z : (Fin n → K) × K) :
    ∃ L : ((Fin n → K) × K) →L[K] K, HasStrictFDerivAt (paramEval f) L z := by
  unfold paramEval
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨L,hL⟩ := ha
    obtain ⟨M,hM⟩ := hb
    simp only [Polynomial.eval₂_add]
    exact ⟨_,hL.add hM⟩
  | monomial m a =>
    obtain ⟨L,hL⟩ := strict_coeff a z.1
    have hfst : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst K (Fin n → K) K) z :=
      hasStrictFDerivAt_fst
    have hsnd : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd K (Fin n → K) K) z :=
      hasStrictFDerivAt_snd
    simp only [Polynomial.eval₂_monomial]
    exact ⟨_,(hL.comp z hfst).mul (hsnd.pow m)⟩

private theorem vertical_derivative (f : Polynomial (MvPolynomial (Fin n) F))
    (x : Fin n → K) (y : K) (L : ((Fin n → K) × K) →L[K] K)
    (h : HasStrictFDerivAt (paramEval f) L (x,y)) :
    L (0,1) = f.derivative.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) x) y := by
  let ev := MvPolynomial.eval₂Hom (algebraMap F K) x
  have hy : HasDerivAt (fun t : K => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have he : HasDerivAt (fun t : K => f.eval₂ ev t) (L (0,1)) y :=
    h.hasFDerivAt.comp_hasDerivAt y hy
  simp only [Polynomial.eval₂_eq_eval_map] at he ⊢
  rw [← Polynomial.derivative_map]
  exact he.unique ((f.map ev).hasDerivAt y)

/-- A nonzero derivative in the second variable makes (x,y) ↦ (x,f(x,y)) open
    locally. Restricting the source to g ≠ 0 retains a neighbourhood. -/
theorem root_open [CompleteSpace K] (f g : Polynomial (MvPolynomial (Fin n) F))
    (x₀ : Fin n → K) (y₀ : K)
    (hf : f.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) x₀) y₀ = 0)
    (hd : f.derivative.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) x₀) y₀ ≠ 0)
    (hg : g.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) x₀) y₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, ∃ y : K, f.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) x) y = 0 ∧
      g.eval₂ (MvPolynomial.eval₂Hom (algebraMap F K) x) y ≠ 0 := by
  obtain ⟨L,hL⟩ := strict_param f (x₀,y₀)
  obtain ⟨M,hM⟩ := strict_param g (x₀,y₀)
  have hne : L (0,1) ≠ 0 := (vertical_derivative f x₀ y₀ L hL).symm ▸ hd
  have hfst : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst K (Fin n → K) K)
      (x₀,y₀) := hasStrictFDerivAt_fst
  have hmap := (hfst.prodMk hL).map_nhds_eq_of_surj (by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x,t⟩
    let c := (t - L (x,0)) / L (0,1)
    refine ⟨(x,0) + c • (0,1), Prod.ext ?_ ?_⟩
    · change ((x,0) + c • ((0,1) : (Fin n → K) × K)).1 = x
      simp
    · change L ((x,0) + c • (0,1)) = t
      rw [map_add, map_smul, smul_eq_mul]
      unfold c
      rw [div_mul_cancel₀ _ hne]
      ring)
  change paramEval f (x₀,y₀) = 0 at hf
  change paramEval g (x₀,y₀) ≠ 0 at hg
  change map (fun z : (Fin n → K) × K => (z.1,paramEval f z)) (𝓝 (x₀,y₀)) =
    𝓝 (x₀,paramEval f (x₀,y₀)) at hmap
  rw [hf] at hmap
  have near : ∀ᶠ w in 𝓝 ((x₀,0) : (Fin n → K) × K),
      ∃ z : (Fin n → K) × K, (z.1,paramEval f z) = w ∧ paramEval g z ≠ 0 := by
    rw [← hmap, eventually_map]
    filter_upwards [hM.continuousAt.eventually_ne hg] with z hz
    exact ⟨z,rfl,hz⟩
  have ht : Tendsto (fun x : Fin n → K => (x,(0 : K))) (𝓝 x₀) (𝓝 (x₀,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually near] with x h
  obtain ⟨⟨a,y⟩,e,hg'⟩ := h
  have ex : a = x := congrArg Prod.fst e
  subst a
  exact ⟨y,congrArg Prod.snd e,hg'⟩

end GRNormalization
end

section
namespace GRNormalization
open scoped Topology

/-- A standard étale presentation gives a simple root at the prescribed
    point. The nonvanishing polynomial defining the localization remains
    nonzero at suitable lifted roots throughout a neighbourhood. -/
theorem open_etale_projection {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    (B : Type) [CommRing B] [Algebra F B] (n : ℕ)
    [Algebra (MvPolynomial (Fin n) F) B]
    [IsScalarTower F (MvPolynomial (Fin n) F) B]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) B] (x₀ : B →ₐ[F] F) :
    ∃ t : Fin n → F, ∀ᶠ x in 𝓝 t, ∃ y : B →ₐ[F] F,
      ∀ q : MvPolynomial (Fin n) F,
        y (algebraMap (MvPolynomial (Fin n) F) B q) = MvPolynomial.eval x q := by
  let R := MvPolynomial (Fin n) F
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation R B))
  let ev : MvPolynomial (Fin n) F →ₐ[F] F := x₀.comp (IsScalarTower.toAlgHom F R B)
  let t : Fin n → F := ev ∘ MvPolynomial.X
  have base : x₀.toRingHom.comp (algebraMap R B) =
      MvPolynomial.eval₂Hom (algebraMap F F) t := by
    apply RingHom.ext
    intro q
    exact DFunLike.congr_fun (MvPolynomial.aeval_unique ev) q
  have he (p : Polynomial R) :
      p.eval₂ (MvPolynomial.eval₂Hom (algebraMap F F) t) (x₀ P.x) =
        x₀ (Polynomial.aeval P.x p) := by
    rw [← base, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ p (algebraMap R B) x₀.toRingHom P.x).symm
  have hf := (he P.f).trans (by rw [P.hasMap.1, map_zero])
  have hd : P.f.derivative.eval₂ (MvPolynomial.eval₂Hom (algebraMap F F) t) (x₀ P.x) ≠ 0 := by
    rw [he]
    exact (P.hasMap.isUnit_derivative_f.map x₀).ne_zero
  have hg : P.g.eval₂ (MvPolynomial.eval₂Hom (algebraMap F F) t) (x₀ P.x) ≠ 0 := by
    rw [he]
    exact (P.hasMap.2.map x₀).ne_zero
  refine ⟨t, ?_⟩
  filter_upwards [root_open P.f P.g t (x₀ P.x) hf hd hg] with x hx
  obtain ⟨r,hf',hg'⟩ := hx
  let _ : Algebra R F := (MvPolynomial.eval₂Hom (algebraMap F F) x).toAlgebra
  have hm : P.P.HasMap r := ⟨hf', isUnit_iff_ne_zero.mpr hg'⟩
  let z : B →ₐ[R] F := (P.P.lift r hm).comp P.equivRing.toAlgHom
  have hz (c : F) : z (algebraMap F B c) = algebraMap F F c := by
    rw [IsScalarTower.algebraMap_apply F R B, z.commutes]
    exact MvPolynomial.eval₂Hom_C _ _ _
  let y : B →ₐ[F] F := { z.toRingHom with commutes' := hz }
  exact ⟨y, fun q => z.commutes q⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Clear a standard étale denominator, then contract the nonzero principal
ideal using the resulting integral element. -/
namespace GRNormalization

theorem etale_base_multiple (R : Type) [CommRing R] [Nontrivial R]
    {B : Type} [CommRing B] [IsDomain B] [Algebra R B] [Algebra.IsStandardEtale R B]
    (b : B) (hb : b ≠ 0) : ∃ q : R, q ≠ 0 ∧ b ∣ algebraMap R B q := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation R B))
  obtain ⟨p, n, he⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
  have hx : IsIntegral R P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  have hp : IsIntegral R (Polynomial.aeval P.x p) := by
    clear he
    induction p using Polynomial.induction_on' with
    | add _ _ hi hj => rw [map_add]; exact hi.add hj
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      exact (isIntegral_algebraMap).mul (hx.pow n)
  have hn : Polynomial.aeval P.x p ≠ 0 := by
    rw [← he]
    exact mul_ne_zero hb (pow_ne_zero n P.hasMap.2.ne_zero)
  obtain ⟨q, hq, hdiv⟩ := hp.isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  exact ⟨q, hq, dvd_trans ⟨_, he.symm⟩ hdiv⟩

theorem dense_of_etale_projection (F : Type) [Field F] (B : Type) [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra.FiniteType F B] (n : ℕ)
    [Algebra (MvPolynomial (Fin n) F) B] [IsScalarTower F (MvPolynomial (Fin n) F) B]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) B]
    (K : Type) [Field K] [Algebra F K]
    (h : ∀ q : MvPolynomial (Fin n) F,
      (∀ x : B →ₐ[F] K, x (algebraMap (MvPolynomial (Fin n) F) B q) = 0) → q = 0) :
    ∀ b : B, (∀ x : B →ₐ[F] K, x b = 0) → b = 0 := by
  intro b hb
  by_contra hne
  obtain ⟨q, hq, c, hc⟩ := etale_base_multiple (MvPolynomial (Fin n) F) b hne
  apply hq
  apply h
  intro x
  rw [hc, map_mul, hb x, zero_mul]

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
On a smooth affine integral variety over a complete nontrivially normed
field, a single rational point ensures density of the rational points. -/
namespace GRNormalization
open Filter Topology

theorem locally_zero_poly {F : Type} [NontriviallyNormedField F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (t : Fin n → F)
    (ha : ∀ᶠ x in 𝓝 t, MvPolynomial.eval x p = 0) : p = 0 := by
  rw [nhds_pi] at ha
  obtain ⟨s,_,U,hU,hs⟩ := Filter.mem_pi.mp ha
  apply MvPolynomial.funext_set U (fun i => infinite_of_mem_nhds _ (hU i))
  intro x hx
  rw [map_zero]
  exact hs (show x ∈ s.pi U from fun i _ => hx i (Set.mem_univ i))

theorem dense_standard_etale (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    (B : Type) [CommRing B] [IsDomain B] [Algebra F B] [Algebra.FiniteType F B]
    (n : ℕ) [Algebra (MvPolynomial (Fin n) F) B] [IsScalarTower F (MvPolynomial (Fin n) F) B]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) B] (x₀ : B →ₐ[F] F) :
    ∀ b : B, (∀ x : B →ₐ[F] F, x b = 0) → b = 0 := by
  apply dense_of_etale_projection F B n F
  obtain ⟨t,ht⟩ := open_etale_projection B n x₀
  intro p hp
  apply locally_zero_poly p t
  filter_upwards [ht] with x hx
  obtain ⟨y,hy⟩ := hx
  exact (hy p).symm.trans (hp y)

theorem smooth_domain_dense (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    (A : Type) [CommRing A] [IsDomain A] [Algebra F A] [Algebra.Smooth F A]
    (x₀ : A →ₐ[F] F) (b : A) (hb : ∀ x : A →ₐ[F] F, x b = 0) : b = 0 := by
  let p := RingHom.ker x₀
  let _ : p.IsPrime := RingHom.ker_isPrime _
  have hh : Algebra.IsSmoothAt F p := by
    change (⟨p,inferInstance⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus F A
    rw [Algebra.smoothLocus_eq_univ]
    exact Set.mem_univ _
  obtain ⟨f,hf,n,alg,tower,het⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := F) (p := p)
  have fx : x₀ f ≠ 0 := fun e => hf e
  have fn : f ≠ 0 := by intro h;exact fx (by rw [h,map_zero])
  let B := Localization.Away f
  have _ : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors fn)
  have _ : Algebra.FiniteType F B := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType F A) (inferInstance : Algebra.FiniteType A B)
  let x : B →ₐ[F] F := IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr fx)
  apply IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors fn)
  rw [map_zero]
  apply dense_standard_etale F B n x
  intro y
  exact hb (y.comp (IsScalarTower.toAlgHom F A B))

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   The matrix identities follow InnerForms.recover_entries by dududuguo,
   goldbach-proofs, InnerAdelicPresentation, 79e4d5e28427742493ae943bb92ef77c14301c03.
   Writing the identities over the base field allows contraction before
   evaluation in the arbitrary extension K. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MvPolynomial

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n) (K : Type) [Field K]
  [Algebra F K]

theorem model_points (t : C3.MatrixSlot n → K)
    (ht : ∀ p ∈ H.equations, MvPolynomial.eval₂ (algebraMap F K) t p = 0) :
    ∃ x : H.points K, C3.entriesInv x.val = t := by
  have hk : Ideal.span H.equations ≤ RingHom.ker (eval₂Hom (algebraMap F K) t) :=
    Ideal.span_le.mpr fun p hp => RingHom.mem_ker.mpr (ht p hp)
  have he (b : Bool) : InnerForms.block t b * InnerForms.block t (!b) = 1 := by
    ext i j
    let p : C3.Reg n F := (∑ k, X (b,i,k) * X (!b,k,j)) -
      C ((1 : Matrix (Fin n) (Fin n) F) i j)
    have eq (L : Type) [Field L] [Algebra F L] (y : C3.MatrixSlot n → L) :
        eval₂ (algebraMap F L) y p = 0 ↔
        (InnerForms.block y b * InnerForms.block y (!b)) i j =
          (1 : Matrix (Fin n) (Fin n) L) i j := by
      rw [eval₂_eq_eval_map]
      simp [p, InnerForms.block, sub_eq_zero, Matrix.mul_apply, Matrix.one_apply]
    apply (eq K t).mp
    apply RingHom.mem_ker.mp (hk (show p ∈ Ideal.span H.equations from ?_))
    rw [model_contraction, Ideal.mem_comap, InnerForms.mem_van]
    intro y _
    rw [← eval₂_eq_eval_map]
    apply (eq _ _).mpr
    cases b
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) (AlgebraicClosure F) => M i j)
        (Units.inv_mul y)
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) (AlgebraicClosure F) => M i j)
        (Units.mul_inv y)
  let g : C3.MatGroup n K :=
    ⟨InnerForms.block t true, InnerForms.block t false, he true, he false⟩
  have hg : C3.entriesInv g = t := by
    funext ⟨b,i,j⟩
    cases b <;> rfl
  have hm : g ∈ H.points K := (H.cut K g).mpr (by rw [hg]; exact ht)
  exact ⟨⟨g,hm⟩,hg⟩

theorem point_eval (x : (C3.Reg n K ⧸
    Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)) →ₐ[K] K) :
    ∃ g : H.points K, ∀ p : C3.Reg n K,
      x (Ideal.Quotient.mk _ p) = MvPolynomial.eval (C3.entriesInv g.val) p := by
  let J := Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)
  let ev : C3.Reg n K →ₐ[K] K := x.comp (Ideal.Quotient.mkₐ K J)
  let t : C3.MatrixSlot n → K := ev ∘ X
  have he (p : C3.Reg n K) : x (Ideal.Quotient.mk J p) = eval t p := by
    change ev p = _
    exact (DFunLike.congr_fun (MvPolynomial.aeval_unique ev) p).trans
      (congrFun (aeval_eq_eval t) p)
  have ht (p) (hp : p ∈ H.equations) : eval₂ (algebraMap F K) t p = 0 := by
    rw [eval₂_eq_eval_map, ← he]
    have hz : MvPolynomial.map (algebraMap F K) p ∈ J :=
      Ideal.subset_span (Set.mem_image_of_mem _ hp)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  obtain ⟨g,hg⟩ := model_points H K t ht
  exact ⟨g,fun p => by rw [hg]; exact he p⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   The normalization of the valuation uses its discrete rank one
   structure, as in CuspidalLocalFactor, level_completion_compact. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan
open scoped Valued

theorem normed_local {F : Type} [Field F] (v : Place F)
    (P : ∀ (K : Type) [Field K], Prop)
    (h : ∀ (K : Type) [NontriviallyNormedField K] [CompleteSpace K], P K) :
    P (LocalField v) := by
  have : IsDiscreteValuationRing v.val := v.property
  have : v.val.valuation.IsRankOneDiscrete :=
    ValuationSubring.isRankOneDiscrete_valuation _
  have eq : (Valued.v (R := LocalField v)).valueGroup = v.val.valuation.valueGroup := by
    apply le_antisymm
    · intro γ _
      exact v.val.valuation.mem_valueGroup (v.val.valuation_surjective γ.val)
    · intro γ _
      obtain ⟨a,ha⟩ := v.val.valuation_surjective γ.val
      apply (Valued.v (R := LocalField v)).mem_valueGroup
      refine ⟨embedLocal v a,?_⟩
      change Valued.v (↑(WithVal.toVal v.val.valuation a) : LocalField v) = _
      rw [Valued.valuedCompletion_apply]
      exact ha
  have : (Valued.v (R := LocalField v)).IsRankOneDiscrete := by
    constructor
    rw [eq]
    exact Valuation.IsRankOneDiscrete.exists_generator_lt_one _
  let _ : (Valued.v (R := LocalField v)).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)
  exact h (LocalField v)

end GRNormalization
end

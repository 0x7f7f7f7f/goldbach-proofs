import Mathlib
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology Set WithZero
open scoped nonZeroDivisors RestrictedProduct
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {R : Type} [CommRing R] [IsDedekindDomain R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

open MonoidWithZeroHom.ValueGroup₀
theorem integralCoset (v : HeightOneSpectrum R)
    (x : v.adicCompletionIntegers K) {U : Set (v.adicCompletionIntegers K)}
    (hu : U ∈ 𝓝 x) :
    ∃ (a : R) (n : ℕ), ∀ b : R, b - a ∈ v.asIdeal ^ n →
      algebraMap R (v.adicCompletionIntegers K) b ∈ U := by
  obtain ⟨W, hw, hwU⟩ := mem_comap.mp (show U ∈ comap Subtype.val (𝓝 x.val) by
    rwa [← nhds_subtype_eq_comap])
  obtain ⟨S, hs, ho, hx⟩ := mem_nhds_iff.mp hw
  have oi : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring _
  obtain ⟨k, hk, hi⟩ := (denseRange_algebraMap K v).exists_mem_open (ho.inter oi)
    ⟨x.val, hx, x.property⟩
  rw [SetLike.mem_coe, mem_adicCompletionIntegers] at hi
  change Valued.v (k : v.adicCompletion K) ≤ 1 at hi
  rw [valuedAdicCompletion_eq_valuation'] at hi
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp (ho.mem_nhds hk)
  let t := embedding γ.val
  have ht : t ≠ 0 := (map_ne_zero embedding).mpr γ.ne_zero
  obtain ⟨a,ha⟩ := v.exists_valuation_sub_lt_of_integer hi (Units.mk0 t ht)
  let n := t.log.natAbs + 1
  have hnt : exp (-(n : ℤ)) < t := by
    rw [← exp_log ht, exp_lt_exp]
    dsimp [n]
    omega
  refine ⟨a,n,fun b hb => hwU (hs (hγ ?_))⟩
  simp only [mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K b) -
    algebraMap K (v.adicCompletion K) k) < t
  rw [← map_sub]
  change Valued.v ((algebraMap R K b - k : K) : v.adicCompletion K) < t
  rw [valuedAdicCompletion_eq_valuation']
  have hb' : v.valuation K (algebraMap R K (b - a)) < t := by
    rw [valuation_of_algebraMap]
    exact lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem _ _).mpr hb) hnt
  rw [map_sub] at hb'
  rw [← sub_add_sub_cancel (algebraMap R K b) (algebraMap R K a) k]
  exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt hb' ha)

theorem denseIntegralDiagonal :
    DenseRange (fun a : R => fun v : HeightOneSpectrum R =>
      algebraMap R (v.adicCompletionIntegers K) a) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hu
  rw [nhds_pi] at hu
  obtain ⟨s,t,ht,hst⟩ := Filter.mem_pi'.mp hu
  choose a n ha using fun v => integralCoset v (x v) (ht v)
  obtain ⟨b,hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h => asIdeal_injective.ne h) (fun v => a v.val)
  exact ⟨_, hst (fun v hv => ha v b (hb v hv)), b, rfl⟩

theorem commonDenominator (x : FiniteAdeleRing R K) :
    ∃ b ∈ R⁰, ∀ v : HeightOneSpectrum R,
      x v * algebraMap R (v.adicCompletion K) b ∈ v.adicCompletionIntegers K := by
  classical
  let s := x.finite_valued_one_lt.toFinset
  choose b hb hxb using fun v : HeightOneSpectrum R =>
    adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v (x v)
  refine ⟨∏ v ∈ s, b v, prod_mem (fun v _ => hb v), fun v => ?_⟩
  by_cases hv : v ∈ s
  · rw [← Finset.mul_prod_erase s b hv, map_mul, ← mul_assoc]
    exact mul_mem (hxb v) (coe_mem_adicCompletionIntegers v _)
  · have hx : x v ∈ v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers]
      simpa [s] using hv
    exact mul_mem hx (coe_mem_adicCompletionIntegers v _)

theorem integralAdelesInClosure (x : FiniteAdeleRing R K)
    (hx : ∀ v : HeightOneSpectrum R, x v ∈ v.adicCompletionIntegers K) :
    x ∈ closure (Set.range (algebraMap K (FiniteAdeleRing R K))) := by
  let f : (∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) → FiniteAdeleRing R K :=
    RestrictedProduct.structureMap (fun v : HeightOneSpectrum R => v.adicCompletion K)
      (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite
  have hf : Continuous f := RestrictedProduct.isEmbedding_structureMap.continuous
  let y : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K := fun v => ⟨x v, hx v⟩
  have hy : x = f y := FiniteAdeleRing.ext K (fun _ => rfl)
  rw [hy]
  refine map_mem_closure hf (denseIntegralDiagonal (K := K) y) ?_
  rintro _ ⟨r,rfl⟩
  exact ⟨algebraMap R K r, FiniteAdeleRing.ext K (fun _ => rfl)⟩

theorem strongApproximationAway :
    DenseRange (algebraMap K (FiniteAdeleRing R K)) := by
  intro x
  obtain ⟨b,hb,hx⟩ := commonDenominator x
  let m := algebraMap K (FiniteAdeleRing R K)
  let d := algebraMap R K b
  have hd : d ≠ 0 := (map_ne_zero_of_mem_nonZeroDivisors (algebraMap R K) (IsFractionRing.injective R K) hb)
  have hc : x * m d ∈ closure (Set.range m) :=
    integralAdelesInClosure (x * m d) (fun v => hx v)
  have h : x * m d * m d⁻¹ ∈ closure (Set.range m) := by
    exact m.range.topologicalClosure.mul_mem hc
      (show m d⁻¹ ∈ closure (Set.range m) from subset_closure ⟨_,rfl⟩)
  rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, mul_one] at h


/- In a chart away from a single place, the affine part is the finite
adele ring of its Dedekind coordinate ring. The final factor is the
completion at the omitted place. -/
variable {L : Type} [Field L] [TopologicalSpace L] [Algebra K L]

def diagonalAt (R K L : Type) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] :
    K →+ (FiniteAdeleRing R K × L) :=
  (algebraMap K (FiniteAdeleRing R K)).toAddMonoidHom.prod (algebraMap K L).toAddMonoidHom

def placeInclusion (R K L : Type) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field L] :
    L →+ (FiniteAdeleRing R K × L) :=
  (0 : L →+ FiniteAdeleRing R K).prod (AddMonoidHom.id L)

theorem diagonalPlusPlace :
    Dense {x : FiniteAdeleRing R K × L | ∃ d ∈ (diagonalAt R K L).range,
      ∃ t, x = d + placeInclusion R K L t} := by
  intro x
  have hc : Continuous (fun z : FiniteAdeleRing R K => (z,x.2)) :=
    continuous_id.prodMk continuous_const
  change (x.1,x.2) ∈ _
  refine map_mem_closure (f := fun z : FiniteAdeleRing R K => (z,x.2)) hc (strongApproximationAway (R := R) (K := K) x.1) ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨diagonalAt R K L k, ⟨k,rfl⟩, x.2 - algebraMap K L k, ?_⟩
  apply Prod.ext
  · exact (add_zero _).symm
  · exact (add_sub_cancel _ _).symm

end
end ResearchSupport.Defs.Ramanujan

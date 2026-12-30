import Conjectures.Liuxiv.UnitAtAlmostAllPlaces
import Conjectures.Liuxiv.FunctionFieldLocalFields

/-!
# Weak approximation at finitely many closed places

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.
-/

noncomputable section
namespace Liuxiv.FunctionFieldWeakApproximation

open scoped NNReal
open UniformSpace
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem continuous_toVal {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [hv : v.RankOne] :
    Continuous (fun x : WithAbs v.absoluteValue => WithVal.toVal v (WithAbs.equiv _ x)) := by
  let : Valued F Γ := Valued.mk' v
  let := Valued.toNormedField F Γ
  have hc : Isometry (WithAbs.equiv v.absoluteValue) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  have hu := Valuation.IsEquiv.uniformContinuous_equiv_symm
    (hval := Valued.mk' v) rfl (show v.IsEquiv v from fun _ _ => Iff.rfl)
  exact hu.continuous.comp hc.continuous

variable {ι : Type*} (P : ι → GlobalFunctionFieldPlace k F)
variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

def realValue (v : GlobalFunctionFieldPlace k F) : AbsoluteValue F ℝ :=
  let : IsDiscreteValuationRing v.valSubring := isDiscreteValuationRing v h
  let : v.valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  v.valSubring.valuation.absoluteValue

theorem continuous_toLocal (v : GlobalFunctionFieldPlace k F) :
    Continuous (fun a : WithAbs (realValue h v) =>
      algebraMap F v.localField (WithAbs.equiv _ a)) := by
  let : IsDiscreteValuationRing v.valSubring := isDiscreteValuationRing v h
  let : v.valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  exact (Completion.continuous_coe _).comp (continuous_toVal v.valSubring.valuation)


theorem realValue_le_one_iff (v : GlobalFunctionFieldPlace k F) (a : F) :
    realValue h v a ≤ 1 ↔ a ∈ v.valSubring := by
  let : IsDiscreteValuationRing v.valSubring := isDiscreteValuationRing v h
  let : v.valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  rw [← v.valSubring.valuation_le_one_iff]
  change v.valSubring.valuation.absoluteValue a ≤ 1 ↔ _
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v.valSubring.valuation)).le_iff_le
      (a := v.valSubring.valuation.restrict a) (b := 1)

theorem realValue_nontrivial (v : GlobalFunctionFieldPlace k F) :
    (realValue h v).IsNontrivial := by
  by_contra hc
  apply v.ne_top
  apply top_unique
  intro a _
  by_cases ha : a = 0
  · exact ha ▸ v.valSubring.zero_mem
  have he : realValue h v a = 1 := by_contra fun hh => hc ⟨a, ha, hh⟩
  exact (realValue_le_one_iff h v a).mp he.le

theorem realValue_equiv_iff (v w : GlobalFunctionFieldPlace k F) :
    (realValue h v).IsEquiv (realValue h w) ↔ v = w := by
  constructor
  · intro he
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    rw [← realValue_le_one_iff h, ← realValue_le_one_iff h]
    exact he.le_one_iff
  · rintro rfl
    exact fun _ _ => Iff.rfl

include h in
/-- Density of the diagonal in the product of any finite family of
distinct completions, including the empty family. -/
theorem dense_diagonal [Finite ι] (hp : Function.Injective P) :
    DenseRange (fun x : F => fun i => algebraMap F (P i).localField x) := by
  let A := fun i => realValue h (P i)
  let f := fun i => fun a : WithAbs (A i) => algebraMap F (P i).localField (WithAbs.equiv _ a)
  have pair : Pairwise fun i j => ¬ (A i).IsEquiv (A j) :=
    fun i j hij he => hij (hp ((realValue_equiv_iff h _ _).mp he))
  have hd := AbsoluteValue.denseRange_algebraMap_pi
    (v := A) (fun i => realValue_nontrivial h (P i)) pair
  have hd' (i : ι) : DenseRange (f i) := by
    intro x
    apply closure_mono _ ((P i).algebraMap_denseRange x)
    rintro _ ⟨y, rfl⟩
    exact ⟨(WithAbs.equiv (A i)).symm y, rfl⟩
  have hc : Continuous (Pi.map f) :=
    continuous_pi (fun i => (continuous_toLocal h (P i)).comp (continuous_apply i))
  exact (DenseRange.piMap hd').comp hd hc


include h in
theorem simultaneous [Finite ι] (hp : Function.Injective P)
    (U : ∀ i, Set (P i).localField)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ x : F, ∀ i, algebraMap F (P i).localField x ∈ U i := by
  choose y hy using hne
  have hu := isOpen_set_pi (i := Set.univ) (s := U) Set.finite_univ (fun i _ => ho i)
  obtain ⟨x, hx⟩ := (dense_diagonal P h hp).exists_mem_open hu ⟨y, fun i _ => hy i⟩
  exact ⟨x, fun i => hx i (Set.mem_univ i)⟩

/-- Elements of F integral at the indicated family of places. -/
def integral : Subalgebra k F where
  __ := (⨅ i, (P i).valSubring.toSubring).toSubsemiring
  algebraMap_mem' a := Subring.mem_iInf.mpr
    (fun i => (P i).valSubring.algebraMap_mem_of_isTrivialOn a)

omit [Algebra (RatFunc k) F] in
theorem mem_integral (x : F) : x ∈ integral P ↔ ∀ i, x ∈ (P i).valSubring :=
  Subring.mem_iInf (S := fun i => (P i).valSubring.toSubring)

def coord (i : ι) : integral P →ₐ[k] (P i).localIntegers :=
  (P i).integerAlgHom.comp
    { toFun := fun x => ⟨x.val, (mem_integral P _).mp x.property i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

omit [Algebra (RatFunc k) F] in
theorem coord_apply (i : ι) (x : integral P) :
    (coord P i x : (P i).localField) = algebraMap F (P i).localField x.val := rfl

include h in
theorem simultaneous_integral [Finite ι] (hp : Function.Injective P)
    (U : ∀ i, Set (P i).localIntegers)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ x : integral P, ∀ i, coord P i x ∈ U i := by
  obtain ⟨a, ha⟩ := simultaneous P h hp (fun i => Subtype.val '' U i)
    (fun i => (P i).localIntegers_open.isOpenMap_subtype_val _ (ho i))
    (fun i => (hne i).image _)
  choose b hb he using ha
  have hi : a ∈ integral P := by
    apply (mem_integral P _).mpr
    intro i
    apply ((P i).mem_localIntegers_iff a).mp
    rw [← he]
    exact (b i).property
  refine ⟨⟨a, hi⟩, fun i => ?_⟩
  have eq : coord P i ⟨a, hi⟩ = b i := Subtype.ext (he i).symm
  rw [eq]
  exact hb i


omit [Algebra (RatFunc k) F] in
theorem ideal_open (v : GlobalFunctionFieldPlace k F) (I : Ideal v.localIntegers)
    (hi : I ≠ ⊥) : IsOpen (I : Set v.localIntegers) := by
  obtain ⟨b, hb, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hb' : (b : v.localField) ≠ 0 := fun e => hne (Subtype.ext e)
  let m := Homeomorph.mulLeft₀ (b : v.localField) hb'
  let U : Set v.localIntegers := Subtype.val ⁻¹' (m '' (v.localIntegers : Set v.localField))
  have ho : IsOpen U :=
    (m.isOpenMap _ v.localIntegers_open).preimage continuous_subtype_val
  have hz : (0 : v.localIntegers) ∈ U := ⟨0, v.localIntegers.zero_mem, mul_zero _⟩
  apply I.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  apply Filter.mem_of_superset (ho.mem_nhds hz)
  rintro a ⟨c, hc, he⟩
  have eq : a = b * (⟨c, hc⟩ : v.localIntegers) := Subtype.ext he.symm
  rw [eq]
  exact Ideal.mul_mem_right _ _ hb

variable (I : ∀ i, Ideal (P i).localIntegers)

def reduction : integral P →ₐ[k] (∀ i, (P i).localIntegers ⧸ I i) :=
  AlgHom.pi (fun i => (Ideal.Quotient.mkₐ k (I i)).comp (coord P i))

omit [Algebra (RatFunc k) F] in
theorem reduction_apply (x : integral P) (i : ι) :
    reduction P I x i = Ideal.Quotient.mk (I i) (coord P i x) := rfl

include h in
theorem reduction_surjective [Finite ι] (hp : Function.Injective P)
    (hi : ∀ i, I i ≠ ⊥) : Function.Surjective (reduction P I) := by
  intro y
  have hex (i : ι) : ∃ a, Ideal.Quotient.mk (I i) a = y i :=
    Ideal.Quotient.mk_surjective (y i)
  choose a ha using hex
  let U := fun i => {b : (P i).localIntegers | b - a i ∈ I i}
  have ho (i : ι) : IsOpen (U i) :=
    (ideal_open (P i) (I i) (hi i)).preimage (continuous_id.sub (continuous_const (y := a i)))
  have hn (i : ι) : (U i).Nonempty := ⟨a i, by simp [U]⟩
  obtain ⟨x, hx⟩ := simultaneous_integral P h hp U ho hn
  refine ⟨x, funext fun i => ?_⟩
  rw [reduction_apply, ← ha, Ideal.Quotient.eq]
  exact hx i


include h in
theorem simultaneous_powers [Finite ι] (hp : Function.Injective P)
    (a : ∀ i, (P i).localIntegers) (n : ι → ℕ) :
    ∃ x : integral P, ∀ i, coord P i x - a i ∈
      IsLocalRing.maximalIdeal (P i).localIntegers ^ n i := by
  let J := fun i => IsLocalRing.maximalIdeal (P i).localIntegers ^ n i
  have hj (i : ι) : J i ≠ ⊥ := by
    obtain ⟨π, hπ, he⟩ := (P i).exists_uniformizer h
    unfold J
    rw [he, Ideal.span_singleton_pow, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ hπ.ne_zero
  obtain ⟨x, hx⟩ := reduction_surjective P h J hp hj
    (fun i => Ideal.Quotient.mk (J i) (a i))
  refine ⟨x, fun i => ?_⟩
  exact Ideal.Quotient.eq.mp (congrFun hx i)

include h in
theorem simultaneous_residues [Finite ι] (hp : Function.Injective P)
    (a : ∀ i, (P i).localResidueField) :
    ∃ x : integral P, ∀ i, IsLocalRing.residue (P i).localIntegers (coord P i x) = a i := by
  choose u hu using fun i => IsLocalRing.residue_surjective (a i)
  obtain ⟨x, hx⟩ := simultaneous_powers P h hp u (fun _ => 1)
  refine ⟨x, fun i => ?_⟩
  have e := hx i
  rw [pow_one] at e
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, hu] at e
  exact e


def diagonalUnits : Fˣ →* ∀ i, (P i).localFieldˣ :=
  MonoidHom.pi (fun i => Units.map (algebraMap F (P i).localField).toMonoidHom)

omit [Algebra (RatFunc k) F] in
theorem diagonalUnits_apply (x : Fˣ) (i : ι) :
    (diagonalUnits P x i).val = algebraMap F (P i).localField x.val := rfl

omit [Algebra (RatFunc k) F] in
theorem open_units (v : GlobalFunctionFieldPlace k F) :
    Topology.IsOpenEmbedding (Units.val : v.localFieldˣ → v.localField) := by
  refine ⟨Units.isEmbedding_val₀, ?_⟩
  convert! (isClosed_singleton (X := v.localField) (x := 0)).isOpen_compl
  ext
  exact isUnit_iff_ne_zero

include h in
theorem dense_diagonalUnits [Finite ι] (hp : Function.Injective P) :
    DenseRange (diagonalUnits P) := by
  let f := fun i => (Units.val : (P i).localFieldˣ → (P i).localField)
  have ho : Topology.IsOpenEmbedding (Pi.map f) :=
    Topology.IsOpenEmbedding.piMap (fun i => open_units (P i))
  intro x
  rw [mem_closure_iff]
  intro U hu hx
  obtain ⟨a, y, hy, he⟩ := (dense_diagonal P h hp).exists_mem_open
    (ho.isOpenMap _ hu) ⟨_, x, hx, rfl⟩
  refine ⟨y, hy, ?_⟩
  by_cases ha : a = 0
  · have hempty : IsEmpty ι := ⟨fun i => (y i).ne_zero (by
      exact (congrFun he i).trans (by rw [ha, map_zero]))⟩
    exact ⟨1, Subsingleton.elim _ _⟩
  · exact ⟨Units.mk0 a ha, ho.injective he.symm⟩


include h in
theorem character_trivial [Finite ι] (hp : Function.Injective P)
    {C : Type*} [Group C] (χ : (∀ i, (P i).localFieldˣ) →* C)
    (hc : IsOpen (χ.ker : Set (∀ i, (P i).localFieldˣ)))
    (hd : ∀ x : Fˣ, χ (diagonalUnits P x) = 1) : χ = 1 := by
  apply MonoidHom.ext
  intro x
  have ho := hc.preimage (continuous_id.mul (continuous_const (y := x⁻¹)))
  obtain ⟨a, ha⟩ := (dense_diagonalUnits P h hp).exists_mem_open ho
    ⟨x, by change x * x⁻¹ ∈ χ.ker; rw [mul_inv_cancel]; exact χ.ker.one_mem⟩
  change χ (diagonalUnits P a * x⁻¹) = 1 at ha
  rw [map_mul, hd, one_mul, map_inv, inv_eq_one] at ha
  exact ha

end Liuxiv.FunctionFieldWeakApproximation
end

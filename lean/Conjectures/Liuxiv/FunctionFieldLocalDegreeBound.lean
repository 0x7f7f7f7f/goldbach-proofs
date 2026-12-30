import Conjectures.Liuxiv.FunctionFieldWeakApproximation
import Conjectures.Liuxiv.FunctionFieldIdeleDivisor

/-!
# A simultaneous bound on local multiplicities

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7), pp. 7 and 9.
The one-ring lifting argument in GlobalFunctionFieldPlace is extended
to a homomorphism from any subalgebra of F to a product of local quotients.
-/

noncomputable section
namespace Liuxiv.FunctionFieldLocalDegreeBound

open Polynomial IntermediateField Module IsLocalRing
open FunctionFieldWeakApproximation FunctionFieldIdeleDivisor FunctionFieldIdeleTopology
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {R A : Type*} [CommRing R] [IsDomain R] [Algebra k R] [CommRing A] [Algebra k A]

/-- A polynomial relation lifts coefficient by coefficient because t maps to zero. -/
theorem coefficient_vanishing (f : R →ₐ[k] A) {t : R} (ht : f t = 0) (ht0 : t ≠ 0)
    {ι : Type*} {x : ι → R} (hx : LinearIndependent k (f ∘ x))
    (s : Finset ι) (p : ι → k[X]) (hp : ∑ i ∈ s, aeval t (p i) * x i = 0)
    (n : ℕ) (j : ι) (hj : j ∈ s) : (p j).coeff n = 0 := by
  have low (q : ι → k[X]) (hq : ∑ i ∈ s, aeval t (q i) * x i = 0) :
      ∀ i ∈ s, (q i).coeff 0 = 0 := by
    have red (a : k[X]) : f (aeval t a) = algebraMap k A (a.coeff 0) := by
      have he := congrArg (fun b => f (aeval t b)) (X_mul_divX_add a)
      simpa only [map_add, map_mul, aeval_X, aeval_C, ht, zero_mul, zero_add,
        AlgHom.commutes] using he.symm
    apply linearIndependent_iff'.mp hx s (fun i => (q i).coeff 0)
    simpa only [map_sum, map_mul, red, map_zero, Function.comp_apply, Algebra.smul_def]
      using congrArg f hq
  induction n generalizing p with
  | zero => exact low p hp j hj
  | succ n ih =>
    rw [← coeff_divX]
    apply ih (fun i => (p i).divX)
    apply mul_left_cancel₀ ht0
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hp
    have he : X * (p i).divX = p i := by
      simpa only [low p hp i hi, map_zero, add_zero] using X_mul_divX_add (p i)
    rw [← mul_assoc]
    exact congrArg (· * x i) (by simpa only [map_mul, aeval_X] using congrArg (aeval t) he)

theorem independent_lifts (S : Subalgebra k F) (f : S →ₐ[k] A)
    {t : S} (ht : f t = 0) (ht0 : t ≠ 0) {ι : Type*} {x : ι → S}
    (hx : LinearIndependent k (f ∘ x)) :
    LinearIndependent k⟮(t : F)⟯ (fun i => (x i : F)) := by
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin k {(t : F)}) k⟮(t : F)⟯).mp
  rw [linearIndependent_iff']
  intro s g hg j hj
  have hex (i : ι) : ∃ p : k[X], aeval (t : F) p = (g i : F) := by
    have he : (g i : F) ∈ (aeval (R := k) (t : F)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g i).property
    exact he
  choose p hp using hex
  have hrel : ∑ i ∈ s, aeval t (p i) * x i = 0 := by
    apply (show Function.Injective S.val from Subtype.val_injective)
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hg
    change (S.val (aeval t (p i))) * (x i : F) = _
    rw [← aeval_algHom_apply, Subalgebra.val_apply, hp]
    rfl
  have hzero : p j = 0 := by
    ext n
    exact (coefficient_vanishing f ht ht0 hx s p hrel n j hj).trans (coeff_zero n).symm
  apply Subtype.ext
  rw [← hp, hzero, map_zero]
  rfl


theorem finrank_bound (S : Subalgebra k F) (f : S →ₐ[k] A) (hf : Function.Surjective f)
    {t : S} (ht : f t = 0) (ht0 : t ≠ 0) [FiniteDimensional k⟮(t : F)⟯ F] :
    FiniteDimensional k A ∧ finrank k A ≤ finrank k⟮(t : F)⟯ F := by
  let b := Basis.ofVectorSpace k A
  choose x hx using fun i => hf (b i)
  have hi : LinearIndependent k (f ∘ x) := by
    simp only [Function.comp_def, hx]
    exact b.linearIndependent
  have hl := independent_lifts S f ht ht0 hi
  have := hl.finite
  let := Fintype.ofFinite (Basis.ofVectorSpaceIndex k A)
  exact ⟨b.finiteDimensional_of_finite,
    (finrank_eq_card_basis b).trans_le hl.fintype_card_le_finrank⟩

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
variable (v : GlobalFunctionFieldPlace k F)

include h in
theorem quotient_card (n : ℕ) :
    Nat.card (v.localIntegers ⧸ (maximalIdeal v.localIntegers ^ n : Ideal v.localIntegers)) =
      Nat.card k ^ (v.degree * n) := by
  have := v.localIntegers_dvr h
  rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime
    (IsDiscreteValuationRing.not_a_field _), Submodule.cardQuot_apply, pow_mul]
  exact congrArg (· ^ n) (v.localResidueField_card h)

include h in
theorem quotient_finite (n : ℕ) :
    Finite (v.localIntegers ⧸ (maximalIdeal v.localIntegers ^ n : Ideal v.localIntegers)) := by
  have : Finite k := h.1
  apply Nat.finite_of_card_ne_zero
  rw [quotient_card h]
  exact pow_ne_zero _ Nat.card_pos.ne'

include h in
theorem quotient_dimension (n : ℕ) :
    finrank k (v.localIntegers ⧸ (maximalIdeal v.localIntegers ^ n : Ideal v.localIntegers)) =
      v.degree * n := by
  have : Finite k := h.1
  have := quotient_finite h v n
  have e := quotient_card h v n
  rw [Module.natCard_eq_pow_finrank (K := k)] at e
  exact Nat.pow_right_injective (Finite.one_lt_card (α := k)) e


theorem mem_power_of_order (n : ℕ) (u : v.localFieldˣ) (a : v.localIntegers)
    (ha : a.val = u.val) (hn : (n : ℤ) ≤ ordAt h v u) :
    a ∈ maximalIdeal v.localIntegers ^ n := by
  induction n generalizing u a with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    let π := uniformizerAt h v
    have hp : ordAt h v π = 1 := ordAt_uniformizerAt h v
    let b : v.localIntegers := ⟨π.val, (ordAt_nonneg_iff h v π).mp (by omega)⟩
    have hb : b ∈ maximalIdeal v.localIntegers := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      exact (ordAt_pos_iff h v π).mp (by omega)
    let z := u / π
    have hz : (n : ℤ) ≤ ordAt h v z := by
      have e := ordAt_mul h v z π
      rw [show z * π = u from div_mul_cancel u π] at e
      omega
    let c : v.localIntegers := ⟨z.val, (ordAt_nonneg_iff h v z).mp (by omega)⟩
    have hc := ih z c rfl hz
    have he : a = c * b := by
      apply Subtype.ext
      exact ha.trans (congrArg Units.val (div_mul_cancel u π).symm)
    rw [he, pow_succ]
    exact Ideal.mul_mem_mul hc hb

variable {ι : Type*} [Fintype ι] (P : ι → GlobalFunctionFieldPlace k F)
variable (n : ι → ℕ)

include h in
theorem local_product_dimension :
    finrank k (∀ i, (P i).localIntegers ⧸
      (maximalIdeal (P i).localIntegers ^ n i : Ideal (P i).localIntegers)) =
      ∑ i, (P i).degree * n i := by
  have hf (i : ι) := quotient_finite h (P i) (n i)
  have hm (i : ι) : Module.Finite k ((P i).localIntegers ⧸
      (maximalIdeal (P i).localIntegers ^ n i : Ideal (P i).localIntegers)) :=
    Module.Finite.of_finite
  rw [finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => quotient_dimension h (P i) (n i)


theorem multiplicity_bound (hp : Function.Injective P)
    (x : Fˣ) (ht : Transcendental k x.val)
    (hn : ∀ i, (n i : ℤ) ≤ divisor h (diagonalUnitsEmbedding h x) (P i)) :
    ∑ i, (P i).degree * n i ≤ finrank k⟮x.val⟯ F := by
  let S := integral P
  let I := fun i => (maximalIdeal (P i).localIntegers ^ n i : Ideal (P i).localIntegers)
  let u := fun i => ideleGroupEquiv k F (diagonalUnitsEmbedding h x) (P i)
  have hx : x.val ∈ S := by
    apply (mem_integral P _).mpr
    intro i
    apply ((P i).mem_localIntegers_iff _).mp
    exact (ordAt_nonneg_iff h (P i) (u i)).mp ((Int.natCast_nonneg _).trans (hn i))
  let t : S := ⟨x.val, hx⟩
  have ht0 : t ≠ 0 := fun e => x.ne_zero (congrArg Subtype.val e)
  have hi (i : ι) : I i ≠ ⊥ := by
    have := (P i).localIntegers_dvr h
    exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _)
  have hsur := reduction_surjective P h I hp hi
  have he : reduction P I t = 0 := by
    funext i
    rw [reduction_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_power_of_order h (P i) (n i) (u i) _ rfl (hn i)
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  rw [← local_product_dimension h P n]
  exact (finrank_bound S _ hsur he ht0).2


/-- Every finite collection of zeros counts with its residue degree
and the full order of vanishing, with no separability hypothesis. -/
theorem zero_sum_le (x : Fˣ) (ht : Transcendental k x.val)
    (s : Finset (GlobalFunctionFieldPlace k F))
    (hs : ∀ w ∈ s, 0 ≤ divisor h (diagonalUnitsEmbedding h x) w) :
    ∑ w ∈ s, (w.degree : ℤ) * divisor h (diagonalUnitsEmbedding h x) w ≤
      (finrank k⟮x.val⟯ F : ℤ) := by
  let D := divisor h (diagonalUnitsEmbedding h x)
  let m := fun i : s => (D i.val).toNat
  have e (i : s) : (m i : ℤ) = D i.val := Int.toNat_of_nonneg (hs i.val i.property)
  have hm := multiplicity_bound h (fun i : s => i.val) m Subtype.val_injective x ht
    (fun i => (e i).le)
  have hc := (Nat.cast_le (α := ℤ)).mpr hm
  rw [Nat.cast_sum] at hc
  rw [← Finset.sum_coe_sort]
  refine le_trans (le_of_eq ?_) hc
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul, e]

theorem individual_bound (x : Fˣ) (ht : Transcendental k x.val)
    (hv : 0 ≤ divisor h (diagonalUnitsEmbedding h x) v) :
    (v.degree : ℤ) * divisor h (diagonalUnitsEmbedding h x) v ≤
      (finrank k⟮x.val⟯ F : ℤ) := by
  classical
  have e := zero_sum_le h x ht {v} (by simpa using hv)
  rwa [Finset.sum_singleton] at e

end Liuxiv.FunctionFieldLocalDegreeBound
end

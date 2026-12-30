import Conjectures.Liuxiv.FunctionFieldRiemannRochBounds

/-!
# Divisors of poles and independent rational functions of bounded growth

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.
This is one inequality towards the degree formula for principal ideles.
-/
noncomputable section
namespace Liuxiv.FunctionFieldPoleGrowth
open Polynomial IntermediateField Module
open FunctionFieldRiemannRochBounds FunctionFieldIdeleDivisor FunctionFieldIdeleDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem powers_independent {t : F} (ht : Transcendental k t) (N : ℕ) :
    LinearIndependent k (fun j : Fin N => t ^ j.val) := by
  have hi := (basisMonomials k).linearIndependent.map' (aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  simpa only [coe_basisMonomials, ← X_pow_eq_monomial, Function.comp_def,
    AlgHom.toLinearMap_apply, aeval_X_pow] using hi.comp (Fin.val : Fin N → ℕ) Fin.val_injective

theorem powers_times_independent {t : F} (ht : Transcendental k t)
    {ι : Type*} [Fintype ι] {b : ι → F} (hb : LinearIndependent k⟮t⟯ b) (N : ℕ) :
    LinearIndependent k (fun e : ι × Fin N => t ^ e.2.val * b e.1) := by
  let a : k⟮t⟯ := ⟨t, mem_adjoin_simple_self k t⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_prod_type] at hg
  let c : ι → k⟮t⟯ := fun i => ∑ j : Fin N, g (i, j) • a ^ j.val
  have hs : ∑ i, c i • b i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hg
    simp only [c, Finset.sum_smul, smul_assoc]
    rfl
  rintro ⟨i,j⟩
  have he := congrArg (algebraMap k⟮t⟯ F) ((Fintype.linearIndependent_iff.mp hb c hs) i)
  rw [map_zero] at he
  apply Fintype.linearIndependent_iff.mp (powers_independent ht N) (fun m => g (i,m)) _ j
  simpa only [c, map_sum, Algebra.smul_def, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply, show algebraMap k⟮t⟯ F a = t from rfl] using he


variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
variable (x y : Fˣ) (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def principalDivisor : GlobalFunctionFieldPlace k F →₀ ℤ :=
  divisor h (diagonalUnitsEmbedding h x)

theorem principal_one : principalDivisor h 1 = 0 := by
  rw [principalDivisor, map_one, divisor_one]

theorem principal_mul : principalDivisor h (x * y) =
    principalDivisor h x + principalDivisor h y := by
  rw [principalDivisor, map_mul, divisor_mul]
  rfl

theorem principal_inv : principalDivisor h x⁻¹ = -principalDivisor h x := by
  rw [principalDivisor, map_inv, divisor_inv]
  rfl

theorem principal_pow (n : ℕ) : principalDivisor h (x ^ n) = n • principalDivisor h x := by
  induction n with
  | zero => rw [pow_zero, principal_one, zero_smul]
  | succ n ih => rw [pow_succ, principal_mul, ih, succ_nsmul]

def poles : GlobalFunctionFieldPlace k F →₀ ℤ := -principalDivisor h x ⊔ 0

theorem poles_nonneg : 0 ≤ poles h x := le_sup_right

theorem poles_apply (v : GlobalFunctionFieldPlace k F) :
    poles h x v = max (-principalDivisor h x v) 0 := rfl

theorem principal_eq : principalDivisor h x = poles h x⁻¹ - poles h x := by
  ext v
  rw [Finsupp.sub_apply, poles_apply, poles_apply, principal_inv, Finsupp.neg_apply]
  omega

theorem poles_le_iff (hD : 0 ≤ D) :
    poles h x ≤ D ↔ x.val ∈ space h D := by
  rw [poles, sup_le_iff, and_iff_left hD, mem_space_unit]
  exact forall_congr' (fun _ => neg_le_iff_add_nonneg)

theorem mem_poles : x.val ∈ space h (poles h x) :=
  (poles_le_iff h x _ (poles_nonneg h x)).mp le_rfl

theorem mem_space_mul (hx : x.val ∈ space h D) (hy : y.val ∈ space h E) :
    (x*y).val ∈ space h (D + E) := by
  rw [mem_space_unit, map_mul, divisor_mul]
  intro w
  rw [Finsupp.add_apply, Finsupp.add_apply, add_add_add_comm]
  exact add_nonneg ((mem_space_unit h D x).mp hx w) ((mem_space_unit h E y).mp hy w)

theorem mem_space_pow (n : ℕ) (hx : x.val ∈ space h D) :
    (x ^ n).val ∈ space h (n • D) := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Units.val_one]
    exact (one_mem_space_iff h _).mpr le_rfl
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mem_space_mul h _ _ _ _ ih hx


/-- A single effective divisor suffices to contain any finite family. -/
theorem common_bound {ι : Type*} [Fintype ι] (b : ι → F) (hb : ∀ i, b i ≠ 0) :
    ∃ E : GlobalFunctionFieldPlace k F →₀ ℤ, 0 ≤ E ∧ ∀ i, b i ∈ space h E := by
  let u := fun i => Units.mk0 (b i) (hb i)
  refine ⟨∑ i, poles h (u i), Finset.sum_nonneg (fun i _ => poles_nonneg h _), ?_⟩
  intro i
  exact space_mono h _ _ (Finset.single_le_sum (f := fun j => poles h (u j))
    (fun j _ => poles_nonneg h _) (Finset.mem_univ i)) (mem_poles h (u i))

theorem powers_mul_bound (n N : ℕ) (hn : n ≤ N)
    (hy : y.val ∈ space h E) :
    x.val ^ n * y.val ∈ space h (E + N • poles h x) := by
  have eq := mem_space_mul h (x^n) y _ _ (mem_space_pow h x _ n (mem_poles h x)) hy
  rw [Units.val_mul, Units.val_pow_eq_pow_val, add_comm] at eq
  exact space_mono h _ _ (add_le_add le_rfl (nsmul_le_nsmul_left (poles_nonneg h x) hn)) eq

theorem ell_growth_of_independent (ht : Transcendental k x.val)
    {ι : Type*} [Fintype ι] {b : ι → F} (hb : LinearIndependent k⟮x.val⟯ b)
    (he : ∀ i, b i ∈ space h E) (N : ℕ) :
    Fintype.card ι * (N + 1) ≤ ell h (E + N • poles h x) := by
  have := space_finiteDimensional h (E + N • poles h x)
  let f : ι × Fin (N + 1) → space h (E + N • poles h x) :=
    fun e => ⟨x.val ^ e.2.val * b e.1, powers_mul_bound h x
      (Units.mk0 _ (hb.ne_zero e.1)) E _ _ (Nat.le_of_lt_succ e.2.isLt) (he e.1)⟩
  have hi : LinearIndependent k f := LinearIndependent.of_comp
    (space h (E + N • poles h x)).subtype (powers_times_independent ht hb (N+1))
  simpa only [Fintype.card_prod, Fintype.card_fin, ell] using hi.fintype_card_le_finrank

theorem ell_growth (ht : Transcendental k x.val) :
    ∃ E : GlobalFunctionFieldPlace k F →₀ ℤ, 0 ≤ E ∧
      ∀ N : ℕ, finrank k⟮x.val⟯ F * (N+1) ≤ ell h (E + N • poles h x) := by
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  let b := finBasis k⟮x.val⟯ F
  obtain ⟨E, he, hb⟩ := common_bound h b b.ne_zero
  refine ⟨E, he, fun N => ?_⟩
  simpa only [Fintype.card_fin] using ell_growth_of_independent h x E ht b.linearIndependent hb N


/-- A transcendent element has at least as much pole degree as
the whole field degree over the subfield it generates. -/
theorem finrank_le_weighted_poles (ht : Transcendental k x.val) :
    (finrank k⟮x.val⟯ F : ℤ) ≤ weighted (poles h x) := by
  obtain ⟨E, _, he⟩ := ell_growth h x ht
  let N := ell h E + 1
  have ha := ell_add_effective_le h E _ (nsmul_nonneg (poles_nonneg h x) N)
  rw [map_nsmul, nsmul_eq_mul] at ha
  have hb := (Nat.cast_le (α := ℤ)).mpr (he N)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_comm _ (N : ℤ)] at hb
  by_contra! hlt
  have hc := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) (Int.natCast_nonneg N)
  rw [mul_add, mul_one] at hc
  have hd : (N : ℤ) = ell h E + (1 : ℤ) := by simp [N]
  omega

theorem poles_degree_pos (ht : Transcendental k x.val) :
    0 < weighted (poles h x) := by
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  exact lt_of_lt_of_le (Int.natCast_pos.mpr finrank_pos) (finrank_le_weighted_poles h x ht)

end Liuxiv.FunctionFieldPoleGrowth
end

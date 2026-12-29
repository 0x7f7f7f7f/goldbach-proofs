import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Primitive

noncomputable section
open scoped Classical
namespace ACG.RotateTrace

variable {ι : Type}

def invariant (K : Type) [Field K] (n : ℕ) (ρ : ℕ → ι → ι) : Submodule K (ι → K) :=
  LinearMap.ker ((LinearMap.id : (ι → K) →ₗ[K] (ι → K)) -
    sgn K n • LinearMap.funLeft K K (ρ 1))

theorem mem_invariant {K : Type} [Field K] {n : ℕ} {ρ : ℕ → ι → ι} {f : ι → K} :
    f ∈ invariant K n ρ ↔ ∀ x, f x = sgn K n * f (ρ 1 x) := by
  rw [invariant, LinearMap.mem_ker]
  constructor
  · intro h x
    exact sub_eq_zero.mp (congrFun h x)
  · intro h
    funext x
    exact sub_eq_zero.mpr (h x)

private def average (K : Type) [Field K] (n : ℕ) (ρ : ℕ → ι → ι) :
    (ι → K) →ₗ[K] (ι → K) :=
  (n : K)⁻¹ • ∑ j ∈ Finset.range n, sgn K n ^ j • LinearMap.funLeft K K (ρ j)

private theorem average_apply (K : Type) [Field K] (n : ℕ) (ρ : ℕ → ι → ι)
    (f : ι → K) (x : ι) :
    average K n ρ f x = (n : K)⁻¹ * ∑ j ∈ Finset.range n, sgn K n ^ j * f (ρ j x) := by
  simp only [average, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply]

private theorem average_proj (K : Type) [Field K] [CharZero K] {n : ℕ} {ρ : ℕ → ι → ι}
    (hn : 0 < n) (h0 : ∀ x, ρ 0 x = x) (hs : ∀ j x, ρ (j+1) x = ρ j (ρ 1 x))
    (he : ∀ x, ρ n x = x) : LinearMap.IsProj (invariant K n ρ) (average K n ρ) := by
  constructor
  · intro f
    rw [mem_invariant]
    intro x
    rw [average_apply, average_apply, mul_left_comm (sgn K n), Finset.mul_sum _ _ (sgn K n)]
    let a (j : ℕ) := sgn K n ^ j * f (ρ j x)
    have h := (Finset.sum_range_succ a n).symm.trans (Finset.sum_range_succ' a n)
    have hx : a n = a 0 := by simp only [a, he, h0, sgn_pow, pow_zero]
    rw [hx] at h
    have ht := add_right_cancel h
    apply congrArg ((n : K)⁻¹ * ·)
    refine ht.trans (Finset.sum_congr rfl ?_)
    intro j _
    dsimp only [a]
    rw [pow_succ', hs j x, mul_assoc]
  · intro f hf
    have hr := mem_invariant.mp hf
    have hv (j : ℕ) (x : ι) : sgn K n ^ j * f (ρ j x) = f x := by
      induction j generalizing x with
      | zero => simp only [pow_zero, h0, one_mul]
      | succ j ih => rw [pow_succ', hs, mul_assoc, ih, ← hr x]
    funext x
    simp only [average_apply, hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _

private theorem pull_trace (K : Type) [Field K] [Fintype ι] (r : ι → ι) :
    LinearMap.trace K (ι → K) (LinearMap.funLeft K K r) = (Nat.card {x : ι // r x = x} : K) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearMap.funLeft_apply, Pi.single_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_boole]

private theorem trace_formula (K : Type) [Field K] [CharZero K] [Finite ι]
    {n : ℕ} {ρ : ℕ → ι → ι} (hn : 0 < n) (h0 : ∀ x, ρ 0 x = x)
    (hs : ∀ j x, ρ (j+1) x = ρ j (ρ 1 x)) (he : ∀ x, ρ n x = x) :
    (n : ℝ) * (Module.finrank K (invariant K n ρ) : ℝ) =
      ∑ j ∈ Finset.range n, sgn ℝ n ^ j * (Nat.card {x : ι // ρ j x = x} : ℝ) := by
  let := Fintype.ofFinite ι
  have ht := (average_proj K hn h0 hs he).trace
  simp only [average, map_smul, map_sum, smul_eq_mul, pull_trace] at ht
  have hi : (n : ℤ) * (Module.finrank K (invariant K n ρ) : ℤ) =
      ∑ j ∈ Finset.range n, ((-1 : ℤ) ^ (n-1)) ^ j * (Nat.card {x : ι // ρ j x = x} : ℤ) := by
    apply Int.cast_injective (α := K)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← ht, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    rfl
  simpa only [sgn, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using congrArg (fun z : ℤ => (z : ℝ)) hi

theorem invariant_bound (K : Type) [Field K] [CharZero K] [Finite ι]
    {n B : ℕ} {ρ : ℕ → ι → ι} (hn : 0 < n) (h0 : ∀ x, ρ 0 x = x)
    (hs : ∀ j x, ρ (j+1) x = ρ j (ρ 1 x)) (he : ∀ x, ρ n x = x)
    (hbound : ∀ i, 0 < i → i < n → Nat.card {x : ι // ρ i x = x} ≤ B) :
    |(n : ℝ) * (Module.finrank K (invariant K n ρ) : ℝ) - (Nat.card ι : ℝ)| ≤
      (n : ℝ) * (B : ℝ) := by
  let := Fintype.ofFinite ι
  let f (j : ℕ) := sgn ℝ n ^ j * (Nat.card {x : ι // ρ j x = x} : ℝ)
  have hz : f 0 = (Nat.card ι : ℝ) := by
    simp [f, Nat.card_eq_fintype_card, Fintype.card_subtype, h0]
  rw [trace_formula K hn h0 hs he, ← Finset.sum_erase_add _ f (Finset.mem_range.mpr hn),
    hz, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle (j) (hj : j ∈ (Finset.range n).erase 0) : |f j| ≤ (B : ℝ) := by
    obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hj
    have hb := hbound j (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hlt)
    simpa [f, sgn, abs_mul, abs_pow] using hb
  refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact (Finset.card_erase_le ..).trans (Finset.card_range n).le

end ACG.RotateTrace

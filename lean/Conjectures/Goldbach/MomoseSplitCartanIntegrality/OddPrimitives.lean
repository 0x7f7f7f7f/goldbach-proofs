import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.OddPrimitives in the Goldbach archive (Apache-2.0).

section OddPrimitive

/-!
The local argument in §8 of InertAll, with the coefficient formula (7) of §5.2.
Index zero denotes the coefficient of dT, so row n represents the operator
T_{n+1}. The place p and the prime level q may coincide.
-/

noncomputable section

namespace OddPrimitive

variable {p : ℕ} [hp : Fact p.Prime]
variable {a : ℕ → ℚ_[p]} {T : ℚ_[p]} {C : ℝ}

def term (a : ℕ → ℚ_[p]) (T : ℚ_[p]) (n : ℕ) : ℚ_[p] :=
  a n * T ^ (n + 1) / ((n : ℚ_[p]) + 1)

def primitive (a : ℕ → ℚ_[p]) (T : ℚ_[p]) : ℚ_[p] :=
  ∑' n, term a T n

@[simp] theorem primitive_zero (a : ℕ → ℚ_[p]) : primitive a 0 = 0 := by
  simp [primitive, term]

/- The inverse denominator costs at most p^v ≤ n+1 ≤ 2^n. -/
private theorem norm_inv_succ_le (n : ℕ) :
    ‖((n : ℚ_[p]) + 1)⁻¹‖ ≤ (2 : ℝ) ^ n := by
  have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : p ^ multiplicity p (n + 1) ≤ 2 ^ n :=
    (Nat.le_of_dvd (Nat.succ_pos n) (pow_multiplicity_dvd p (n + 1))).trans
      (Nat.succ_le_of_lt n.lt_two_pow_self)
  rw [← Nat.cast_add_one, norm_inv, Padic.norm_eq_zpow_neg_valuation hn,
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast hpow

private theorem two_mul_norm_lt_one (hp2 : 2 < p) (hT : ‖T‖ < 1) :
    2 * ‖T‖ < 1 := by
  have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one T 0).mp (by simpa using hT)
  rw [zero_sub, zpow_neg, zpow_one] at h
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_lt ?_
  rw [mul_inv_lt_iff₀ (by linarith : (0 : ℝ) < p), one_mul]
  exact hpR

theorem norm_term_le (ha : ∀ i, ‖a i‖ ≤ C) (T : ℚ_[p]) (n : ℕ) :
    ‖term a T n‖ ≤ C * ‖T‖ * (2 * ‖T‖) ^ n := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha n)
  rw [term, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ C * ‖T‖ ^ (n + 1) * (2 : ℝ) ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (ha n) (by positivity))
        (norm_inv_succ_le (p := p) n) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ac_rfl

theorem summable_term (hp2 : 2 < p) (ha : ∀ i, ‖a i‖ ≤ C) (hT : ‖T‖ < 1) :
    Summable (term a T) := by
  have hr : 0 ≤ 2 * ‖T‖ := by positivity
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr (two_mul_norm_lt_one hp2 hT)).mul_left (C * ‖T‖))
    (norm_term_le ha T)

/-- A first coefficient of maximal norm suffices, with no rescaling of the sum. -/
theorem norm_primitive_of_max (hp2 : 2 < p) (h0 : a 0 ≠ 0)
    (ha : ∀ i, ‖a i‖ ≤ ‖a 0‖) (hT : ‖T‖ < 1) :
    ‖primitive a T‖ = ‖a 0‖ * ‖T‖ := by
  by_cases hT0 : T = 0
  · simp [hT0]
  have hmain : ‖term a T 0‖ = ‖a 0‖ * ‖T‖ := by simp [term, norm_mul]
  have htail : ‖∑' n : ℕ, term a T (n + 1)‖ < ‖term a T 0‖ := by
    rw [hmain]
    have hpos := mul_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr hT0)
    have hr := two_mul_norm_lt_one hp2 hT
    have hr0 : 0 ≤ 2 * ‖T‖ := by positivity
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_right hpos hr)
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
    exact (norm_term_le ha T (n + 1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hr0 hr.le (Nat.succ_ne_zero n)) hpos.le)
  rw [primitive, (summable_term hp2 ha hT).tsum_eq_zero_add,
    Padic.add_eq_max_of_ne htail.ne', max_eq_left htail.le, hmain]

/-- The integral of a bounded integral differential with unit constant term
converges on the whole open unit disk and preserves distance to zero. -/
theorem summable_and_norm_primitive (hp2 : 2 < p) (ha : ∀ i, ‖a i‖ ≤ 1)
    (h0 : ‖a 0‖ = 1) (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => a n * T ^ (n + 1) / ((n : ℚ_[p]) + 1)) ∧
      ‖∑' n : ℕ, a n * T ^ (n + 1) / ((n : ℚ_[p]) + 1)‖ = ‖T‖ := by
  have hn : a 0 ≠ 0 := norm_pos_iff.mp (by rw [h0]; exact zero_lt_one)
  have hm : ∀ i, ‖a i‖ ≤ ‖a 0‖ := by rw [h0]; exact ha
  refine ⟨summable_term hp2 ha hT, ?_⟩
  change ‖primitive a T‖ = ‖T‖
  rw [norm_primitive_of_max hp2 hn hm hT, h0, one_mul]

theorem primitive_eq_zero_iff (hp2 : 2 < p) (ha : ∀ i, ‖a i‖ ≤ 1)
    (h0 : ‖a 0‖ = 1) (hT : ‖T‖ < 1) : primitive a T = 0 ↔ T = 0 := by
  have he : ‖primitive a T‖ = ‖T‖ := (summable_and_norm_primitive hp2 ha h0 hT).2
  rw [← norm_eq_zero, he, norm_eq_zero]

theorem bounded_of_common_denominator {d : ℚ_[p]} (hd : d ≠ 0)
    (ha : ∀ i, ‖d * a i‖ ≤ 1) : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C := by
  refine ⟨1 / ‖d‖, fun i => (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr ?_⟩
  rw [mul_comm, ← norm_mul]
  exact ha i

/-- Discreteness gives a single maximizing index, independent of the argument T. -/
theorem exists_norm_max (ha : ∃ i, a i ≠ 0) (hb : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    ∃ n, a n ≠ 0 ∧ ∀ i, ‖a i‖ ≤ ‖a n‖ := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt B hp1
  let P : ℤ → Prop := fun k => ∃ i, a i ≠ 0 ∧ -(a i).valuation = k
  have hbd : ∃ b : ℤ, ∀ k, P k → k ≤ b := by
    refine ⟨(r : ℤ), ?_⟩
    rintro k ⟨i, hi, rfl⟩
    rw [← zpow_le_zpow_iff_right₀ hp1, ← Padic.norm_eq_zpow_neg_valuation hi, zpow_natCast]
    exact (hB i).trans hr.le
  obtain ⟨k, ⟨n, hn, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd hbd ⟨_, j, hj, rfl⟩
  refine ⟨n, hn, fun i => ?_⟩
  by_cases hi : a i = 0
  · rw [hi, norm_zero]
    exact norm_nonneg _
  rw [Padic.norm_eq_zpow_neg_valuation hi, Padic.norm_eq_zpow_neg_valuation hn,
    zpow_le_zpow_iff_right₀ hp1]
  exact hmax _ ⟨i, hi, rfl⟩

/-- An integral power of the prime gives a rational scaling factor even
for coefficients in the completion. -/
theorem normalize_at_max {n : ℕ} (hn : a n ≠ 0) (hm : ∀ i, ‖a i‖ ≤ ‖a n‖) :
    ∃ k : ℤ, (∀ i, ‖(p : ℚ_[p]) ^ k * a i‖ ≤ 1) ∧ ‖(p : ℚ_[p]) ^ k * a n‖ = 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  let k := -(a n).valuation
  have hu : ‖(p : ℚ_[p]) ^ k‖ * ‖a n‖ = 1 := by
    rw [Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hn]
    change (p : ℝ) ^ (-k) * (p : ℝ) ^ k = 1
    rw [zpow_neg, inv_mul_cancel₀ (zpow_pos hp0 k).ne']
  refine ⟨k, fun i => ?_, by rw [norm_mul, hu]⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hm i) (norm_nonneg _)).trans hu.le

/-- Every finite integer linear combination satisfies the original bound. -/
theorem norm_le_of_mem_span (ha : ∀ i, ‖a i‖ ≤ C) {x : ℚ_[p]}
    (hx : x ∈ Submodule.span ℤ (Set.range a)) : ‖x‖ ≤ C := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ha i
  | zero =>
    rw [norm_zero]
    exact (norm_nonneg _).trans (ha 0)
  | add x y _ _ hx hy => exact (Padic.nonarchimedean x y).trans (max_le hx hy)
  | smul z x _ hx =>
    rw [zsmul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x) (Padic.norm_int_le_one (p := p) z)).trans hx

/-- The abstract Hecke argument only needs the first coefficient identity and
integer linear combinations. One row works at every nonzero point in the disk. -/
theorem exists_row_primitive_ne_zero (hp2 : 2 < p) (ha : ∃ i, a i ≠ 0)
    (hb : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) (H : ℕ → ℕ → ℚ_[p])
    (hfirst : ∀ n, H n 0 = a n)
    (hspan : ∀ n m, H n m ∈ Submodule.span ℤ (Set.range a)) :
    ∃ n, ∀ T : ℚ_[p], T ≠ 0 → ‖T‖ < 1 →
      Summable (term (H n) T) ∧ ‖primitive (H n) T‖ = ‖a n‖ * ‖T‖ ∧
        primitive (H n) T ≠ 0 := by
  obtain ⟨n, hn, hm⟩ := exists_norm_max ha hb
  have h0 : H n 0 ≠ 0 := by rw [hfirst]; exact hn
  have hbound : ∀ m, ‖H n m‖ ≤ ‖H n 0‖ := by
    intro m
    rw [hfirst]
    exact norm_le_of_mem_span hm (hspan n m)
  refine ⟨n, fun T hT0 hT => ?_⟩
  have he := norm_primitive_of_max hp2 h0 hbound hT
  rw [hfirst] at he
  refine ⟨summable_term hp2 hbound hT, he, norm_pos_iff.mp ?_⟩
  rw [he]
  exact mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hT0)

/-- Formula (7) at prime level q, with both indices shifted by one. -/
def hecke (q : ℕ) (a : ℕ → ℚ_[p]) (n m : ℕ) : ℚ_[p] :=
  ∑ d ∈ (Nat.gcd (n + 1) (m + 1)).divisors.filter (fun d => ¬ q ∣ d),
    d • a ((n + 1) * (m + 1) / d ^ 2 - 1)

theorem hecke_first {q : ℕ} (hq : q.Prime) (a : ℕ → ℚ_[p]) (n : ℕ) :
    hecke q a n 0 = a n := by
  simp [hecke, Nat.gcd_one_right, Nat.divisors_one, Finset.filter_singleton, hq.not_dvd_one]

theorem hecke_mem_span (q : ℕ) (a : ℕ → ℚ_[p]) (n m : ℕ) :
    hecke q a n m ∈ Submodule.span ℤ (Set.range a) := by
  unfold hecke
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [← natCast_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem hecke_of_unit (hp2 : 2 < p) {q n : ℕ} (hq : q.Prime)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hn : ‖a n‖ = 1) (hT : ‖T‖ < 1) :
    Summable (term (hecke q a n) T) ∧ ‖primitive (hecke q a n) T‖ = ‖T‖ := by
  have h0 : ‖hecke q a n 0‖ = 1 := by rw [hecke_first hq, hn]
  exact summable_and_norm_primitive hp2
    (fun m => norm_le_of_mem_span ha (hecke_mem_span q a n m)) h0 hT

theorem exists_hecke_primitive_ne_zero (hp2 : 2 < p) {q : ℕ} (hq : q.Prime)
    (ha : ∃ i, a i ≠ 0) (hb : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    ∃ n, ∀ T : ℚ_[p], T ≠ 0 → ‖T‖ < 1 →
      Summable (term (hecke q a n) T) ∧ ‖primitive (hecke q a n) T‖ = ‖a n‖ * ‖T‖ ∧
        primitive (hecke q a n) T ≠ 0 :=
  exists_row_primitive_ne_zero hp2 ha hb (hecke q a) (hecke_first hq a) (hecke_mem_span q a)

/-- The vanishing in (17) at one nonzero parameter forces every coefficient to vanish. -/
theorem eq_zero_of_hecke_vanishing (hp2 : 2 < p) {q : ℕ} (hq : q.Prime)
    {d : ℚ_[p]} (hd : d ≠ 0) (ha : ∀ i, ‖d * a i‖ ≤ 1)
    (hT0 : T ≠ 0) (hT : ‖T‖ < 1) (hvan : ∀ n, primitive (hecke q a n) T = 0) :
    a = 0 := by
  funext i
  change a i = 0
  by_contra hi
  obtain ⟨n, hn⟩ := exists_hecke_primitive_ne_zero (a := a) hp2 hq ⟨i, hi⟩
    (bounded_of_common_denominator hd ha)
  exact (hn T hT0 hT).2.2 (hvan n)

end OddPrimitive

end
end OddPrimitive

section PrincipalPartPadic

/-!
The orthogonal space over a completion. The level q and the place ℓ may
coincide. With c initial coefficients only the rows T₁ through T_c are needed.
-/

noncomputable section

open scoped LaurentSeries

namespace PrincipalPart

variable {F : Set ℚ⸨X⸩} {c : ℕ}

theorem cast_orthogonal (K : Type*) [Field K] [CharZero K] {a : ℕ → ℚ}
    (ha : a ∈ orthogonal F ℚ) : (fun i => (a i : K)) ∈ orthogonal F K := by
  refine mem_orthogonal.mpr fun f hf => ?_
  have h := congrArg (Rat.castHom K) (mem_orthogonal.mp ha f hf)
  simp only [pair, Finsupp.sum, map_sum, map_mul, map_zero, Rat.cast_id] at h
  exact h

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem HasPoles.norm_clear_denominator (hF : HasPoles F c) {a : ℕ → ℚ}
    (ha : a ∈ orthogonal F ℚ) (i : ℕ) :
    ‖(denominator a c : ℚ_[ℓ]) * (a i : ℚ_[ℓ])‖ ≤ 1 := by
  obtain ⟨z, hz⟩ := Subring.mem_bot.mp (hF.clear_denominator ha i)
  have he := congrArg (fun x : ℚ => (x : ℚ_[ℓ])) hz
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at he
  rw [← he]
  exact Padic.norm_int_le_one z

variable {a : ℕ → ℚ_[ℓ]}

/-- A bound on the initial segment is already a global bound. -/
theorem HasPoles.norm_le (hF : HasPoles F c) (ha : a ∈ orthogonal F ℚ_[ℓ])
    {C : ℝ} (hC : 0 ≤ C) (hinit : ∀ j < c, ‖a j‖ ≤ C) (i : ℕ) : ‖a i‖ ≤ C := by
  refine hF.propagate ha (fun x => ‖x‖ ≤ C) (by rwa [norm_zero]) ?_ ?_ hinit i
  · exact fun x y hx hy => (Padic.nonarchimedean x y).trans (max_le hx hy)
  · intro z x hx
    rw [zsmul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x) (Padic.norm_int_le_one (p := ℓ) z)).trans hx

theorem HasPoles.bounded (hF : HasPoles F c) (ha : a ∈ orthogonal F ℚ_[ℓ]) :
    ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C := by
  refine ⟨∑ i ∈ Finset.range c, ‖a i‖,
    hF.norm_le ha (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_⟩
  intro j hj
  exact Finset.single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr hj)

/-- The maximizing index can be chosen before the first monic relation. -/
theorem HasPoles.exists_norm_max (hF : HasPoles F c) (ha : a ∈ orthogonal F ℚ_[ℓ])
    (hne : ∃ i, a i ≠ 0) :
    ∃ n < c, a n ≠ 0 ∧ ∀ i, ‖a i‖ ≤ ‖a n‖ := by
  obtain ⟨i, hi⟩ := hne
  have hc : c ≠ 0 := by
    intro hc
    exact hi (congrFun (hF.eq_zero ha (by intro j hj; omega)) i)
  obtain ⟨n, hn, hm⟩ := Finset.exists_max_image (Finset.range c) (fun j => ‖a j‖)
    (Finset.nonempty_range_iff.mpr hc)
  have hb := hF.norm_le ha (norm_nonneg (a n)) (fun j hj => hm j (Finset.mem_range.mpr hj))
  exact ⟨n, Finset.mem_range.mp hn, norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le (hb i)), hb⟩

/-- Rational normalization, also for a sequence initially defined over ℚ_ℓ. -/
theorem HasPoles.normalize (hF : HasPoles F c) (ha : a ∈ orthogonal F ℚ_[ℓ])
    (hne : ∃ i, a i ≠ 0) :
    ∃ n < c, ∃ k : ℤ, (∀ i, ‖(ℓ : ℚ_[ℓ]) ^ k * a i‖ ≤ 1) ∧
      ‖(ℓ : ℚ_[ℓ]) ^ k * a n‖ = 1 := by
  obtain ⟨n, hn, hne', hm⟩ := hF.exists_norm_max ha hne
  exact ⟨n, hn, OddPrimitive.normalize_at_max hne' hm⟩

open OddPrimitive

/-- In the zero-based convention the chosen operator is T_(n+1), n < c. -/
theorem HasPoles.exists_hecke_primitive_ne_zero (hF : HasPoles F c)
    (ha : a ∈ orthogonal F ℚ_[ℓ]) (hne : ∃ i, a i ≠ 0)
    (hℓ : 2 < ℓ) {q : ℕ} (hq : q.Prime) :
    ∃ n < c, ∀ T : ℚ_[ℓ], T ≠ 0 → ‖T‖ < 1 →
      Summable (term (hecke q a n) T) ∧ ‖primitive (hecke q a n) T‖ = ‖a n‖ * ‖T‖ ∧
        primitive (hecke q a n) T ≠ 0 := by
  obtain ⟨n, hn, hne', hm⟩ := hF.exists_norm_max ha hne
  have h0 : hecke q a n 0 ≠ 0 := by rw [hecke_first hq]; exact hne'
  have hb : ∀ m, ‖hecke q a n m‖ ≤ ‖hecke q a n 0‖ := by
    intro m
    rw [hecke_first hq]
    exact norm_le_of_mem_span hm (hecke_mem_span q a n m)
  refine ⟨n, hn, fun T hT0 hT => ?_⟩
  have he := norm_primitive_of_max hℓ h0 hb hT
  rw [hecke_first hq] at he
  refine ⟨summable_term hℓ hb hT, he, norm_pos_iff.mp ?_⟩
  rw [he]
  exact mul_pos (norm_pos_iff.mpr hne') (norm_pos_iff.mpr hT0)

theorem HasPoles.eq_zero_of_hecke_vanishing (hF : HasPoles F c)
    (ha : a ∈ orthogonal F ℚ_[ℓ]) (hℓ : 2 < ℓ) {q : ℕ} (hq : q.Prime)
    {T : ℚ_[ℓ]} (hT0 : T ≠ 0) (hT : ‖T‖ < 1)
    (hvan : ∀ n < c, primitive (hecke q a n) T = 0) : a = 0 := by
  funext i
  change a i = 0
  by_contra hi
  obtain ⟨n, hn, h⟩ := hF.exists_hecke_primitive_ne_zero ha ⟨i, hi⟩ hℓ hq
  exact (h T hT0 hT).2.2 (hvan n hn)

end PrincipalPart

end
end PrincipalPartPadic

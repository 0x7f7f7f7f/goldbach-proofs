import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DivisionTheorem in the Goldbach archive (Apache-2.0).

section DiskDivisionBasic

/-! Closed-disk Gauss bounds and the two parts of division by a monomial. -/

noncomputable section

open PowerSeries Filter Topology

namespace DiskDivision

variable {K : Type*} [NormedField K]

def size (ρ : ℝ) (f : PowerSeries K) : ℝ :=
  gaussNorm (fun a : K => ‖a‖) ρ f

/-- A Gauss bound includes decay on the boundary, even for radii outside the value group. -/
structure Bound (ρ : ℝ) (f : PowerSeries K) (B : ℝ) : Prop where
  pos : 0 < ρ
  restricted : IsRestricted ρ f
  le : ∀ i : ℕ, ‖coeff i f‖ * ρ ^ i ≤ B

variable {ρ A B : ℝ} {f g : PowerSeries K}

theorem Bound.nonneg (hf : Bound ρ f B) : 0 ≤ B := by
  exact (norm_nonneg (coeff 0 f)).trans (by simpa only [pow_zero, mul_one] using hf.le 0)

theorem Bound.mono (hf : Bound ρ f A) (h : A ≤ B) : Bound ρ f B :=
  ⟨hf.pos, hf.restricted, fun i => (hf.le i).trans h⟩

theorem Bound.of_restricted (hρ : 0 < ρ) (hf : IsRestricted ρ f) :
    Bound ρ f (size ρ f) :=
  ⟨hρ, hf, le_gaussNorm (fun a : K => ‖a‖) ρ f
    ((isRestricted_iff ρ f).mp hf).bddAbove_range_of_cofinite⟩

theorem Bound.size_le (hf : Bound ρ f B) : size ρ f ≤ B := by
  rw [size, gaussNorm_eq]
  exact ciSup_le hf.le

theorem Bound.coeff_le (hf : Bound ρ f B) (i : ℕ) : ‖coeff i f‖ ≤ B / ρ ^ i :=
  (le_div_iff₀ (pow_pos hf.pos i)).mpr (hf.le i)

theorem Bound.eq_zero (hf : Bound ρ f 0) : f = 0 := by
  ext i
  rw [map_zero, ← norm_le_zero_iff]
  simpa only [zero_div] using hf.coeff_le i

theorem Bound.zero (hρ : 0 < ρ) : Bound ρ (0 : PowerSeries K) 0 :=
  ⟨hρ, isRestricted_zero ρ, fun i => by simp⟩

theorem Bound.const (hρ : 0 < ρ) (a : K) : Bound ρ (C a) ‖a‖ := by
  refine ⟨hρ, isRestricted_C ρ a, fun i => ?_⟩
  by_cases hi : i = 0
  · simp [hi]
  · simp [coeff_C, hi]

theorem Bound.one (hρ : 0 < ρ) : Bound ρ (1 : PowerSeries K) 1 := by
  simpa only [map_one, norm_one] using Bound.const hρ (1 : K)

theorem Bound.of_bounded (hρ : 0 < ρ) (hρ₁ : ρ < 1) (h : ∀ i, ‖coeff i f‖ ≤ B) :
    Bound ρ f B := by
  have hb (i : ℕ) := mul_le_mul_of_nonneg_right (h i) (pow_nonneg hρ.le i)
  refine ⟨hρ, (isRestricted_iff' ρ f).mpr ?_, fun i => (hb i).trans ?_⟩
  · refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le i)) hb ?_
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).const_mul B
  · exact mul_le_of_le_one_right ((norm_nonneg _).trans (h i)) (pow_le_one₀ hρ.le hρ₁.le)

theorem Bound.neg (hf : Bound ρ f B) : Bound ρ (-f) B :=
  ⟨hf.pos, hf.restricted.neg, fun i => by rw [map_neg, norm_neg]; exact hf.le i⟩

theorem restricted_poly (ρ : ℝ) (P : Polynomial K) :
    IsRestricted ρ (P : PowerSeries K) := by
  apply (isRestricted_iff' ρ _).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop P.natDegree] with i hi
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hi, norm_zero, zero_mul]

theorem Bound.truncate (hf : Bound ρ f B) (L : ℕ) :
    Bound ρ (trunc L f : PowerSeries K) B := by
  refine ⟨hf.pos, restricted_poly _ _, fun i => ?_⟩
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · exact hf.le i
  · rw [norm_zero, zero_mul]
    exact hf.nonneg

/-- Remove the first L coefficients and shift the tail back to degree zero. -/
def high (L : ℕ) : PowerSeries K →+ PowerSeries K where
  toFun f := PowerSeries.mk fun i => coeff (i + L) f
  map_zero' := by ext i; rw [coeff_mk, map_zero, map_zero]
  map_add' f g := by ext i; rw [coeff_mk, map_add, map_add, coeff_mk, coeff_mk]

@[simp] theorem coeff_high (L i : ℕ) (f : PowerSeries K) :
    coeff i (high L f) = coeff (i + L) f := by
  change coeff i (PowerSeries.mk fun j => coeff (j + L) f) = _
  rw [coeff_mk]

@[simp] theorem high_zero (f : PowerSeries K) : high 0 f = f := by
  ext i
  rw [coeff_high, Nat.add_zero]

theorem split_eq (L : ℕ) (f : PowerSeries K) :
    f = X ^ L * high L f + (trunc L f : PowerSeries K) :=
  eq_X_pow_mul_shift_add_trunc L f

theorem Bound.tail (hf : Bound ρ f B) (L : ℕ) :
    Bound ρ (high L f) (B / ρ ^ L) := by
  refine ⟨hf.pos, (isRestricted_iff' ρ _).mpr ?_, fun i => ?_⟩
  · have ht := (((isRestricted_iff' ρ f).mp hf.restricted).comp
      (tendsto_add_atTop_nat L)).div_const (ρ ^ L)
    simpa only [Function.comp_apply, coeff_high, pow_add, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero L hf.pos.ne'), zero_div] using ht
  · rw [coeff_high, le_div_iff₀ (pow_pos hf.pos L), mul_assoc, ← pow_add]
    exact hf.le (i + L)

variable [IsUltrametricDist K]

theorem Bound.add (hf : Bound ρ f A) (hg : Bound ρ g B) :
    Bound ρ (f + g) (max A B) := by
  refine ⟨hf.pos, hf.restricted.add hg.restricted, fun i => ?_⟩
  rw [map_add, ← le_div_iff₀ (pow_pos hf.pos i)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hf.mono (le_max_left A B)).coeff_le i) ((hg.mono (le_max_right A B)).coeff_le i))

theorem Bound.sub (hf : Bound ρ f A) (hg : Bound ρ g B) :
    Bound ρ (f - g) (max A B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Bound.mul (hf : Bound ρ f A) (hg : Bound ρ g B) :
    Bound ρ (f * g) (A * B) := by
  refine ⟨hf.pos, hf.restricted.mul hg.restricted, fun n => ?_⟩
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hf.pos n)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hf.nonneg hg.nonneg) (pow_nonneg hf.pos.le n)) fun ij hij => ?_
  have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [le_div_iff₀ (pow_pos hf.pos n), norm_mul, ← he, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hf.le ij.1) (hg.le ij.2)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hf.pos.le _)) hf.nonneg

theorem Bound.smul (hf : Bound ρ f B) (a : K) : Bound ρ (a • f) (‖a‖ * B) := by
  rw [PowerSeries.smul_eq_C_mul]
  exact (Bound.const hf.pos a).mul hf

theorem Bound.mul_high (hf : Bound ρ f A) (hg : Bound ρ g B) (L : ℕ) :
    Bound ρ (f * high L g) (A / ρ ^ L * B) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hf.mul (hg.tail L)

end DiskDivision

end
end DiskDivisionBasic

section DiskDivisionSeries

/-! Invert the operator Y ↦ Y + E * high L Y by a convergent geometric series. -/

noncomputable section

open PowerSeries Filter Topology

namespace DiskDivision

variable {K : Type*} [NormedField K] {ρ B c e : ℝ} {E F : PowerSeries K} {L : ℕ}

def iterateTerm (L : ℕ) (E F : PowerSeries K) : ℕ → PowerSeries K
  | 0 => F
  | r + 1 => -(E * high L (iterateTerm L E F r))

/-- The series is formed coefficientwise. The disk of convergence can be chosen later. -/
def solve (L : ℕ) (E F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun i => ∑' r : ℕ, coeff i (iterateTerm L E F r)

theorem coeff_solve (L i : ℕ) (E F : PowerSeries K) :
    coeff i (solve L E F) = ∑' r : ℕ, coeff i (iterateTerm L E F r) := by
  rw [solve, coeff_mk]

theorem Bound.ratio_lt_one (hE : Bound ρ E e) (he : e < ρ ^ L) :
    e / ρ ^ L < 1 :=
  (div_lt_one (pow_pos hE.pos L)).mpr he

theorem Bound.ratio_nonneg (hE : Bound ρ E e) (L : ℕ) : 0 ≤ e / ρ ^ L :=
  div_nonneg hE.nonneg (pow_nonneg hE.pos.le L)

variable [IsUltrametricDist K]

theorem iterateTerm_bound (hE : Bound ρ E e) (hF : Bound ρ F B) (L r : ℕ) :
    Bound ρ (iterateTerm L E F r) ((e / ρ ^ L) ^ r * B) := by
  induction r with
  | zero => simpa only [iterateTerm, pow_zero, one_mul] using hF
  | succ r ih =>
    rw [iterateTerm, pow_succ', mul_assoc]
    exact (hE.mul_high ih L).neg

private theorem sum_bound {U : ℕ → PowerSeries K}
    (hU : ∀ r, Bound ρ (U r) (c ^ r * B)) (hc : 0 ≤ c) (hc₁ : c < 1) :
    Bound ρ (PowerSeries.mk fun i => ∑' r, coeff i (U r)) B := by
  have hρ := (hU 0).pos
  have hB : 0 ≤ B := by simpa only [pow_zero, one_mul] using (hU 0).nonneg
  have hs := (summable_geometric_of_lt_one hc hc₁).mul_right B
  refine ⟨hρ, (isRestricted_iff' ρ _).mpr ?_, fun i => ?_⟩
  · have ht : Tendsto (fun i : ℕ => ∑' r, ‖coeff i (U r)‖ * ρ ^ i) atTop (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence
        (f := fun i r : ℕ => ‖coeff i (U r)‖ * ρ ^ i) (g := fun _ => (0 : ℝ))
        hs (fun r => (isRestricted_iff' ρ _).mp (hU r).restricted)
        (Eventually.of_forall fun i r => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le i))]
          exact (hU r).le i)
      simpa only [tsum_zero] using h
    refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le i)) ?_ ht
    intro i
    have hsi : Summable (fun r => ‖coeff i (U r)‖) :=
      Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => (hU r).coeff_le i)
        (hs.div_const (ρ ^ i))
    rw [coeff_mk, tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsi) (pow_nonneg hρ.le i)
  · rw [coeff_mk, ← le_div_iff₀ (pow_pos hρ i)]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg hB (pow_nonneg hρ.le i)) fun r => ?_
    exact ((hU r).mono (mul_le_of_le_one_left hB (pow_le_one₀ hc hc₁.le))).coeff_le i

theorem solve_bound (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B) :
    Bound ρ (solve L E F) B :=
  sum_bound (iterateTerm_bound hE hF L) (hE.ratio_nonneg L) (hE.ratio_lt_one he)

variable [CompleteSpace K]

theorem summable_iterateTerm (hE : Bound ρ E e) (he : e < ρ ^ L)
    (hF : Bound ρ F B) (i : ℕ) :
    Summable fun r => coeff i (iterateTerm L E F r) := by
  have hs := (summable_geometric_of_lt_one (hE.ratio_nonneg L)
    (hE.ratio_lt_one he)).mul_right B
  exact Summable.of_norm_bounded (hs.div_const (ρ ^ i))
    (fun r => (iterateTerm_bound hE hF L r).coeff_le i)

theorem solve_eq (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B) :
    solve L E F = F - E * high L (solve L E F) := by
  have hs := summable_iterateTerm hE he hF
  ext n
  rw [coeff_solve, (hs n).tsum_eq_zero_add, map_sub, sub_eq_add_neg]
  simp only [iterateTerm, map_neg, tsum_neg, coeff_mul, coeff_high, coeff_solve]
  rw [Summable.tsum_finsetSum
    (f := fun ij : ℕ × ℕ => fun r => coeff ij.1 E * coeff (ij.2 + L) (iterateTerm L E F r))
    (s := Finset.HasAntidiagonal.antidiagonal n)
    (fun ij _ => (hs (ij.2 + L)).mul_left (coeff ij.1 E))]
  simp only [tsum_mul_left]

end DiskDivision

end
end DiskDivisionSeries

section DiskDivision

/-! Division by X^L + E on a fixed closed disk, with uniqueness and uniform bounds. -/

noncomputable section

open PowerSeries

namespace DiskDivision

variable {K : Type*} [NormedField K] {ρ B e : ℝ} {E F Y : PowerSeries K} {L : ℕ}

def quotient (L : ℕ) (E F : PowerSeries K) := high L (solve L E F)

def remainder (L : ℕ) (E F : PowerSeries K) := trunc L (solve L E F)

theorem remainder_degree (L : ℕ) (E F : PowerSeries K) :
    (remainder L E F).degree < L :=
  degree_trunc_lt _ _

theorem high_poly {P : Polynomial K} (hP : P.degree < L) :
    high L (P : PowerSeries K) = 0 := by
  ext i
  rw [coeff_high, Polynomial.coeff_coe, map_zero]
  exact (Polynomial.degree_lt_iff_coeff_zero P L).mp hP (i + L) (Nat.le_add_left _ _)

theorem high_shift (L : ℕ) (Q : PowerSeries K) : high L (X ^ L * Q) = Q := by
  ext i
  rw [coeff_high, coeff_X_pow_mul]

variable [IsUltrametricDist K]

theorem quotient_bound (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B) :
    Bound ρ (quotient L E F) (B / ρ ^ L) :=
  (solve_bound hE he hF).tail L

theorem remainder_bound (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B) :
    Bound ρ (remainder L E F : PowerSeries K) B :=
  (solve_bound hE he hF).truncate L

/-- Absorb a strict contraction without a loss in the Gauss bound. -/
theorem bound_of_equation (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B)
    (hY : IsRestricted ρ Y) (hy : Y = F - E * high L Y) : Bound ρ Y B := by
  have hb := Bound.of_restricted hE.pos hY
  have ht := hF.sub (hE.mul_high hb L)
  rw [← hy] at ht
  refine hb.mono ?_
  by_contra! h
  have hs := mul_lt_of_lt_one_left (hF.nonneg.trans_lt h) (hE.ratio_lt_one he)
  exact (max_lt h hs).not_ge ht.size_le

variable [CompleteSpace K]

theorem solve_unique (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B)
    (hY : IsRestricted ρ Y) (hy : Y = F - E * high L Y) : solve L E F = Y := by
  apply sub_eq_zero.mp
  apply Bound.eq_zero (ρ := ρ)
  apply bound_of_equation hE he (Bound.zero hE.pos)
    ((solve_bound hE he hF).restricted.sub hY)
  rw [map_sub, mul_sub]
  calc
    _ = (F - E * high L (solve L E F)) - (F - E * high L Y) :=
      congrArg₂ (· - ·) (solve_eq hE he hF) hy
    _ = _ := by abel

theorem division (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B) :
    F = (X ^ L + E) * quotient L E F + (remainder L E F : PowerSeries K) := by
  calc
    F = solve L E F + E * quotient L E F := (eq_sub_iff_add_eq.mp (solve_eq hE he hF)).symm
    _ = (X ^ L * quotient L E F + (remainder L E F : PowerSeries K)) + E * quotient L E F :=
      congrArg (· + E * quotient L E F) (split_eq L (solve L E F))
    _ = _ := by rw [add_mul]; abel

theorem division_unique (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B)
    {Q : PowerSeries K} {R : Polynomial K} (hQ : IsRestricted ρ Q) (hR : R.degree < L)
    (h : F = (X ^ L + E) * Q + (R : PowerSeries K)) :
    quotient L E F = Q ∧ remainder L E F = R := by
  have hs : F - E * Q = X ^ L * Q + (R : PowerSeries K) := by
    rw [h, add_mul]
    abel
  have ht : high L (F - E * Q) = Q := by
    rw [hs, map_add, high_shift, high_poly hR, add_zero]
  have hy := solve_unique hE he hF (hF.restricted.sub (hE.restricted.mul hQ))
    (by rw [ht])
  have hq : quotient L E F = Q := by rw [quotient, hy, ht]
  refine ⟨hq, ?_⟩
  have hd := division hE he hF
  rw [hq] at hd
  exact Polynomial.coe_inj.mp (add_left_cancel (hd.symm.trans h))

/-- The first correction to ordinary truncation is bounded by the contraction ratio. -/
theorem remainder_sub_trunc_bound (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B) :
    Bound ρ ((remainder L E F : PowerSeries K) - (trunc L F : PowerSeries K))
      (e / ρ ^ L * B) := by
  have hd : solve L E F - F = -(E * high L (solve L E F)) := by
    exact sub_eq_iff_eq_add.mpr ((solve_eq hE he hF).trans (by abel))
  rw [remainder, ← Polynomial.coe_sub, ← map_sub, hd]
  exact (hE.mul_high (solve_bound hE he hF) L).neg.truncate L

end DiskDivision

end
end DiskDivision

section DiskDivisionEstimates

/-! Estimates for a varying divisor and dividend, including the nonlinear part of preparation. -/

noncomputable section

open PowerSeries Filter Topology

namespace DiskDivision

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {ρ e e' B B' δ η : ℝ} {E E' F F' : PowerSeries K} {L : ℕ}

theorem solve_sub_bound
    (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B)
    (hE' : Bound ρ E' e') (he' : e' < ρ ^ L) (hF' : Bound ρ F' B')
    (hd : Bound ρ (E - E') δ) (hb : Bound ρ (F - F') η) :
    Bound ρ (solve L E F - solve L E' F') (max η (δ / ρ ^ L * B')) := by
  have hY := solve_bound hE he hF
  have hY' := solve_bound hE' he' hF'
  refine bound_of_equation hE he (hb.sub (hd.mul_high hY' L))
    (hY.restricted.sub hY'.restricted) ?_
  rw [map_sub, mul_sub, sub_mul]
  calc
    _ = (F - E * high L (solve L E F)) - (F' - E' * high L (solve L E' F')) :=
      congrArg₂ (· - ·) (solve_eq hE he hF) (solve_eq hE' he' hF')
    _ = _ := by abel

theorem remainder_sub_bound
    (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B)
    (hE' : Bound ρ E' e') (he' : e' < ρ ^ L) (hF' : Bound ρ F' B')
    (hd : Bound ρ (E - E') δ) (hb : Bound ρ (F - F') η) :
    Bound ρ ((remainder L E F : PowerSeries K) - (remainder L E' F' : PowerSeries K))
      (max η (δ / ρ ^ L * B')) := by
  simp only [remainder, ← Polynomial.coe_sub, ← map_sub]
  exact (solve_sub_bound hE he hF hE' he' hF' hd hb).truncate L

theorem solve_self_sub_bound (hE : Bound ρ E e) (he : e < ρ ^ L)
    (hE' : Bound ρ E' e) (hd : Bound ρ (E - E') δ) :
    Bound ρ (solve L E E - solve L E' E') δ := by
  refine (solve_sub_bound hE he hE hE' he hE' hd hd).mono (max_le le_rfl ?_)
  rw [div_mul_eq_mul_div, mul_comm δ, ← div_mul_eq_mul_div]
  exact mul_le_of_le_one_left hd.nonneg (hE.ratio_lt_one he).le

/-- Quantitative strict differentiability at zero. The derivative is truncation.
Both inputs belong to the same Gauss ball of radius e. -/
theorem nonlinear_sub_bound (hE : Bound ρ E e) (he : e < ρ ^ L)
    (hE' : Bound ρ E' e) (hd : Bound ρ (E - E') δ) :
    Bound ρ (((remainder L E E : PowerSeries K) - (trunc L E : PowerSeries K)) -
      ((remainder L E' E' : PowerSeries K) - (trunc L E' : PowerSeries K)))
      (e / ρ ^ L * δ) := by
  have hy := solve_self_sub_bound hE he hE' hd
  have ht := (hE.mul_high hy L).add (hd.mul_high (solve_bound hE' he hE') L)
  have hd' : δ / ρ ^ L * e = e / ρ ^ L * δ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm δ]
  rw [hd', max_self] at ht
  have hs : (solve L E E - E) - (solve L E' E' - E') =
      -(E * high L (solve L E E - solve L E' E') + (E - E') * high L (solve L E' E')) := by
    rw [map_sub, mul_sub, sub_mul]
    calc
      _ = ((E - E * high L (solve L E E)) - E) -
          ((E' - E' * high L (solve L E' E')) - E') :=
        congrArg₂ (· - ·) (congrArg (· - E) (solve_eq hE he hE))
          (congrArg (· - E') (solve_eq hE' he hE'))
      _ = _ := by abel
  simp only [remainder, ← Polynomial.coe_sub, ← map_sub, hs]
  exact ht.neg.truncate L

/-- Pointwise coefficient continuity for arbitrary filters and simultaneous variation. -/
theorem tendsto_remainder_coeff {ι : Type*} {l : Filter ι}
    {D G : ι → PowerSeries K} {a b : ι → ℝ}
    (hE : Bound ρ E e) (he : e < ρ ^ L) (hF : Bound ρ F B)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hd : ∀ᶠ i in l, Bound ρ (D i - E) (a i))
    (hg : ∀ᶠ i in l, Bound ρ (G i - F) (b i)) (j : ℕ) :
    Tendsto (fun i => (remainder L (D i) (G i)).coeff j) l (𝓝 ((remainder L E F).coeff j)) := by
  have ht : Tendsto (fun i => max (b i) (a i / ρ ^ L * B) / ρ ^ j) l (𝓝 0) := by
    simpa only [zero_div, zero_mul, max_self] using
      (hb.max ((ha.div_const (ρ ^ L)).mul_const B)).div_const (ρ ^ j)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hd, hg, ha.eventually (gt_mem_nhds (pow_pos hE.pos L))] with i hi hj hi'
  have hD := hi.add hE
  have hG := hj.add hF
  rw [sub_add_cancel] at hD hG
  have h := remainder_sub_bound hD (max_lt hi' he) hG hE he hF hi hj
  simpa only [map_sub, Polynomial.coeff_coe] using h.coeff_le j

end DiskDivision

end
end DiskDivisionEstimates

section DiskDivisionPreparation

/-! A disk unit has a restricted inverse. Preparation keeps both factors explicit. -/

noncomputable section

open PowerSeries

namespace DiskDivision

variable {K : Type*} [NormedField K] {ρ e δ : ℝ} {U V E E' : PowerSeries K} {L : ℕ}

structure UnitOn (ρ : ℝ) (U : PowerSeries K) : Prop where
  restricted : IsRestricted ρ U
  inverse : ∃ V : PowerSeries K, IsRestricted ρ V ∧ U * V = 1

theorem UnitOn.one (ρ : ℝ) : UnitOn ρ (1 : PowerSeries K) :=
  ⟨isRestricted_one ρ, 1, isRestricted_one ρ, one_mul _⟩

def prepared (L : ℕ) (E : PowerSeries K) : Polynomial K :=
  Polynomial.X ^ L + remainder L E E

theorem prepared_monic (L : ℕ) (E : PowerSeries K) : (prepared L E).Monic :=
  Polynomial.monic_X_pow_add (remainder_degree L E E)

theorem prepared_natDegree (L : ℕ) (E : PowerSeries K) : (prepared L E).natDegree = L := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [prepared, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact remainder_degree L E E

theorem prepared_coe (L : ℕ) (E : PowerSeries K) :
    (prepared L E : PowerSeries K) = X ^ L + (remainder L E E : PowerSeries K) := by
  rw [prepared, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]

def invOneSub (U : PowerSeries K) : PowerSeries K := solve 0 (-U) 1

def unitFactor (L : ℕ) (E : PowerSeries K) := invOneSub (quotient L E E)

variable [IsUltrametricDist K]

theorem UnitOn.mul (hU : UnitOn ρ U) (hV : UnitOn ρ V) : UnitOn ρ (U * V) := by
  obtain ⟨A, hA, ha⟩ := hU.inverse
  obtain ⟨B, hB, hb⟩ := hV.inverse
  refine ⟨hU.restricted.mul hV.restricted, A * B, hA.mul hB, ?_⟩
  rw [mul_mul_mul_comm, ha, hb, one_mul]

theorem UnitOn.prod {ι : Type*} {s : Finset ι} {f : ι → PowerSeries K}
    (h : ∀ i ∈ s, UnitOn ρ (f i)) : UnitOn ρ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact UnitOn.one ρ
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem UnitOn.pow (hU : UnitOn ρ U) (n : ℕ) : UnitOn ρ (U ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact UnitOn.one ρ
  | succ n ih => rw [pow_succ]; exact ih.mul hU

theorem invOneSub_bound (hU : Bound ρ U e) (he : e < 1) : Bound ρ (invOneSub U) 1 :=
  solve_bound hU.neg (by simpa only [pow_zero] using he : e < ρ ^ 0) (Bound.one hU.pos)

variable [CompleteSpace K]

theorem invOneSub_sub_one (hU : Bound ρ U e) (he : e < 1) :
    invOneSub U - 1 = U * invOneSub U := by
  have h := solve_eq hU.neg (by simpa only [pow_zero] using he : e < ρ ^ 0) (Bound.one hU.pos)
  rw [high_zero, neg_mul, sub_neg_eq_add] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

theorem invOneSub_mul (hU : Bound ρ U e) (he : e < 1) :
    (1 - U) * invOneSub U = 1 := by
  rw [sub_mul, one_mul, ← invOneSub_sub_one hU he, sub_sub_cancel]

theorem UnitOn.one_sub (hU : Bound ρ U e) (he : e < 1) : UnitOn ρ (1 - U) :=
  ⟨(isRestricted_one ρ).sub hU.restricted, invOneSub U, (invOneSub_bound hU he).restricted,
    invOneSub_mul hU he⟩

theorem UnitOn.invOneSub_unit (hU : Bound ρ U e) (he : e < 1) : UnitOn ρ (invOneSub U) :=
  ⟨(invOneSub_bound hU he).restricted, 1 - U, (UnitOn.one_sub hU he).restricted,
    (mul_comm _ _).trans (invOneSub_mul hU he)⟩

theorem unitFactor_unit (hE : Bound ρ E e) (he : e < ρ ^ L) :
    UnitOn ρ (unitFactor L E) :=
  UnitOn.invOneSub_unit (quotient_bound hE he hE) (hE.ratio_lt_one he)

theorem unitFactor_sub_one_bound (hE : Bound ρ E e) (he : e < ρ ^ L) :
    Bound ρ (unitFactor L E - 1) (e / ρ ^ L) := by
  have hQ := quotient_bound hE he hE
  have hq := hE.ratio_lt_one he
  rw [unitFactor, invOneSub_sub_one hQ hq]
  simpa only [mul_one] using hQ.mul (invOneSub_bound hQ hq)

theorem prepared_eq_mul (hE : Bound ρ E e) (he : e < ρ ^ L) :
    (prepared L E : PowerSeries K) = (X ^ L + E) * (1 - quotient L E E) := by
  rw [prepared_coe, mul_sub, mul_one]
  have hr : (remainder L E E : PowerSeries K) = E - (X ^ L + E) * quotient L E E :=
    (eq_sub_iff_add_eq'.mpr (division hE he hE).symm)
  rw [hr, add_sub_assoc]

/-- Weierstrass preparation on the closed disk. The degree-zero case gives inversion. -/
theorem preparation (hE : Bound ρ E e) (he : e < ρ ^ L) :
    X ^ L + E = (prepared L E : PowerSeries K) * unitFactor L E := by
  rw [prepared_eq_mul hE he, unitFactor, mul_assoc,
    invOneSub_mul (quotient_bound hE he hE) (hE.ratio_lt_one he), mul_one]

theorem unitFactor_sub_bound (hE : Bound ρ E e) (he : e < ρ ^ L)
    (hE' : Bound ρ E' e) (hd : Bound ρ (E - E') δ) :
    Bound ρ (unitFactor L E - unitFactor L E') (δ / ρ ^ L) := by
  have hq := hE.ratio_lt_one he
  have hQ := quotient_bound hE he hE
  have hQ' := quotient_bound hE' he hE'
  have hdiff : Bound ρ (quotient L E E - quotient L E' E') (δ / ρ ^ L) := by
    rw [quotient, quotient, ← map_sub]
    exact (solve_self_sub_bound hE he hE' hd).tail L
  have hmul : (1 - quotient L E E) * unitFactor L E = 1 := invOneSub_mul hQ hq
  have hmul' : (1 - quotient L E' E') * unitFactor L E' = 1 := invOneSub_mul hQ' hq
  have hdif : unitFactor L E - unitFactor L E' =
      (quotient L E E - quotient L E' E') * (unitFactor L E * unitFactor L E') := by
    have hs : quotient L E E - quotient L E' E' =
        (1 - quotient L E' E') - (1 - quotient L E E) := by abel
    rw [hs, sub_mul, ← mul_assoc (1 - quotient L E E), hmul, one_mul,
      mul_left_comm (1 - quotient L E' E'), hmul', mul_one]
  rw [hdif]
  simpa only [mul_one, unitFactor] using
    hdiff.mul ((invOneSub_bound hQ hq).mul (invOneSub_bound hQ' hq))

end DiskDivision

end
end DiskDivisionPreparation

section DiskDivisionEval

/-! Evaluation on the closed disk and multiplicity of a zero in the restricted series ring. -/

noncomputable section

open PowerSeries Filter Topology

namespace DiskDivision

variable {K : Type*} [NormedField K] {ρ B : ℝ} {z : K} {F G U : PowerSeries K}

def diskValue (F : PowerSeries K) (z : K) : K := ∑' n : ℕ, coeff n F * z ^ n

theorem diskValue_poly (P : Polynomial K) (z : K) :
    diskValue (P : PowerSeries K) z = P.eval z := by
  rw [diskValue, Polynomial.eval_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · simp only [Polynomial.coeff_coe]
  · intro i hi
    have hi' : P.natDegree < i := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hi))
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hi', zero_mul]

@[simp] theorem diskValue_one (z : K) : diskValue 1 z = 1 := by
  simpa only [Polynomial.coe_one, Polynomial.eval_one] using diskValue_poly (1 : Polynomial K) z

theorem term_le (F : PowerSeries K) (hz : ‖z‖ ≤ ρ) (i : ℕ) :
    ‖coeff i F * z ^ i‖ ≤ ‖coeff i F‖ * ρ ^ i := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz i) (norm_nonneg _)

variable [IsUltrametricDist K]

theorem Bound.norm_diskValue_le (hF : Bound ρ F B) (hz : ‖z‖ ≤ ρ) :
    ‖diskValue F z‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hF.nonneg
    (fun i => (term_le F hz i).trans (hF.le i))

variable [CompleteSpace K]

theorem summable_diskValue (hF : IsRestricted ρ F) (hz : ‖z‖ ≤ ρ) :
    Summable fun i : ℕ => coeff i F * z ^ i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact squeeze_zero_norm (term_le F hz) ((isRestricted_iff ρ F).mp hF)

theorem diskValue_add (hF : IsRestricted ρ F) (hG : IsRestricted ρ G) (hz : ‖z‖ ≤ ρ) :
    diskValue (F + G) z = diskValue F z + diskValue G z := by
  simp only [diskValue, map_add, add_mul]
  exact (summable_diskValue hF hz).tsum_add (summable_diskValue hG hz)

theorem diskValue_mul (hF : IsRestricted ρ F) (hG : IsRestricted ρ G) (hz : ‖z‖ ≤ ρ) :
    diskValue (F * G) z = diskValue F z * diskValue G z := by
  letI : NonarchimedeanRing K := {
    toIsTopologicalRing := inferInstance
    is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have hf := summable_diskValue hF hz
  have hg := summable_diskValue hG hz
  unfold diskValue
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg (hf.mul_of_nonarchimedean hg)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← he, pow_add, mul_mul_mul_comm]

theorem UnitOn.value_ne_zero (hU : UnitOn ρ U) (hz : ‖z‖ ≤ ρ) : diskValue U z ≠ 0 := by
  obtain ⟨V, hV, h⟩ := hU.inverse
  have hh := diskValue_mul hU.restricted hV hz
  rw [h, diskValue_one] at hh
  intro hu
  rw [hu, zero_mul] at hh
  exact one_ne_zero hh

/-- The cofactor is restricted on the whole disk and nonvanishing at the point. -/
def HasOrder (ρ : ℝ) (F : PowerSeries K) (z : K) (m : ℕ) : Prop :=
  ∃ H : PowerSeries K, IsRestricted ρ H ∧ diskValue H z ≠ 0 ∧ F = (X - C z) ^ m * H

theorem HasOrder.mul_unit {m : ℕ} (h : HasOrder ρ F z m) (hU : UnitOn ρ U) (hz : ‖z‖ ≤ ρ) :
    HasOrder ρ (F * U) z m := by
  obtain ⟨H, hH, hn, he⟩ := h
  refine ⟨H * U, hH.mul hU.restricted, ?_, by rw [he, mul_assoc]⟩
  rw [diskValue_mul hH hU.restricted hz]
  exact mul_ne_zero hn (hU.value_ne_zero hz)

theorem order_poly (ρ : ℝ) {P : Polynomial K} (hP : P ≠ 0) (z : K) :
    HasOrder ρ (P : PowerSeries K) z (P.rootMultiplicity z) := by
  obtain ⟨Q, he, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP z
  refine ⟨Q, restricted_poly ρ Q, ?_, ?_⟩
  · rw [diskValue_poly]
    exact fun h => hQ (Polynomial.dvd_iff_isRoot.mpr h)
  · exact (congrArg (fun p : Polynomial K => (p : PowerSeries K)) he).trans (by
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_X, Polynomial.coe_C])

theorem HasOrder.le {m n : ℕ} (h : HasOrder ρ F z m) (hz : ‖z‖ ≤ ρ)
    (hG : IsRestricted ρ G) (hdiv : F = (X - C z) ^ n * G) : n ≤ m := by
  obtain ⟨H, _, hn, he⟩ := h
  by_contra! hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
  have hd0 : d ≠ 0 := by omega
  have hx : (X - C z : PowerSeries K) ≠ 0 := by
    intro hzero
    have h1 := congrArg (coeff 1) hzero
    simp [coeff_C] at h1
  rw [hd, pow_add, mul_assoc] at hdiv
  have hh := mul_left_cancel₀ (pow_ne_zero m hx) (he.symm.trans hdiv)
  let P := (Polynomial.X - Polynomial.C z) ^ d
  have hp : (P : PowerSeries K) = (X - C z) ^ d := by
    unfold P
    rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  apply hn
  rw [hh, ← hp, diskValue_mul (restricted_poly ρ P) hG hz, diskValue_poly]
  simp [P, zero_pow hd0]

theorem HasOrder.unique {m n : ℕ} (h : HasOrder ρ F z m) (h' : HasOrder ρ F z n)
    (hz : ‖z‖ ≤ ρ) : m = n := by
  apply le_antisymm
  · obtain ⟨H, hH, _, he⟩ := h
    exact h'.le hz hH he
  · obtain ⟨G, hG, _, he'⟩ := h'
    exact h.le hz hG he'

end DiskDivision

end
end DiskDivisionEval

section DiskDivisionRoots

/-! All roots of the prepared polynomial are strictly inside the disk.
Their multiplicities are those of the analytic function, including at the origin. -/

noncomputable section

open PowerSeries
open scoped Classical

namespace DiskDivision

variable {K : Type*} [NormedField K] {ρ e : ℝ} {z : K} {L : ℕ}
variable {E F U : PowerSeries K} {P : Polynomial K} {Z Z' : Multiset K}

/-- Complete zero multiset on the closed disk, with no boundary zeros. -/
structure ZerosOn (ρ : ℝ) (F : PowerSeries K) (Z : Multiset K) : Prop where
  inside : ∀ z ∈ Z, ‖z‖ < ρ
  mem_iff : ∀ z : K, ‖z‖ ≤ ρ → (z ∈ Z ↔ diskValue F z = 0)
  order : ∀ z : K, ‖z‖ ≤ ρ → HasOrder ρ F z (Z.count z)

variable [IsUltrametricDist K]

theorem norm_eval_outside (hP : Bound ρ (P : PowerSeries K) e)
    (hdeg : P.degree < L) (hz : ρ ≤ ‖z‖) :
    ‖P.eval z‖ ≤ e * (‖z‖ / ρ) ^ L := by
  have hr : 1 ≤ ‖z‖ / ρ := (one_le_div hP.pos).mpr hz
  have hn := mul_nonneg hP.nonneg (pow_nonneg (zero_le_one.trans hr) L)
  rw [← diskValue_poly, diskValue]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hn fun i => ?_
  by_cases hi : i < L
  · rw [norm_mul, norm_pow]
    calc
      _ = (‖coeff i (P : PowerSeries K)‖ * ρ ^ i) * (‖z‖ / ρ) ^ i := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero i hP.pos.ne')]
      _ ≤ _ := mul_le_mul (hP.le i) (pow_le_pow_right₀ hr hi.le)
        (pow_nonneg (zero_le_one.trans hr) _) hP.nonneg
  · rw [Polynomial.coeff_coe, (Polynomial.degree_lt_iff_coeff_zero P L).mp hdeg i
      (le_of_not_gt hi), zero_mul, norm_zero]
    exact hn

theorem root_bounds (hE : Bound ρ E e) (he : e < ρ ^ L)
    (hz : z ∈ (prepared L E).roots) : ‖z‖ < ρ ∧ ‖z‖ ^ L ≤ e := by
  have hp : (prepared L E).eval z = 0 :=
    (Polynomial.mem_roots (prepared_monic L E).ne_zero).mp hz
  rw [prepared, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X] at hp
  have hnorm : ‖z‖ ^ L = ‖(remainder L E E).eval z‖ := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hp, norm_neg]
  have hR := remainder_bound hE he hE
  have hz' : ‖z‖ < ρ := by
    by_contra! hout
    have hpos := hE.pos.trans_le hout
    have hs := norm_eval_outside hR (remainder_degree L E E) hout
    have hlt := mul_lt_mul_of_pos_right he (pow_pos (div_pos hpos hE.pos) L)
    rw [div_pow] at hs hlt
    rw [mul_div_cancel₀ _ (pow_ne_zero L hE.pos.ne')] at hlt
    exact (hs.trans_lt hlt).ne hnorm.symm
  refine ⟨hz', ?_⟩
  rw [hnorm, ← diskValue_poly]
  exact hR.norm_diskValue_le hz'.le

theorem prepared_card [IsAlgClosed K] (L : ℕ) (E : PowerSeries K) :
    (prepared L E).roots.card = L :=
  (IsAlgClosed.splits (prepared L E)).natDegree_eq_card_roots.symm.trans (prepared_natDegree L E)

variable [CompleteSpace K]

theorem ZerosOn.unique (h : ZerosOn ρ F Z) (h' : ZerosOn ρ F Z') : Z = Z' := by
  apply Multiset.ext.mpr
  intro z
  by_cases hz : ‖z‖ ≤ ρ
  · exact (h.order z hz).unique (h'.order z hz) hz
  · rw [Multiset.count_eq_zero_of_notMem (fun hm => hz (h.inside z hm).le),
      Multiset.count_eq_zero_of_notMem (fun hm => hz (h'.inside z hm).le)]

theorem ZerosOn.mul_unit (h : ZerosOn ρ F Z) (hF : IsRestricted ρ F) (hU : UnitOn ρ U) :
    ZerosOn ρ (F * U) Z := by
  refine ⟨h.inside, fun z hz => ?_, fun z hz => (h.order z hz).mul_unit hU hz⟩
  rw [h.mem_iff z hz, diskValue_mul hF hU.restricted hz, mul_eq_zero,
    or_iff_left (hU.value_ne_zero hz)]

theorem zerosOn_poly (hP : P ≠ 0) (h : ∀ z ∈ P.roots, ‖z‖ < ρ) :
    ZerosOn ρ (P : PowerSeries K) P.roots := by
  refine ⟨h, fun z _ => ?_, fun z _ => ?_⟩
  · rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def, diskValue_poly]
  · rw [Polynomial.count_roots]
    exact order_poly ρ hP z

theorem zerosOn_prepared (hE : Bound ρ E e) (he : e < ρ ^ L) :
    ZerosOn ρ (X ^ L + E) (prepared L E).roots := by
  have hP := zerosOn_poly (prepared_monic L E).ne_zero
    (fun _ hz => (root_bounds hE he hz).1)
  rw [preparation hE he]
  exact hP.mul_unit (restricted_poly ρ _) (unitFactor_unit hE he)

end DiskDivision

end
end DiskDivisionRoots

section DiskDivisionLimit

/-! Stability of the local zero divisor under Gauss convergence, including limits of
coefficientwise convergent families with a uniform denominator bound. -/

noncomputable section

open PowerSeries Filter Topology

namespace DiskDivision

variable {K ι : Type*} [NormedField K] {ρ B e : ℝ} {L : ℕ}
variable {F U V : PowerSeries K} {l : Filter ι} {G : ι → PowerSeries K}

theorem UnitOn.const (ρ : ℝ) {c : K} (hc : c ≠ 0) : UnitOn ρ (C c) := by
  refine ⟨isRestricted_C ρ _, C (c⁻¹), isRestricted_C ρ _, ?_⟩
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]

/-- A summable common majorant for the weighted coefficient errors yields Gauss convergence. -/
theorem tendsto_size_of_majorant (hρ : 0 < ρ) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ n, Tendsto (fun i => coeff n (G i)) l (𝓝 0))
    (hm : ∀ᶠ i in l, ∀ n, ‖coeff n (G i)‖ * ρ ^ n ≤ b n) :
    Tendsto (fun i => size ρ (G i)) l (𝓝 0) ∧ ∀ᶠ i in l, IsRestricted ρ (G i) := by
  let a : ι → ℕ → ℝ := fun i n => ‖coeff n (G i)‖ * ρ ^ n
  have ha (i : ι) (n : ℕ) : 0 ≤ a i n := mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le n)
  have hs : ∀ᶠ i in l, Summable (a i) :=
    hm.mono fun i hi => Summable.of_nonneg_of_le (ha i) hi hb
  have ht : Tendsto (fun i => ∑' n, a i n) l (𝓝 0) := by
    have ht' := tendsto_tsum_of_dominated_convergence (f := a) (g := fun _ => (0 : ℝ)) hb
      (fun n => by simpa only [a, norm_zero, zero_mul] using (h n).norm.mul_const (ρ ^ n))
      (hm.mono fun i hi n => by rw [Real.norm_of_nonneg (ha i n)]; exact hi n)
    simpa only [tsum_zero] using ht'
  have hr : ∀ᶠ i in l, IsRestricted ρ (G i) :=
    hs.mono fun i hi => (isRestricted_iff ρ _).mpr hi.tendsto_cofinite_zero
  refine ⟨squeeze_zero' ?_ ?_ ht, hr⟩
  · exact hr.mono fun i hi => (Bound.of_restricted hρ hi).nonneg
  · filter_upwards [hs] with i hi
    rw [size, gaussNorm_eq]
    exact ciSup_le fun n => hi.le_tsum n (fun j _ => ha i j)

/-- Passage from coefficientwise convergence to control on any smaller closed disk. -/
theorem tendsto_size_sub_of_bounded (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (h : ∀ n, Tendsto (fun i => coeff n (G i)) l (𝓝 (coeff n F)))
    (hb : ∀ᶠ i in l, ∀ n, ‖coeff n (G i) - coeff n F‖ ≤ B) :
    Tendsto (fun i => size ρ (G i - F)) l (𝓝 0) ∧
      ∀ᶠ i in l, IsRestricted ρ (G i - F) := by
  refine tendsto_size_of_majorant hρ
    ((summable_geometric_of_lt_one hρ.le hρ₁).mul_left B) ?_ ?_
  · intro n
    simpa only [map_sub, sub_self] using (h n).sub_const (coeff n F)
  · filter_upwards [hb] with i hi n
    rw [map_sub]
    exact mul_le_mul_of_nonneg_right (hi n) (pow_nonneg hρ.le n)

variable [IsUltrametricDist K] [CompleteSpace K]

/-- A bounded series with a dominant constant term is a disk unit. -/
theorem UnitOn.of_bounded (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hb : ∀ i, ‖coeff i U‖ ≤ B) (hsmall : B * ρ < ‖coeff 0 U‖) : UnitOn ρ U := by
  let c := coeff 0 U
  have hB := (norm_nonneg _).trans (hb 0)
  have hc : 0 < ‖c‖ := (mul_nonneg hB hρ.le).trans_lt hsmall
  have hc' := norm_pos_iff.mp hc
  have htail : Bound ρ (C c - U) (B * ρ) := by
    refine ⟨hρ, (isRestricted_C ρ c).sub (Bound.of_bounded hρ hρ₁ hb).restricted, ?_⟩
    intro i
    rw [map_sub]
    cases i with
    | zero =>
      rw [coeff_zero_C, show c = coeff 0 U from rfl, sub_self, norm_zero, zero_mul]
      exact mul_nonneg hB hρ.le
    | succ j =>
      rw [coeff_C, if_neg (Nat.succ_ne_zero j), zero_sub, norm_neg, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.le hρ₁.le)).trans (hb (j + 1)))
        hρ.le
  have ht := (Bound.const hρ (c⁻¹)).mul htail
  have hs : ‖c⁻¹‖ * (B * ρ) < 1 := by
    rw [norm_inv, inv_mul_lt_one₀ hc]
    exact hsmall
  have hu := (UnitOn.const ρ hc').mul (UnitOn.one_sub ht hs)
  rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc', map_one,
    one_mul, sub_sub_cancel] at hu
  exact hu

theorem perturb_unit (hU : UnitOn ρ U) (hV : Bound ρ V B) (huv : U * V = 1)
    (hF : Bound ρ (F - X ^ L * U) e) (he : e * B < ρ ^ L) :
    ZerosOn ρ F (prepared L ((F - X ^ L * U) * V)).roots := by
  have hE := hF.mul hV
  have hx : IsRestricted ρ (X ^ L : PowerSeries K) := by
    simpa only [Polynomial.coe_pow, Polynomial.coe_X] using
      restricted_poly ρ ((Polynomial.X : Polynomial K) ^ L)
  have hz := (zerosOn_prepared hE he).mul_unit (hx.add hE.restricted) hU
  have hmul : (X ^ L + (F - X ^ L * U) * V) * U = F := by
    rw [add_mul, mul_assoc (F - X ^ L * U), mul_comm V, huv, mul_one]
    abel
  rw [hmul] at hz
  exact hz

variable [IsAlgClosed K]

/-- In every prescribed smaller neighborhood, eventually all L zeros (with multiplicity)
of the original closed disk lie in that neighborhood. -/
theorem eventually_zero_count (hρ : 0 < ρ) (hU : UnitOn ρ U)
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    (hg : ∀ᶠ i in l, Bound ρ (G i - X ^ L * U) (a i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ Z : Multiset K, ZerosOn ρ (G i) Z ∧ Z.card = L ∧ ∀ z ∈ Z, ‖z‖ < ε := by
  obtain ⟨V, hv, huv⟩ := hU.inverse
  have hV := Bound.of_restricted hρ hv
  have ht : Tendsto (fun i => a i * size ρ V) l (𝓝 0) := by
    simpa only [zero_mul] using ha.mul_const (size ρ V)
  filter_upwards [hg, ht.eventually (gt_mem_nhds (pow_pos hρ L)),
    ht.eventually (gt_mem_nhds (pow_pos hε L))] with i hi hs ht'
  refine ⟨_, perturb_unit hU hV huv hi hs, prepared_card _ _, fun z hz => ?_⟩
  have hlt := (root_bounds (hi.mul hV) hs hz).2.trans_lt ht'
  exact lt_of_not_ge fun h => hlt.not_ge (pow_le_pow_left₀ hε.le h L)

/-- A limit with first nonzero coefficient in degree L. The same radius works for all
sufficiently late members, and no assumption of simple roots is needed. -/
theorem eventually_zero_count_of_leading [l.NeBot] (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (h : ∀ n, Tendsto (fun i => coeff n (G i)) l (𝓝 (coeff n F)))
    (hb : ∀ᶠ i in l, ∀ n, ‖coeff n (G i)‖ ≤ B)
    (hlow : ∀ n < L, coeff n F = 0) (hlead : B * ρ < ‖coeff L F‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ Z : Multiset K, ZerosOn ρ (G i) Z ∧ Z.card = L ∧ ∀ z ∈ Z, ‖z‖ < ε := by
  have hf (n : ℕ) : ‖coeff n F‖ ≤ B := le_of_tendsto (h n).norm (hb.mono fun _ hi => hi n)
  have hd : ∀ᶠ i in l, ∀ n, ‖coeff n (G i) - coeff n F‖ ≤ B + B := by
    filter_upwards [hb] with i hi n
    exact (norm_sub_le _ _).trans (add_le_add (hi n) (hf n))
  obtain ⟨ha, hr⟩ := tendsto_size_sub_of_bounded hρ hρ₁ h hd
  have hu : UnitOn ρ (high L F) := by
    refine UnitOn.of_bounded hρ hρ₁ (B := B) (fun n => ?_) ?_
    · rw [coeff_high]
      exact hf _
    · rw [coeff_high, zero_add]
      exact hlead
  have ht : trunc L F = 0 := by
    ext n
    rw [coeff_trunc, Polynomial.coeff_zero]
    split
    · exact hlow n ‹n < L›
    · rfl
  have hs : F = X ^ L * high L F := by
    simpa only [ht, Polynomial.coe_zero, add_zero] using split_eq L F
  refine eventually_zero_count (L := L) hρ hu ha ?_ hε
  filter_upwards [hr] with i hi
  rw [← hs]
  exact Bound.of_restricted hρ hi

end DiskDivision

end
end DiskDivisionLimit

import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskHecke
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LogPairing
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalOrders

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DivisorOrders in the Goldbach archive (Apache-2.0).

section DiskHeckeProduct

/-! Finite products of the negative factors of a disk divisor. The numerator
and denominator stay in the same Gauss ball, independently of their degrees. -/

noncomputable section

open ColemanLog
open scoped Classical LaurentSeries PowerSeries

namespace DiskHecke

variable {ℓ : ℕ} [Fact ℓ.Prime] {ρ δ B : ℝ} {d : Divisor ℓ}

/-- A multiplicity function on the support, used for both signs. -/
def product (d : Divisor ℓ) (m : Disk ℓ → ℕ) : ℂ_[ℓ]⸨X⸩ :=
  ∏ x ∈ d.support, DiskLog.factor x.val ^ m x

def numerator (d : Divisor ℓ) := product d (fun x => (d x).toNat)

def denominator (d : Divisor ℓ) := product d (fun x => (-d x).toNat)

theorem denominator_eq (d : Divisor ℓ) : denominator d = numerator (-d) := by
  simp only [denominator, numerator, product, Finsupp.support_neg, Finsupp.neg_apply]

private theorem bound_pow {f : ℂ_[ℓ]⸨X⸩} (h : DiskLog.Bound ρ (f - 1) δ)
    (hδ : δ ≤ 1) (n : ℕ) : DiskLog.Bound ρ (f ^ n - 1) δ := by
  induction n with
  | zero =>
    rw [pow_zero, sub_self]
    exact (DiskLog.Bound.zero h.pos).mono h.nonneg
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul_sub_one h hδ

private theorem bound_prod {ι : Type*} (s : Finset ι) (g : ι → ℂ_[ℓ]⸨X⸩)
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hg : ∀ i ∈ s, DiskLog.Bound ρ (g i - 1) δ) :
    DiskLog.Bound ρ ((∏ i ∈ s, g i) - 1) δ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, sub_self]
    exact (DiskLog.Bound.zero hρ).mono hδ
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self ..)).mul_sub_one
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)) hδ₁

theorem small.product_bound (hd : small (δ * ρ) d) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (m : Disk ℓ → ℕ) : DiskLog.Bound ρ (product d m - 1) δ := by
  refine bound_prod d.support (fun x => DiskLog.factor x.val ^ m x) hρ hδ hδ₁ ?_
  intro x hx
  exact bound_pow ((DiskLog.factor_bound hρ x.val).mono
    ((div_le_iff₀ hρ).mpr (hd x hx).le)) hδ₁ (m x)

theorem small.bounds (hd : small (δ * ρ) d) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    DiskLog.Bound ρ (numerator d - 1) δ ∧ DiskLog.Bound ρ (denominator d - 1) δ :=
  ⟨hd.product_bound hρ hδ hδ₁ (fun x => (d x).toNat),
    hd.product_bound hρ hδ hδ₁ (fun x => (-d x).toNat)⟩

/-- Shift from the dT coefficients to the dT/T coefficients. -/
def shift (a : ℕ → ℂ_[ℓ]) : ℕ → ℂ_[ℓ]
  | 0 => 0
  | i + 1 => a i

def differential (a : ℕ → ℂ_[ℓ]) : ℂ_[ℓ]⸨X⸩ :=
  PrincipalPart.differential (shift a)

theorem differential_eq (a : ℕ → ℂ_[ℓ]) :
    differential a = (PrincipalPart.logSeries a : ℂ_[ℓ]⸨X⸩) := by
  have h : PowerSeries.mk (shift a) = PrincipalPart.logSeries a := by
    ext i
    cases i with
    | zero => rw [PowerSeries.coeff_mk, PrincipalPart.logSeries_coeff_zero, shift]
    | succ i => rw [PowerSeries.coeff_mk, PrincipalPart.logSeries_coeff_succ, shift]
  rw [differential, PrincipalPart.differential, h]

variable {a : ℕ → ℂ_[ℓ]}

theorem shift_bound (ha : ∀ i, ‖a i‖ ≤ B) (i : ℕ) : ‖shift a i‖ ≤ B := by
  cases i with
  | zero =>
    rw [shift, norm_zero]
    exact (norm_nonneg _).trans (ha 0)
  | succ i => exact ha i

theorem differential_bound (ha : ∀ i, ‖a i‖ ≤ B) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    DiskLog.Bound ρ (differential a) B :=
  DiskLog.Bound.differential hρ hρ₁ (shift_bound ha)

theorem point_log (ha : ∀ i, ‖a i‖ ≤ B) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {x : Disk ℓ} (hx : ‖x.val‖ < ρ) :
    DiskLog.HasLog ρ (differential a) (DiskLog.factor x.val) (-primitive a x.val) :=
  DiskLog.HasLog.factor_log (shift_bound ha) hρ hρ₁ hx

private theorem log_one (a : ℕ → ℂ_[ℓ]) (hρ : 0 < ρ) :
    DiskLog.HasLog ρ (differential a) 1 0 := by
  have hF : ∀ n : ℕ, ‖PowerSeries.coeff n ((1 : ℂ_[ℓ]⟦X⟧) - 1)‖ * ρ ^ n ≤ 0 :=
    fun n => by simp
  simpa only [PowerSeries.coe_one, differential] using
    DiskLog.HasLog.regular (a := shift a) rfl hρ hF zero_lt_one

theorem point_pow_log (ha : ∀ i, ‖a i‖ ≤ B) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {x : Disk ℓ} (hx : ‖x.val‖ < ρ) (n : ℕ) :
    DiskLog.HasLog ρ (differential a) (DiskLog.factor x.val ^ n) (-(n • primitive a x.val)) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, neg_zero]; exact log_one a hρ
  | succ n ih =>
    rw [pow_succ, succ_nsmul, neg_add]
    exact ih.mul (point_log ha hρ hρ₁ hx) (differential_bound ha hρ hρ₁)

theorem product_log (hd : small ρ d) (ha : ∀ i, ‖a i‖ ≤ B) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (m : Disk ℓ → ℕ) :
    DiskLog.HasLog ρ (differential a) (product d m)
      (-(∑ x ∈ d.support, m x • primitive a x.val)) := by
  unfold product
  suffices ∀ s : Finset (Disk ℓ), (∀ x ∈ s, ‖x.val‖ < ρ) →
      DiskLog.HasLog ρ (differential a) (∏ x ∈ s, DiskLog.factor x.val ^ m x)
        (-(∑ x ∈ s, m x • primitive a x.val)) from this d.support hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, Finset.sum_empty, neg_zero]
    exact log_one a hρ
  | @insert x s hx ih =>
    intro hs
    rw [Finset.prod_insert hx, Finset.sum_insert hx, neg_add]
    exact (point_pow_log ha hρ hρ₁ (hs x (Finset.mem_insert_self ..)) (m x)).mul
      (ih fun y hy => hs y (Finset.mem_insert_of_mem hy)) (differential_bound ha hρ hρ₁)

end DiskHecke

end
end DiskHeckeProduct

section DiskHeckeOrdersPole

/-! The factor at the origin equals one, so only the nonzero points
contribute to the pole bound of the numerator. -/

noncomputable section

open ColemanLog PrincipalPart
open scoped Classical LaurentSeries

namespace DiskHecke

variable {p : ℕ} [Fact p.Prime] {d : Divisor p}

theorem factor_ne_zero (x : ℂ_[p]) : DiskLog.factor x ≠ 0 := by
  intro h
  have hc := congrArg (fun u : ℂ_[p]⸨X⸩ => u.coeff 0) h
  change (DiskLog.factor x).coeff 0 = (0 : ℂ_[p]⸨X⸩).coeff 0 at hc
  rw [DiskLog.factor, HahnSeries.coeff_sub, HahnSeries.coeff_one, if_pos rfl,
    HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ -1 by decide), sub_zero,
    HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

theorem numerator_ne_zero (d : Divisor p) : numerator d ≠ 0 := by
  unfold numerator product
  exact Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (factor_ne_zero x.val)

private theorem factor_pow_pole (x : ℂ_[p]) (m : ℕ) :
    PoleLE (DiskLog.factor x ^ m) m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact (IntegralPole.one (R := ℂ_[p])).lower
  | succ m ih =>
    rw [pow_succ]
    refine CuspEval.pole_mul ih (n := 1) ?_
    intro i hi
    rw [DiskLog.factor, HahnSeries.coeff_sub, HahnSeries.coeff_one,
      if_neg (show i ≠ 0 by omega), HahnSeries.coeff_single_of_ne (show i ≠ -1 by omega),
      sub_zero]

private theorem product_pole (s : Finset (Disk p)) (m : Disk p → ℕ) :
    PoleLE (∏ x ∈ s, DiskLog.factor x.val ^ m x) (∑ x ∈ s, m x) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact (IntegralPole.one (R := ℂ_[p])).lower
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact CuspEval.pole_mul (factor_pow_pole x.val (m x)) ih

theorem degree_sub_origin (hd : 0 ≤ d) :
    Finsupp.degree d - d (origin p) =
      ((∑ x ∈ d.support.erase (origin p), (d x).toNat : ℕ) : ℤ) := by
  rw [Finsupp.degree_apply, Nat.cast_sum]
  have hsum : ∑ x ∈ d.support.erase (origin p), ((d x).toNat : ℤ) =
      ∑ x ∈ d.support.erase (origin p), d x :=
    Finset.sum_congr rfl fun x _ => Int.toNat_of_nonneg (hd x)
  rw [hsum]
  by_cases h : origin p ∈ d.support
  · exact (eq_sub_iff_add_eq.mpr (Finset.sum_erase_add d.support d h)).symm
  · rw [Finset.erase_eq_of_notMem h, Finsupp.notMem_support_iff.mp h, sub_zero]

theorem numerator_pole (hd : 0 ≤ d) :
    PoleLE (numerator d) (Finsupp.degree d - d (origin p)).toNat := by
  have hf : DiskLog.factor (origin p).val ^ (d (origin p)).toNat = 1 := by
    rw [origin_val, DiskLog.factor, HahnSeries.single_eq_zero, sub_zero, one_pow]
  rw [degree_sub_origin hd, Int.toNat_natCast, numerator, product,
    ← Finset.prod_erase d.support (a := origin p)
      (f := fun x => DiskLog.factor x.val ^ (d x).toNat) hf]
  exact product_pole _ (fun x => (d x).toNat)

theorem numerator_ne_zero_and_pole (hd : 0 ≤ d) :
    numerator d ≠ 0 ∧ PoleLE (numerator d) (Finsupp.degree d - d (origin p)).toNat :=
  ⟨numerator_ne_zero d, numerator_pole hd⟩

end DiskHecke

end
end DiskHeckeOrdersPole

section DiskHeckeOrdersUnit

/-! A regular Laurent series with a coefficientwise Gauss bound becomes
restricted on each strictly smaller disk. In particular a perturbation
of one of size less than one has order zero there. -/

noncomputable section

open PowerSeries
open scoped LaurentSeries

namespace DiskHecke

variable {K : Type*} [NormedField K] {ρ σ e : ℝ} {R : PowerSeries K} {z : K}

theorem bound_smaller_disk (hR : DiskLog.Bound ρ (R : K⸨X⸩) e)
    (hσ : 0 < σ) (hlt : σ < ρ) : DiskDivision.Bound σ R e := by
  have hq := div_pos hσ hR.pos
  have hq' := (div_lt_one hR.pos).mpr hlt
  have ht (i : ℕ) : ‖coeff i R‖ * σ ^ i ≤ e * (σ / ρ) ^ i := by
    have hi := hR.le (i : ℤ)
    rw [LaurentSeries.coeff_coe_powerSeries, zpow_natCast] at hi
    calc
      _ = (‖coeff i R‖ * ρ ^ i) * (σ / ρ) ^ i := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero i hR.pos.ne')]
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (pow_nonneg hq.le i)
  refine ⟨hσ, (isRestricted_iff' σ R).mpr ?_, fun i => (ht i).trans ?_⟩
  · refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le i)) ht ?_
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul e
  · exact mul_le_of_le_one_right hR.nonneg (pow_le_one₀ hq.le hq'.le)

variable [IsUltrametricDist K] [CompleteSpace K]

theorem unit_smaller_disk (hR : DiskLog.Bound ρ ((R : K⸨X⸩) - 1) e)
    (he : e < 1) (hσ : 0 < σ) (hlt : σ < ρ) : DiskDivision.UnitOn σ R := by
  have ha : DiskLog.Bound ρ ((R - 1 : PowerSeries K) : K⸨X⸩) e := by
    rw [PowerSeries.coe_sub, PowerSeries.coe_one]
    exact hR
  have hb := (bound_smaller_disk ha hσ hlt).neg
  rw [neg_sub] at hb
  have hu := DiskDivision.UnitOn.one_sub hb he
  rwa [sub_sub_cancel] at hu

theorem regular_order_zero (hR : DiskLog.Bound ρ ((R : K⸨X⸩) - 1) e)
    (he : e < 1) (hz : ‖z‖ < σ) (hlt : σ < ρ) :
    DiskOrder.LaurentOrder σ z (R : K⸨X⸩) 0 := by
  have hu := unit_smaller_disk hR he ((norm_nonneg _).trans_lt hz) hlt
  refine ⟨0, R, ⟨hu.restricted, ?_⟩,
    DiskOrder.order_zero hu.restricted (hu.value_ne_zero hz.le)⟩
  rw [Nat.cast_zero, HahnSeries.single_zero_one, one_mul] <;> rfl

end DiskHecke

end
end DiskHeckeOrdersUnit

section DiskHeckeOrders

/-! Orders of disk numerator products on one common radius, including
points outside the support. The regular factor is handled independently
of the position of the other zeros. -/

noncomputable section

open ColemanLog DiskOrder PowerSeries
open scoped Classical LaurentSeries

namespace DiskHecke

variable {p : ℕ} [Fact p.Prime] {σ ρ e : ℝ} {d : Divisor p} {z : Disk p}
variable {R : PowerSeries ℂ_[p]}

theorem factor_order (σ : ℝ) (x z : Disk p) :
    LaurentOrder σ z.val (DiskLog.factor x.val) (if x = z then 1 else 0) := by
  have hr := restricted_linear σ x.val
  refine ⟨1, X - C x.val, ⟨hr, ?_⟩, ?_⟩
  · rw [map_sub, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Nat.cast_one, DiskLog.factor, mul_sub, mul_one,
      HahnSeries.single_mul_single, add_neg_cancel, one_mul]
  · by_cases hx : x = z
    · rw [if_pos hx, hx]
      exact ⟨1, isRestricted_one σ, by rw [DiskDivision.diskValue_one]; exact one_ne_zero,
        by rw [pow_one, mul_one]⟩
    · rw [if_neg hx]
      apply DiskOrder.order_zero hr
      have hv := DiskDivision.diskValue_poly (Polynomial.X - Polynomial.C x.val) z.val
      rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hv
      exact hv.trans_ne (sub_ne_zero.mpr (fun h => hx (Subtype.ext h.symm)))

private theorem order_one (σ : ℝ) (hz : z.val ≠ 0) :
    LaurentOrder σ z.val (1 : ℂ_[p]⸨X⸩) 0 := by
  simpa only [map_one] using (HasValue.const σ z.val 1).order_zero hz one_ne_zero

private theorem factor_pow_order (x : Disk p) (m : ℕ) (hz : z.val ≠ 0) (hr : ‖z.val‖ ≤ σ) :
    LaurentOrder σ z.val (DiskLog.factor x.val ^ m) (if x = z then m else 0) := by
  induction m with
  | zero =>
    rw [pow_zero, ite_self]
    exact order_one σ hz
  | succ m ih =>
    have h := ih.mul (factor_order σ x z) hr
    rw [pow_succ]
    by_cases hx : x = z
    · rw [if_pos hx, if_pos hx] at h
      rw [if_pos hx]
      exact h
    · rw [if_neg hx, if_neg hx, add_zero] at h
      rw [if_neg hx]
      exact h

private theorem product_order (s : Finset (Disk p)) (m : Disk p → ℕ)
    (hz : z.val ≠ 0) (hr : ‖z.val‖ ≤ σ) :
    LaurentOrder σ z.val (∏ x ∈ s, DiskLog.factor x.val ^ m x)
      (∑ x ∈ s, if x = z then m x else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact order_one σ hz
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (factor_pow_order x (m x) hz hr).mul ih hr

theorem numerator_order (d : Divisor p) (hz : z.val ≠ 0) (hr : ‖z.val‖ ≤ σ) :
    LaurentOrder σ z.val (numerator d) (d z).toNat := by
  have h := product_order d.support (fun x => (d x).toNat) hz hr
  rw [Finset.sum_ite_eq'] at h
  by_cases hm : z ∈ d.support
  · rw [if_pos hm] at h
    exact h
  · rw [if_neg hm] at h
    rw [Finsupp.notMem_support_iff.mp hm, Int.toNat_zero]
    exact h

/-- The same radius works simultaneously for all punctured points in the smaller disk. -/
theorem numerator_mul_order (d : Divisor p)
    (hR : DiskLog.Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) e) (he : e < 1)
    (hz : z.val ≠ 0) (hr : ‖z.val‖ < σ) (hs : σ < ρ) :
    LaurentOrder σ z.val (numerator d * (R : ℂ_[p]⸨X⸩)) (d z).toNat := by
  have h := (numerator_order d hz hr.le).mul (regular_order_zero hR he hr hs) hr.le
  rwa [Nat.add_zero] at h

theorem numerator_mul_order_quarter (d : Divisor p)
    (hR : DiskLog.Bound (1 / 2) ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2))
    (hz : z.val ≠ 0) (hr : ‖z.val‖ < 1 / 4) :
    LaurentOrder (1 / 4) z.val (numerator d * (R : ℂ_[p]⸨X⸩)) (d z).toNat :=
  numerator_mul_order d hR (by norm_num) hz hr (by norm_num)

end DiskHecke

end
end DiskHeckeOrders

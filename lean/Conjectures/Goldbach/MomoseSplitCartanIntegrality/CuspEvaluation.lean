import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisionTheorem
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LaurentModel
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspGenerators

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CuspEvaluation in the Goldbach archive (Apache-2.0).

section CuspEvalBasic

/-! Clearing a pole and controlling Laurent coefficients before evaluation. -/

noncomputable section

open scoped LaurentSeries
open PrincipalPart

namespace CuspEval

section Formal

variable {R : Type*} [CommRing R] {F G : R⸨X⸩} {m n : ℕ}

/-- The power series part of X^m F, retaining its constant term. -/
def clearPole (m : ℕ) (F : R⸨X⸩) : PowerSeries R :=
  PowerSeries.mk fun i => F.coeff ((i : ℤ) - (m : ℤ))

theorem coeff_clearPole (m : ℕ) (F : R⸨X⸩) (i : ℕ) :
    PowerSeries.coeff i (clearPole m F) = F.coeff ((i : ℤ) - (m : ℤ)) :=
  PowerSeries.coeff_mk i (fun n => F.coeff ((n : ℤ) - (m : ℤ)))

theorem exists_pole (F : R⸨X⸩) : ∃ m : ℕ, PoleLE F m := by
  refine ⟨(-F.order).toNat, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

theorem pole_mul (hF : PoleLE F m) (hG : PoleLE G n) : PoleLE (F * G) (m + n) := by
  rw [poleLE_iff, show -((m + n : ℕ) : ℤ) = -(m : ℤ) + -(n : ℤ) by omega, WithTop.coe_add]
  exact (add_le_add (poleLE_iff.mp hF) (poleLE_iff.mp hG)).trans
    HahnSeries.orderTop_add_le_mul

theorem coe_clearPole (hF : PoleLE F m) :
    (clearPole m F : R⸨X⸩) = HahnSeries.single (m : ℤ) 1 * F := by
  ext i
  rw [PowerSeries.coeff_coe, HahnSeries.coeff_single_mul, one_mul]
  split_ifs with hi
  · rw [hF (i - m) (by omega)]
  · rw [coeff_clearPole, ← Int.eq_natAbs_of_nonneg (le_of_not_gt hi)]

theorem clearPole_mul (hF : PoleLE F m) (hG : PoleLE G n) :
    clearPole (m + n) (F * G) = clearPole m F * clearPole n G := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, coe_clearPole (pole_mul hF hG), coe_clearPole hF, coe_clearPole hG,
    mul_mul_mul_comm (HahnSeries.single (m : ℤ) (1 : R)) F, HahnSeries.single_mul_single,
    one_mul, Nat.cast_add]

theorem clearPole_of_coe {P : PowerSeries R}
    (h : (P : R⸨X⸩) = HahnSeries.single (m : ℤ) 1 * F) : clearPole m F = P := by
  ext i
  rw [coeff_clearPole, ← LaurentSeries.coeff_coe_powerSeries P, h,
    HahnSeries.coeff_single_mul, one_mul]

theorem pole_of_coe {P : PowerSeries R}
    (h : (P : R⸨X⸩) = HahnSeries.single (m : ℤ) 1 * F) : PoleLE F m := by
  intro i hi
  have he := congrArg (fun G : R⸨X⸩ => G.coeff (i + m)) h
  change (P : R⸨X⸩).coeff (i + m) = (HahnSeries.single (m : ℤ) 1 * F).coeff (i + m) at he
  rw [PowerSeries.coeff_coe, if_pos (by omega), HahnSeries.coeff_single_mul,
    one_mul, add_sub_cancel_right] at he
  exact he.symm

theorem clearPole_coe (F : PowerSeries R) : clearPole 0 (F : R⸨X⸩) = F := by
  ext i
  rw [coeff_clearPole, Nat.cast_zero, sub_zero, LaurentSeries.coeff_coe_powerSeries]

theorem pole_coe (F : PowerSeries R) : PoleLE (F : R⸨X⸩) 0 := by
  intro i hi
  rw [PowerSeries.coeff_coe, if_pos (by omega)]

end Formal

variable {L : Type*} [NormedField L] {F G : L⸨X⸩}

/-- One bound works for all coefficients, including the principal part. -/
def CoeffBounded (F : L⸨X⸩) : Prop := ∃ B : ℝ, ∀ i : ℤ, ‖F.coeff i‖ ≤ B

namespace CoeffBounded

theorem single (i : ℤ) (a : L) : CoeffBounded (HahnSeries.single i a) := by
  refine ⟨‖a‖, fun j => ?_⟩
  rw [HahnSeries.coeff_single]
  split <;> simp

theorem zero : CoeffBounded (0 : L⸨X⸩) := ⟨0, fun i => by simp⟩

theorem one : CoeffBounded (1 : L⸨X⸩) := single 0 1

theorem scalar (a : L) : CoeffBounded (algebraMap L L⸨X⸩ a) := by
  rw [LaurentSeries.algebraMap_apply]
  exact single 0 a

theorem neg (hF : CoeffBounded F) : CoeffBounded (-F) := by
  obtain ⟨B, hB⟩ := hF
  refine ⟨B, fun i => ?_⟩
  rw [HahnSeries.coeff_neg, norm_neg]
  exact hB i

theorem add (hF : CoeffBounded F) (hG : CoeffBounded G) : CoeffBounded (F + G) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  refine ⟨A + B, fun i => ?_⟩
  rw [HahnSeries.coeff_add]
  exact (norm_add_le _ _).trans (add_le_add (hA i) (hB i))

theorem sub (hF : CoeffBounded F) (hG : CoeffBounded G) : CoeffBounded (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → L⸨X⸩}
    (h : ∀ i ∈ s, CoeffBounded (f i)) : CoeffBounded (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [IsUltrametricDist L]

theorem mul (hF : CoeffBounded F) (hG : CoeffBounded G) : CoeffBounded (F * G) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  have hA₀ := (norm_nonneg _).trans (hA 0)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  refine ⟨A * B, fun i => ?_⟩
  rw [HahnSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA₀ hB₀)
    fun ij _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA ij.1) (hB ij.2) (norm_nonneg _) hA₀

theorem pow (hF : CoeffBounded F) (n : ℕ) : CoeffBounded (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hF

theorem prod {ι : Type*} {s : Finset ι} {f : ι → L⸨X⸩}
    (h : ∀ i ∈ s, CoeffBounded (f i)) : CoeffBounded (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end CoeffBounded

/-- The common domain for all punctured open disk evaluations. -/
def boundedAlgebra (L : Type*) [NormedField L] [IsUltrametricDist L] : Subalgebra L L⸨X⸩ :=
  { carrier := {F | CoeffBounded F}, add_mem' := CoeffBounded.add
    zero_mem' := CoeffBounded.zero
    one_mem' := CoeffBounded.one
    mul_mem' := CoeffBounded.mul
    algebraMap_mem' := CoeffBounded.scalar }

end CuspEval

end
end CuspEvalBasic

section CuspEvalDisk

/-! Laurent evaluation on the punctured open disk of a complete ultrametric field. -/

noncomputable section

open scoped LaurentSeries
open PrincipalPart DiskDivision

namespace CuspEval

variable {L : Type*} [NormedField L] {z : L} {F G : L⸨X⸩} {m : ℕ}

/-- The two-sided Laurent sum. See `summable_eval` for convergence. -/
def eval (z : L) (F : L⸨X⸩) : L := ∑' i : ℤ, F.coeff i * z ^ i

theorem eval_single (z : L) (i : ℤ) (a : L) :
    eval z (HahnSeries.single i a) = a * z ^ i := by
  rw [eval, tsum_eq_single i]
  · rw [HahnSeries.coeff_single, if_pos rfl]
  · intro j hj
    rw [HahnSeries.coeff_single, if_neg hj, zero_mul]

theorem eval_zero (z : L) : eval z 0 = 0 := by simp [eval]

theorem eval_C (z a : L) : eval z (HahnSeries.C a) = a := by
  rw [HahnSeries.C_apply, eval_single, zpow_zero, mul_one]

theorem eval_one (z : L) : eval z 1 = 1 := eval_C z 1

theorem eval_algebraMap (z a : L) : eval z (algebraMap L L⸨X⸩ a) = a := by
  rw [LaurentSeries.algebraMap_apply, eval_C]

theorem eval_neg (z : L) (F : L⸨X⸩) : eval z (-F) = -eval z F := by
  simp only [eval, HahnSeries.coeff_neg, neg_mul, tsum_neg]

theorem eval_coe (z : L) (P : PowerSeries L) :
    eval z (P : L⸨X⸩) = diskValue P z := by
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have hs : Function.support (fun i : ℤ => (P : L⸨X⸩).coeff i * z ^ i) ⊆
      Set.range (fun n : ℕ => (n : ℤ)) := by
    intro i h
    by_cases hneg : i < 0
    · exfalso
      apply h
      change (P : L⸨X⸩).coeff i * z ^ i = 0
      rw [PowerSeries.coeff_coe, if_pos hneg, zero_mul]
    · exact ⟨i.toNat, Int.toNat_of_nonneg (le_of_not_gt hneg)⟩
  rw [eval, ← hi.tsum_eq hs, diskValue]
  exact tsum_congr fun n => by rw [LaurentSeries.coeff_coe_powerSeries, zpow_natCast]

private def shift (m n : ℕ) : ℤ := (n : ℤ) - (m : ℤ)

private theorem shift_injective (m : ℕ) : Function.Injective (shift m) := by
  intro i j hij
  unfold shift at hij
  omega

private theorem outside_shift (z : L) (hF : PoleLE F m) :
    ∀ i ∉ Set.range (shift m), F.coeff i * z ^ i = 0 := by
  intro i hi
  have h : i < -(m : ℤ) := by
    by_contra! h
    exact hi ⟨(i + m).toNat, by unfold shift; omega⟩
  rw [hF i h, zero_mul]

private theorem shift_term (hz₀ : z ≠ 0) (m : ℕ) (F : L⸨X⸩) :
    (fun i : ℤ => F.coeff i * z ^ i) ∘ shift m =
      fun n : ℕ => PowerSeries.coeff n (clearPole m F) * z ^ n / z ^ m := by
  funext n
  simp only [Function.comp_apply, shift, coeff_clearPole, zpow_sub₀ hz₀, zpow_natCast,
    mul_div_assoc]

theorem eval_eq_div (hz₀ : z ≠ 0) (hF : PoleLE F m) :
    eval z F = diskValue (clearPole m F) z / z ^ m := by
  have hs : Function.support (fun i : ℤ => F.coeff i * z ^ i) ⊆ Set.range (shift m) := by
    intro i hi
    by_contra h
    exact hi (outside_shift z hF i h)
  rw [eval, ← (shift_injective m).tsum_eq hs]
  change (∑' n, ((fun i : ℤ => F.coeff i * z ^ i) ∘ shift m) n) = _
  rw [shift_term hz₀, tsum_div_const, diskValue]

/-- Clearing any sufficiently large pole order gives the same evaluation. -/
theorem diskValue_clearPole (hz₀ : z ≠ 0) (hF : PoleLE F m) :
    diskValue (clearPole m F) z = z ^ m * eval z F := by
  rw [eval_eq_div hz₀ hF, mul_comm, div_mul_cancel₀ _ (pow_ne_zero m hz₀)]

theorem diskValue_of_coe (hz₀ : z ≠ 0) {P : PowerSeries L}
    (h : (P : L⸨X⸩) = HahnSeries.single (m : ℤ) 1 * F) :
    diskValue P z = z ^ m * eval z F := by
  rw [← clearPole_of_coe h, diskValue_clearPole hz₀ (pole_of_coe h)]

theorem CoeffBounded.restricted (hF : CoeffBounded F) (m : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) : PowerSeries.IsRestricted ρ (clearPole m F) := by
  obtain ⟨B, hB⟩ := hF
  refine (Bound.of_bounded (f := clearPole m F) (B := B) hρ hρ₁ ?_).restricted
  intro i
  rw [coeff_clearPole]
  exact hB _

variable [IsUltrametricDist L] [CompleteSpace L]

theorem summable_eval (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : CoeffBounded F) :
    Summable fun i : ℤ => F.coeff i * z ^ i := by
  obtain ⟨m, hm⟩ := exists_pole F
  rw [← (shift_injective m).summable_iff (f := fun i => F.coeff i * z ^ i)
    (outside_shift z hm), shift_term hz₀]
  exact (summable_diskValue (hF.restricted m (norm_pos_iff.mpr hz₀) hz)
    (z := z) le_rfl).div_const _

theorem eval_add (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : CoeffBounded F) (hG : CoeffBounded G) :
    eval z (F + G) = eval z F + eval z G := by
  simp only [eval, HahnSeries.coeff_add, add_mul]
  exact (summable_eval hz₀ hz hF).tsum_add (summable_eval hz₀ hz hG)

theorem eval_sub (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : CoeffBounded F) (hG : CoeffBounded G) :
    eval z (F - G) = eval z F - eval z G := by
  rw [sub_eq_add_neg, eval_add hz₀ hz hF hG.neg, eval_neg, sub_eq_add_neg]

theorem eval_sum (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) {ι : Type*} {s : Finset ι}
    {f : ι → L⸨X⸩} (h : ∀ i ∈ s, CoeffBounded (f i)) :
    eval z (∑ i ∈ s, f i) = ∑ i ∈ s, eval z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, eval_zero, Finset.sum_empty]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, CoeffBounded (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      eval_add hz₀ hz (h a (Finset.mem_insert_self ..)) (CoeffBounded.sum hs), ih hs]

theorem eval_mul (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : CoeffBounded F) (hG : CoeffBounded G) :
    eval z (F * G) = eval z F * eval z G := by
  obtain ⟨m, hm⟩ := exists_pole F
  obtain ⟨n, hn⟩ := exists_pole G
  have hz' := norm_pos_iff.mpr hz₀
  apply mul_left_cancel₀ (pow_ne_zero (m + n) hz₀)
  rw [← diskValue_clearPole hz₀ (pole_mul hm hn), clearPole_mul hm hn,
    diskValue_mul (hF.restricted m hz' hz) (hG.restricted n hz' hz) le_rfl,
    diskValue_clearPole hz₀ hm, diskValue_clearPole hz₀ hn, pow_add, mul_mul_mul_comm]

theorem eval_pow (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : CoeffBounded F) (n : ℕ) :
    eval z (F ^ n) = eval z F ^ n := by
  induction n with
  | zero => rw [pow_zero, eval_one, pow_zero]
  | succ n ih => rw [pow_succ, eval_mul hz₀ hz (hF.pow n) hF, ih, pow_succ]

theorem eval_prod (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) {ι : Type*} {s : Finset ι}
    {f : ι → L⸨X⸩} (h : ∀ i ∈ s, CoeffBounded (f i)) :
    eval z (∏ i ∈ s, f i) = ∏ i ∈ s, eval z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, eval_one, Finset.prod_empty]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, CoeffBounded (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      eval_mul hz₀ hz (h a (Finset.mem_insert_self ..)) (CoeffBounded.prod hs), ih hs]

def evalHom (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : boundedAlgebra L →ₐ[L] L where
  toFun F := eval z F.val
  map_zero' := eval_zero z
  map_one' := eval_one z
  map_add' F G := eval_add (F := F.val) (G := G.val) hz₀ hz F.property G.property
  map_mul' F G := eval_mul (F := F.val) (G := G.val) hz₀ hz F.property G.property
  commutes' a := eval_algebraMap z a

theorem evalHom_apply (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (F : boundedAlgebra L) :
    evalHom hz₀ hz F = eval z F.val := rfl

end CuspEval

end
end CuspEvalDisk

section CuspEvalRat

/-! Rational Laurent expansions with a common denominator at an arbitrary prime. -/

noncomputable section

open scoped LaurentSeries
open PrincipalPart DiskDivision

namespace CuspField.Bounded

variable {F G : ℚ⸨X⸩}

set_option maxHeartbeats 200000 in
theorem of_integral (h : ∀ i : ℤ, F.coeff i ∈ (⊥ : Subring ℚ)) : Bounded F :=
  ⟨1, Nat.one_pos, fun i => by simpa only [Nat.cast_one, one_mul] using h i⟩

set_option maxHeartbeats 200000 in
theorem zero : Bounded 0 := by
  apply of_integral
  intro i
  rw [HahnSeries.coeff_zero]
  exact zero_mem _

set_option maxHeartbeats 200000 in
theorem one : Bounded 1 := of_integral (IntegralPole.one (R := ℚ)).integral

set_option maxHeartbeats 200000 in
theorem single (i : ℤ) (a : ℚ) : Bounded (HahnSeries.single i a) := by
  refine ⟨a.den, Nat.pos_of_ne_zero a.den_nz, fun j => ?_⟩
  rw [HahnSeries.coeff_single]
  split
  · rw [mul_comm, Rat.mul_den_eq_num]
    exact intCast_mem _ _
  · rw [mul_zero]
    exact zero_mem _

set_option maxHeartbeats 200000 in
theorem scalar (a : ℚ) : Bounded (algebraMap ℚ ℚ⸨X⸩ a) := by
  rw [LaurentSeries.algebraMap_apply]
  exact single 0 a

set_option maxHeartbeats 200000 in
theorem neg (hF : Bounded F) : Bounded (-F) := by
  obtain ⟨a, ha, h⟩ := hF
  refine ⟨a, ha, fun i => ?_⟩
  rw [HahnSeries.coeff_neg, mul_neg]
  exact neg_mem (h i)

set_option maxHeartbeats 200000 in
theorem add (hF : Bounded F) (hG : Bounded G) : Bounded (F + G) := by
  obtain ⟨a, ha, hf⟩ := hF
  obtain ⟨b, hb, hg⟩ := hG
  refine ⟨a * b, Nat.mul_pos ha hb, fun i => ?_⟩
  rw [HahnSeries.coeff_add, Nat.cast_mul, mul_add, mul_assoc _ _ (F.coeff i),
    mul_assoc _ _ (G.coeff i),
    mul_left_comm (a : ℚ) (b : ℚ) (F.coeff i)]
  exact add_mem (mul_mem (natCast_mem _ _) (hf i)) (mul_mem (natCast_mem _ _) (hg i))

set_option maxHeartbeats 200000 in
theorem sub (hF : Bounded F) (hG : Bounded G) : Bounded (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

set_option maxHeartbeats 200000 in
theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℚ⸨X⸩}
    (h : ∀ i ∈ s, Bounded (f i)) : Bounded (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 200000 in
theorem mul (hF : Bounded F) (hG : Bounded G) : Bounded (F * G) := by
  obtain ⟨a, ha, hf⟩ := hF
  obtain ⟨b, hb, hg⟩ := hG
  refine ⟨a * b, Nat.mul_pos ha hb, fun i => ?_⟩
  rw [HahnSeries.coeff_mul, Nat.cast_mul, Finset.mul_sum]
  refine (⊥ : Subring ℚ).sum_mem fun ij _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_mem (hf ij.1) (hg ij.2)

set_option maxHeartbeats 200000 in
theorem pow (hF : Bounded F) (n : ℕ) : Bounded (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hF

set_option maxHeartbeats 200000 in
theorem prod {ι : Type*} {s : Finset ι} {f : ι → ℚ⸨X⸩}
    (h : ∀ i ∈ s, Bounded (f i)) : Bounded (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 200000 in
theorem substXPow (hF : Bounded F) (q : ℕ) [NeZero q] :
    Bounded (LaurentSeries.substXPow q F) := by
  obtain ⟨d, hd, h⟩ := hF
  refine ⟨d, hd, fun i => ?_⟩
  rw [LaurentSeries.coeff_substXPow_eq_ite]
  split
  · exact h _
  · rw [mul_zero]
    exact zero_mem _

end CuspField.Bounded

namespace CuspEval

open CuspField

variable {ℓ : ℕ} [Fact ℓ.Prime] {z : ℂ_[ℓ]} {F G : ℚ⸨X⸩} {m : ℕ}

set_option maxHeartbeats 200000 in
def extend (ℓ : ℕ) [Fact ℓ.Prime] : ℚ⸨X⸩ →+* ℂ_[ℓ]⸨X⸩ :=
  LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ])

set_option maxHeartbeats 200000 in
theorem coeff_extend (ℓ : ℕ) [Fact ℓ.Prime] (F : ℚ⸨X⸩) (i : ℤ) :
    (extend ℓ F).coeff i = algebraMap ℚ ℂ_[ℓ] (F.coeff i) :=
  LaurentSeries.coeff_mapRingHom (algebraMap ℚ ℂ_[ℓ]) F i

set_option maxHeartbeats 200000 in
private theorem norm_map_integral {L : Type*} [NormedField L] [IsUltrametricDist L]
    (ι : ℚ →+* L) {a : ℚ} (ha : a ∈ (⊥ : Subring ℚ)) : ‖ι a‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp ha
  rw [← hn, map_intCast ι]
  exact IsUltrametricDist.norm_intCast_le_one L n

set_option maxHeartbeats 200000 in
private theorem norm_map_denominator {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CharZero L] (ι : ℚ →+* L) {d : ℕ} (hd : 0 < d) {a : ℚ}
    (ha : (d : ℚ) * a ∈ (⊥ : Subring ℚ)) : ‖ι a‖ ≤ 1 / ‖(d : L)‖ := by
  have hd' : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h := norm_map_integral ι ha
  rw [map_mul ι, map_natCast ι, norm_mul] at h
  rw [le_div_iff₀ (norm_pos_iff.mpr hd'), mul_comm]
  exact h

set_option maxHeartbeats 200000 in
theorem norm_integral (ℓ : ℕ) [Fact ℓ.Prime] {a : ℚ} (ha : a ∈ (⊥ : Subring ℚ)) :
    ‖algebraMap ℚ ℂ_[ℓ] a‖ ≤ 1 :=
  norm_map_integral (algebraMap ℚ ℂ_[ℓ]) ha

set_option maxHeartbeats 200000 in
theorem bounded_extend (ℓ : ℕ) [Fact ℓ.Prime] (hF : Bounded F) :
    CoeffBounded (extend ℓ F) := by
  obtain ⟨d, hd, h⟩ := hF
  refine ⟨1 / ‖(d : ℂ_[ℓ])‖, fun i => ?_⟩
  rw [coeff_extend]
  exact norm_map_denominator (algebraMap ℚ ℂ_[ℓ]) hd (h i)

set_option maxHeartbeats 200000 in
theorem pole_extend (ℓ : ℕ) [Fact ℓ.Prime] (hF : PoleLE F m) :
    PoleLE (extend ℓ F) m := by
  intro i hi
  rw [coeff_extend, hF i hi, map_zero]

set_option maxHeartbeats 200000 in
/-- Evaluate a rational expansion by mapping its coefficients into C_ℓ. -/
def value (z : ℂ_[ℓ]) (F : ℚ⸨X⸩) : ℂ_[ℓ] := eval z (extend ℓ F)

set_option maxHeartbeats 200000 in
private theorem summable_of_coeff {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {t : L} (ht₀ : t ≠ 0) (ht : ‖t‖ < 1)
    (H : L⸨X⸩) (hH : CoeffBounded H) (a : ℤ → L) (ha : ∀ i, H.coeff i = a i) :
    Summable fun i : ℤ => a i * t ^ i := by
  refine (summable_eval ht₀ ht hH).congr fun i => ?_
  rw [ha i]

set_option maxHeartbeats 200000 in
theorem summable_value (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : Bounded F) :
    Summable fun i : ℤ => algebraMap ℚ ℂ_[ℓ] (F.coeff i) * z ^ i :=
  summable_of_coeff hz₀ hz (extend ℓ F) (bounded_extend ℓ hF)
    (fun i => algebraMap ℚ ℂ_[ℓ] (F.coeff i)) (coeff_extend ℓ F)

set_option maxHeartbeats 200000 in
def clearRat (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (F : ℚ⸨X⸩) : PowerSeries ℂ_[ℓ] :=
  clearPole m (extend ℓ F)

set_option maxHeartbeats 200000 in
theorem coeff_clearRat (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (F : ℚ⸨X⸩) (i : ℕ) :
    PowerSeries.coeff i (clearRat ℓ m F) = algebraMap ℚ ℂ_[ℓ] (F.coeff ((i : ℤ) - (m : ℤ))) := by
  rw [clearRat, coeff_clearPole, coeff_extend]

set_option maxHeartbeats 200000 in
theorem clearRat_eq_map (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (F : ℚ⸨X⸩) :
    clearRat ℓ m F = PowerSeries.map (algebraMap ℚ ℂ_[ℓ]) (clearPole m F) := by
  ext i
  rw [coeff_clearRat, PowerSeries.coeff_map, coeff_clearPole]

set_option maxHeartbeats 200000 in
theorem coe_clearRat (ℓ : ℕ) [Fact ℓ.Prime] (hF : PoleLE F m) :
    (clearRat ℓ m F : ℂ_[ℓ]⸨X⸩) = HahnSeries.single (m : ℤ) 1 * extend ℓ F :=
  coe_clearPole (pole_extend ℓ hF)

set_option maxHeartbeats 200000 in
theorem restricted_clearRat (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (hF : Bounded F) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) : PowerSeries.IsRestricted ρ (clearRat ℓ m F) :=
  (bounded_extend ℓ hF).restricted m hρ hρ₁

set_option maxHeartbeats 200000 in
theorem diskValue_clearRat (hz₀ : z ≠ 0) (hF : PoleLE F m) :
    diskValue (clearRat ℓ m F) z = z ^ m * value z F :=
  diskValue_clearPole hz₀ (pole_extend ℓ hF)

set_option maxHeartbeats 200000 in
theorem value_eq_div (hz₀ : z ≠ 0) (hF : PoleLE F m) :
    value z F = diskValue (clearRat ℓ m F) z / z ^ m :=
  eval_eq_div hz₀ (pole_extend ℓ hF)

set_option maxHeartbeats 200000 in
theorem value_single (z : ℂ_[ℓ]) (i : ℤ) (a : ℚ) :
    value z (HahnSeries.single i a) = algebraMap ℚ ℂ_[ℓ] a * z ^ i := by
  rw [value, extend, LaurentSeries.mapRingHom_single (algebraMap ℚ ℂ_[ℓ]) i a, eval_single]

set_option maxHeartbeats 200000 in
theorem value_algebraMap (z : ℂ_[ℓ]) (a : ℚ) :
    value z (algebraMap ℚ ℚ⸨X⸩ a) = algebraMap ℚ ℂ_[ℓ] a := by
  rw [value, extend, LaurentSeries.mapRingHom_algebraMap (algebraMap ℚ ℂ_[ℓ]) a, eval_algebraMap]

set_option maxHeartbeats 200000 in
theorem value_zero (z : ℂ_[ℓ]) : value z 0 = 0 := by rw [value, map_zero (extend ℓ), eval_zero]

set_option maxHeartbeats 200000 in
theorem value_one (z : ℂ_[ℓ]) : value z 1 = 1 := by rw [value, map_one (extend ℓ), eval_one]

set_option maxHeartbeats 200000 in
theorem value_neg (z : ℂ_[ℓ]) (F : ℚ⸨X⸩) : value z (-F) = -value z F := by
  unfold value
  rw [map_neg (extend ℓ) F, eval_neg]

set_option maxHeartbeats 200000 in
theorem value_add (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : Bounded F) (hG : Bounded G) :
    value z (F + G) = value z F + value z G := by
  unfold value
  rw [map_add (extend ℓ) F G]
  exact eval_add hz₀ hz (bounded_extend ℓ hF) (bounded_extend ℓ hG)

set_option maxHeartbeats 200000 in
theorem value_sub (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : Bounded F) (hG : Bounded G) :
    value z (F - G) = value z F - value z G := by
  rw [sub_eq_add_neg, value_add hz₀ hz hF hG.neg, value_neg, sub_eq_add_neg]

set_option maxHeartbeats 200000 in
theorem value_sum (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) {ι : Type*} {s : Finset ι}
    {f : ι → ℚ⸨X⸩} (h : ∀ i ∈ s, Bounded (f i)) :
    value z (∑ i ∈ s, f i) = ∑ i ∈ s, value z (f i) := by
  unfold value
  rw [map_sum (extend ℓ) f s]
  exact eval_sum (s := s) (f := fun i => extend ℓ (f i)) hz₀ hz
    (fun i hi => bounded_extend ℓ (h i hi))

set_option maxHeartbeats 200000 in
theorem value_mul (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : Bounded F) (hG : Bounded G) :
    value z (F * G) = value z F * value z G := by
  unfold value
  rw [map_mul (extend ℓ) F G]
  exact eval_mul hz₀ hz (bounded_extend ℓ hF) (bounded_extend ℓ hG)

set_option maxHeartbeats 200000 in
theorem value_div (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hFG : Bounded (F / G)) (hG : Bounded G)
    (hne : value z G ≠ 0) : value z (F / G) = value z F / value z G := by
  have hg : G ≠ 0 := fun h => hne (by rw [h, value_zero])
  apply (eq_div_iff hne).mpr
  rw [← value_mul hz₀ hz hFG hG, div_mul_cancel₀ _ hg]

set_option maxHeartbeats 200000 in
theorem value_pow (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : Bounded F) (n : ℕ) :
    value z (F ^ n) = value z F ^ n := by
  unfold value
  rw [map_pow (extend ℓ) F n]
  exact eval_pow hz₀ hz (bounded_extend ℓ hF) n

set_option maxHeartbeats 200000 in
theorem value_prod (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) {ι : Type*} {s : Finset ι}
    {f : ι → ℚ⸨X⸩} (h : ∀ i ∈ s, Bounded (f i)) :
    value z (∏ i ∈ s, f i) = ∏ i ∈ s, value z (f i) := by
  unfold value
  rw [map_prod (extend ℓ) f s]
  exact eval_prod (s := s) (f := fun i => extend ℓ (f i)) hz₀ hz
    (fun i hi => bounded_extend ℓ (h i hi))

set_option maxHeartbeats 200000 in
/-- Restrict the Laurent expansion to any algebra on which all images are bounded. -/
def valueHom {A : Type*} [CommRing A] [Algebra ℚ A] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)
    (e : A →ₐ[ℚ] ℚ⸨X⸩) (he : ∀ a, Bounded (e a)) : A →ₐ[ℚ] ℂ_[ℓ] where
  toFun a := value z (e a)
  map_zero' := (congrArg (value z) (map_zero e)).trans (value_zero z)
  map_one' := (congrArg (value z) (map_one e)).trans (value_one z)
  map_add' a b := (congrArg (value z) (map_add e a b)).trans (value_add hz₀ hz (he a) (he b))
  map_mul' a b := (congrArg (value z) (map_mul e a b)).trans (value_mul hz₀ hz (he a) (he b))
  commutes' a := (congrArg (value z) (e.commutes a)).trans (value_algebraMap z a)

set_option maxHeartbeats 200000 in
theorem valueHom_apply {A : Type*} [CommRing A] [Algebra ℚ A] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)
    (e : A →ₐ[ℚ] ℚ⸨X⸩) (he : ∀ a, Bounded (e a)) (a : A) :
    valueHom hz₀ hz e he a = value z (e a) := rfl

set_option maxHeartbeats 200000 in
def ratAlgebra : Subalgebra ℚ ℚ⸨X⸩ :=
  { carrier := {F | Bounded F}, add_mem' := Bounded.add
    zero_mem' := Bounded.zero
    one_mem' := Bounded.one
    mul_mem' := Bounded.mul
    algebraMap_mem' := Bounded.scalar }

set_option maxHeartbeats 200000 in
def ratHom (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : ratAlgebra →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz ratAlgebra.val fun F => F.property

set_option maxHeartbeats 200000 in
theorem ratHom_apply (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (F : ratAlgebra) :
    ratHom hz₀ hz F = value z F.val := rfl

end CuspEval

end
end CuspEvalRat

section CuspEvalExpand

/-! Substituting a power of the disk parameter in a Laurent expansion. -/

noncomputable section

open scoped LaurentSeries
open DiskDivision LaurentSeries

namespace CuspEval

variable {L : Type*} [NormedField L] {ℓ : ℕ} [Fact ℓ.Prime]

theorem CoeffBounded.substXPow {F : L⸨X⸩} (hF : CoeffBounded F) (q : ℕ) [NeZero q] :
    CoeffBounded (LaurentSeries.substXPow q F) := by
  obtain ⟨B, h⟩ := hF
  refine ⟨B, fun i => ?_⟩
  rw [coeff_substXPow_eq_ite]
  split
  · exact h _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (h 0)

/-- Reindex the full Laurent sum, including the negative exponents. -/
theorem eval_substXPow (q : ℕ) [NeZero q] (z : L) (F : L⸨X⸩) :
    eval z (substXPow q F) = eval (z ^ q) F := by
  have hi : Function.Injective (fun i : ℤ => (q : ℤ) * i) :=
    mul_right_injective₀ (NeZero.ne _)
  have hs : Function.support (fun i : ℤ => (substXPow q F).coeff i * z ^ i) ⊆
      Set.range (fun i : ℤ => (q : ℤ) * i) := by
    intro i h
    by_cases hdiv : (q : ℤ) ∣ i
    · exact ⟨i / q, Int.mul_ediv_cancel' hdiv⟩
    · exfalso
      apply h
      change (substXPow q F).coeff i * z ^ i = 0
      rw [coeff_substXPow_eq_ite, if_neg hdiv, zero_mul]
  unfold eval
  rw [← hi.tsum_eq hs]
  exact tsum_congr fun i => by rw [coeff_substXPow, zpow_mul, zpow_natCast]

theorem eval_dilate (q : ℕ) [NeZero q] (z : L) (F : L⸨X⸩) :
    eval z (PrincipalPart.dilate q F) = eval (z ^ q) F :=
  eval_substXPow q z F

theorem diskValue_expand (q : ℕ) (hq : q ≠ 0) (z : L) (F : PowerSeries L) :
    diskValue (PowerSeries.expand q hq F) z = diskValue F (z ^ q) := by
  letI : NeZero q := ⟨hq⟩
  simpa only [substXPow_coe, eval_coe] using eval_substXPow q z (F : L⸨X⸩)

theorem value_substXPow (q : ℕ) [NeZero q] (z : ℂ_[ℓ]) (F : ℚ⸨X⸩) :
    value z (substXPow q F) = value (z ^ q) F := by
  unfold value extend
  rw [mapRingHom_substXPow, eval_substXPow]

theorem value_dilate (q : ℕ) [NeZero q] (z : ℂ_[ℓ]) (F : ℚ⸨X⸩) :
    value z (PrincipalPart.dilate q F) = value (z ^ q) F :=
  value_substXPow q z F

theorem clearPole_substXPow {R : Type*} [CommRing R] (q : ℕ) [NeZero q] (m : ℕ) (F : R⸨X⸩) :
    clearPole (q * m) (substXPow q F) =
      PowerSeries.expand q (NeZero.ne q) (clearPole m F) := by
  ext i
  rw [coeff_clearPole, PowerSeries.coeff_expand, Nat.cast_mul]
  by_cases h : q ∣ i
  · rw [if_pos h, coeff_clearPole]
    have he : (i : ℤ) - q * (m : ℤ) = (q : ℤ) * (((i / q : ℕ) : ℤ) - m) := by
      rw [mul_sub, ← Nat.cast_mul q (i / q), Nat.mul_div_cancel' h]
    rw [he, coeff_substXPow]
  · have h' : ¬ (q : ℤ) ∣ (i : ℤ) - q * (m : ℤ) := by
      intro he
      apply h
      exact Int.natCast_dvd_natCast.mp ((dvd_sub_left (dvd_mul_right (q : ℤ) (m : ℤ))).mp he)
    rw [if_neg h, coeff_substXPow_eq_ite, if_neg h']

theorem clearRat_substXPow (ℓ : ℕ) [Fact ℓ.Prime] (q : ℕ) [NeZero q] (m : ℕ) (F : ℚ⸨X⸩) :
    clearRat ℓ (q * m) (substXPow q F) =
      PowerSeries.expand q (NeZero.ne q) (clearRat ℓ m F) := by
  unfold clearRat extend
  rw [mapRingHom_substXPow, clearPole_substXPow]

end CuspEval

end
end CuspEvalExpand

section CuspEvalJ

/-! Evaluation of the integral j-expansion and its power substitutions. -/

noncomputable section

open scoped LaurentSeries
open PhiPrime

namespace CuspEval

variable {ℓ : ℕ} [Fact ℓ.Prime] {z : ℂ_[ℓ]}

theorem map_coe {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : PowerSeries R) :
    LaurentSeries.mapRingHom f (P : R⸨X⸩) = (PowerSeries.map f P : S⸨X⸩) := by
  ext i
  simp [PowerSeries.coeff_coe, apply_ite f]

theorem value_coe (z : ℂ_[ℓ]) (P : PowerSeries ℚ) :
    value z (P : ℚ⸨X⸩) = DiskDivision.diskValue (PowerSeries.map (algebraMap ℚ ℂ_[ℓ]) P) z := by
  rw [value, extend, map_coe, eval_coe]

theorem bounded_padic (F : ℤ_[ℓ]⸨X⸩) :
    CoeffBounded (LaurentSeries.mapRingHom YapNorm.embed F) := by
  refine ⟨1, fun i => ?_⟩
  rw [LaurentSeries.coeff_mapRingHom, YapNorm.norm_embed]
  exact PadicInt.norm_le_one _

theorem eval_padic_coe (z : ℂ_[ℓ]) (P : PowerSeries ℤ_[ℓ]) :
    eval z (LaurentSeries.mapRingHom YapNorm.embed (P : ℤ_[ℓ]⸨X⸩)) = YapNorm.value P z := by
  rw [map_coe, eval_coe, DiskDivision.diskValue, YapNorm.value]
  exact tsum_congr fun i => by rw [PowerSeries.coeff_map]

theorem bounded_JOver (ℓ : ℕ) [Fact ℓ.Prime] : CoeffBounded (JOver ℂ_[ℓ]) := by
  rw [← map_JOver (YapNorm.embed (p := ℓ))]
  exact bounded_padic _

theorem eval_JOver (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    eval z (JOver ℂ_[ℓ]) = TateUnit.j z := by
  have h := congrArg (LaurentSeries.mapRingHom (YapNorm.embed (p := ℓ))) (JOver_Jinv ℓ)
  rw [map_mul, map_one, map_JOver] at h
  have he := congrArg (eval z) h
  rw [eval_mul hz₀ hz (bounded_JOver ℓ) (bounded_padic _), eval_padic_coe, eval_one] at he
  exact eq_inv_of_mul_eq_one_left he

theorem value_JOver (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    value z (JOver ℚ) = TateUnit.j z := by
  rw [value, extend, map_JOver, eval_JOver hz₀ hz]

theorem eval_substXPow_JOver (q : ℕ) [NeZero q] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    eval z (LaurentSeries.substXPow q (JOver ℂ_[ℓ])) = TateUnit.j (z ^ q) := by
  rw [eval_substXPow]
  apply eval_JOver (pow_ne_zero q hz₀)
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (NeZero.ne q)

theorem value_substXPow_JOver (q : ℕ) [NeZero q] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    value z (LaurentSeries.substXPow q (JOver ℚ)) = TateUnit.j (z ^ q) := by
  rw [value, extend, LaurentSeries.mapRingHom_substXPow, map_JOver, eval_substXPow_JOver q hz₀ hz]

theorem value_dilate_JOver (q : ℕ) [NeZero q] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    value z (PrincipalPart.dilate q (JOver ℚ)) = TateUnit.j (z ^ q) :=
  value_substXPow_JOver q hz₀ hz

end CuspEval

end
end CuspEvalJ

section CuspEvalModel

/-! Both expansion maps on the two-cusp ring and the one-cusp affine ring. -/

noncomputable section

open scoped LaurentSeries
open PrincipalPart CuspEval DiskDivision

namespace CuspField.Model

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  (D : Model p K) {ℓ : ℕ} [Fact ℓ.Prime] {z : ℂ_[ℓ]}

/-- The common domain can also be used for functions with poles away from the cusps. -/
def boundedAtBoth : Subalgebra ℚ K :=
  ratAlgebra.comap D.e ⊓ ratAlgebra.comap D.other

theorem mem_boundedAtBoth {f : K} :
    f ∈ D.boundedAtBoth ↔ Bounded (D.e f) ∧ Bounded (D.other f) := Iff.rfl

def evalBounded (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : D.boundedAtBoth →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz (D.e.comp D.boundedAtBoth.val) fun f => (D.mem_boundedAtBoth.mp f.property).1

def evalOtherBounded (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : D.boundedAtBoth →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz (D.other.comp D.boundedAtBoth.val) fun f =>
    (D.mem_boundedAtBoth.mp f.property).2

theorem both_bounded_affine (r : Relation p D.x D.y) {f : K} (hf : f ∈ D.o.affineRing) :
    Bounded (D.e f) ∧ Bounded (D.other f) :=
  D.both_bounded r ((D.affine_iff_integral r).mp hf).1

def evalR (r : Relation p D.x D.y) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : D.R →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz (D.e.comp D.R.val) fun f => (D.both_bounded r f.property).1

def evalOtherR (r : Relation p D.x D.y) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : D.R →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz (D.other.comp D.R.val) fun f => (D.both_bounded r f.property).2

def evalAffine (r : Relation p D.x D.y) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    D.o.affineRing →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz (D.e.comp D.o.affineRing.val) fun f => (D.both_bounded_affine r f.property).1

def evalOtherAffine (r : Relation p D.x D.y) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    D.o.affineRing →ₐ[ℚ] ℂ_[ℓ] :=
  valueHom hz₀ hz (D.other.comp D.o.affineRing.val) fun f =>
    (D.both_bounded_affine r f.property).2

variable (r : Relation p D.x D.y) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)

theorem evalBounded_apply (f : D.boundedAtBoth) :
    D.evalBounded hz₀ hz f = value z (D.e f.val) := rfl

theorem evalOtherBounded_apply (f : D.boundedAtBoth) :
    D.evalOtherBounded hz₀ hz f = value z (D.other f.val) := rfl

theorem evalR_apply (f : D.R) : D.evalR r hz₀ hz f = value z (D.e f.val) := rfl

theorem evalOtherR_apply (f : D.R) : D.evalOtherR r hz₀ hz f = value z (D.other f.val) := rfl

theorem evalAffine_apply (f : D.o.affineRing) :
    D.evalAffine r hz₀ hz f = value z (D.e f.val) := rfl

theorem evalOtherAffine_apply (f : D.o.affineRing) :
    D.evalOtherAffine r hz₀ hz f = value z (D.other f.val) := rfl

theorem evalR_left (f : D.R) : D.evalR r hz₀ hz f = value z (D.left f) := rfl

theorem evalOtherR_right (f : D.R) : D.evalOtherR r hz₀ hz f = value z (D.right f) := rfl

theorem evalOtherR_w (f : D.R) :
    D.evalOtherR r hz₀ hz f = D.evalR r hz₀ hz ⟨D.w f.val, D.w_mem r f.property⟩ := rfl

theorem evalAffine_eq_evalR (f : D.o.affineRing) :
    D.evalAffine r hz₀ hz f =
      D.evalR r hz₀ hz ⟨f.val, ((D.affine_iff_integral r).mp f.property).1⟩ := rfl

theorem evalOtherAffine_eq_evalOtherR (f : D.o.affineRing) :
    D.evalOtherAffine r hz₀ hz f =
      D.evalOtherR r hz₀ hz ⟨f.val, ((D.affine_iff_integral r).mp f.property).1⟩ := rfl

include r in
theorem restricted_clearAffine (ℓ : ℕ) [Fact ℓ.Prime] (f : D.o.affineRing) (m : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    PowerSeries.IsRestricted ρ (clearRat ℓ m (D.e f.val)) :=
  restricted_clearRat ℓ m (D.both_bounded_affine r f.property).1 hρ hρ₁

theorem diskValue_evalAffine (f : D.o.affineRing) {m : ℕ} (hf : PoleLE (D.e f.val) m) :
    diskValue (clearRat ℓ m (D.e f.val)) z = z ^ m * D.evalAffine r hz₀ hz f :=
  diskValue_clearRat hz₀ hf

theorem diskValue_evalOtherAffine (f : D.o.affineRing) :
    diskValue (clearRat ℓ 0 (D.other f.val)) z = D.evalOtherAffine r hz₀ hz f := by
  rw [diskValue_clearRat hz₀ ((D.affine_iff_integral r).mp f.property).2, pow_zero, one_mul,
    evalOtherAffine_apply]

end CuspField.Model

end
end CuspEvalModel

section CuspEval

/-! The two coordinate pairs at the classical cusps, over any completed algebraic closure. -/

noncomputable section

open Curve CuspEval

namespace CuspField

variable {ℓ : ℕ} [Fact ℓ.Prime] {z : ℂ_[ℓ]}

namespace Model

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  (D : Model p K) (r : Relation p D.x D.y) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)
  (hJ : D.e D.x = PhiPrime.JOver ℚ)

include hJ

theorem evalR_x :
    D.evalR r hz₀ hz ⟨D.x, subset_integralOver (Set.mem_singleton D.x)⟩ = TateUnit.j z := by
  change value z (D.e D.x) = _
  rw [hJ, value_JOver hz₀ hz]

theorem evalR_y :
    D.evalR r hz₀ hz ⟨D.y, D.y_integral r⟩ = TateUnit.j (z ^ p) := by
  change value z (D.e D.y) = _
  rw [D.hy, hJ, value_dilate_JOver p hz₀ hz]

theorem evalOtherR_x :
    D.evalOtherR r hz₀ hz ⟨D.x, subset_integralOver (Set.mem_singleton D.x)⟩ =
      TateUnit.j (z ^ p) := by
  change value z (D.other D.x) = _
  rw [D.other_x, D.hy, hJ, value_dilate_JOver p hz₀ hz]

theorem evalOtherR_y :
    D.evalOtherR r hz₀ hz ⟨D.y, D.y_integral r⟩ = TateUnit.j z := by
  change value z (D.other D.y) = _
  rw [D.other_y, hJ, value_JOver hz₀ hz]

end Model

namespace ClassicalJ

variable (p : ℕ) [Fact p.Prime] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)

include hz₀ hz

theorem value_x : value z ((model p).e (model p).x) = TateUnit.j z := by
  rw [expansion_x]
  exact value_JOver hz₀ hz

theorem value_y : value z ((model p).e (model p).y) = TateUnit.j (z ^ p) := by
  rw [(model p).hy, expansion_x]
  exact value_dilate_JOver p hz₀ hz

theorem value_other_x : value z ((model p).other (model p).x) = TateUnit.j (z ^ p) := by
  rw [(model p).other_x, value_y p hz₀ hz]

theorem value_other_y : value z ((model p).other (model p).y) = TateUnit.j z := by
  rw [(model p).other_y, value_x p hz₀ hz]

end ClassicalJ
end CuspField

end
end CuspEval

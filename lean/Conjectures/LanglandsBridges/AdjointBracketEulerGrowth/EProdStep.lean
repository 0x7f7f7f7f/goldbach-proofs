import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Defs

/-! Odd exterior factors and even symmetric factors. The coefficient
recursion at one factor is used on both sides of the growth estimate. -/

noncomputable section
open scoped Classical
open PowerSeries
namespace ABEG.Passage

def prodCoef (e : ℕ → ℕ) (n : ℕ) : ℝ :=
  let Z : PowerSeries ℝ := PowerSeries.X
  PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 n,
    (if Odd j then 1 + Z ^ j else (1 - Z ^ j)⁻¹) ^ e j)

abbrev PS := PowerSeries ℝ

def block (j : ℕ) : PS := if Odd j then 1 + X ^ j else (1 - X ^ j)⁻¹

def segment (e : ℕ → ℕ) (s : Finset ℕ) : PS := ∏ j ∈ s, block j ^ e j

theorem prodCoef_eq (e : ℕ → ℕ) (n : ℕ) :
    prodCoef e n = coeff n (segment e (Finset.Icc 1 n)) := rfl

structure Good (f : PS) : Prop where
  nonneg : ∀ n, 0 ≤ coeff n f
  base : coeff 0 f = 1

variable {f : PS} {j : ℕ}

theorem coeff_step (f : PS) (hj : 0 < j) (n : ℕ) :
    coeff n (f * block j) = coeff n f +
      if j ≤ n then coeff (n-j) (if Odd j then f else f * block j) else 0 := by
  have h : f * block j = f + (if Odd j then f else f * block j) * X ^ j := by
    unfold block
    split
    · rw [mul_add,mul_one]
    · have hc : constantCoeff (1 - X ^ j : PS) ≠ 0 := by simp [zero_pow hj.ne']
      have he : f * (1 - X ^ j)⁻¹ * (1 - X ^ j) = f := by
        rw [mul_assoc,PowerSeries.inv_mul_cancel _ hc,mul_one]
      rwa [mul_sub,mul_one,sub_eq_iff_eq_add] at he
  exact (congrArg (coeff n) h).trans (by rw [map_add,coeff_mul_X_pow'])

theorem good_one : Good 1 := by
  constructor
  · intro n
    rw [coeff_one]
    split <;> norm_num
  · rw [coeff_one,ite_eq_left rfl]

theorem Good.step (hf : Good f) (hj : 0 < j) : Good (f * block j) := by
  constructor
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [coeff_step _ hj]
      apply add_nonneg (hf.nonneg n)
      split
      · split
        · exact hf.nonneg _
        · exact ih _ (by omega)
      · exact le_rfl
  · rw [coeff_step _ hj,hf.base,ite_eq_right (Nat.not_le.mpr hj),add_zero]

theorem Good.power (hf : Good f) (hj : 0 < j) (m : ℕ) :
    Good (f * block j ^ m) := by
  induction m with
  | zero => simpa only [pow_zero,mul_one] using hf
  | succ m ih =>
    rw [pow_succ,← mul_assoc]
    exact ih.step hj

theorem good_segment (e : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) :
    Good (segment e s) := by
  induction s using Finset.induction_on with
  | empty => simpa only [segment,Finset.prod_empty] using good_one
  | @insert j s hj ih =>
    have h : Good (segment e s) := ih fun i hi => hs _ (Finset.mem_insert_of_mem hi)
    rw [segment,Finset.prod_insert hj,mul_comm]
    exact h.power (hs _ (Finset.mem_insert_self _ _)) _

theorem prodCoef_nonneg (e : ℕ → ℕ) (n : ℕ) : 0 ≤ prodCoef e n :=
  (good_segment e _ (fun _ h => (Finset.mem_Icc.mp h).1)).nonneg n

end ABEG.Passage

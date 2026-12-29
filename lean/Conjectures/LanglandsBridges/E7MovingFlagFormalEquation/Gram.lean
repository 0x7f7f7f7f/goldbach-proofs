import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.UnitSqrt

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K ι : Type} [Field K] [IsAlgClosed K] [CharP K 3]

private theorem sqrt_one {x : O K} (hx : constantCoeff x = 1) :
    ∃ y, y ^ 2 = x ∧ constantCoeff y = 1 := by
  obtain ⟨y, hy⟩ := unit_sqrt (x := x)
    (isUnit_iff_constantCoeff.mpr (hx.symm ▸ isUnit_one))
  have h : constantCoeff y ^ 2 = 1 := by rw [← map_pow, hy, hx]
  rcases sq_eq_one_iff.mp h with hp | hn
  · exact ⟨y, hy, hp⟩
  · exact ⟨-y, by rw [neg_sq, hy], by rw [map_neg, hn, neg_neg]⟩

-- Normalize the pivot row by the square root of its diagonal entry.
private theorem gram_row [DecidableEq ι] (p : ι) (b : ι → O K)
    (hb : ∀ j, constantCoeff (b j) = if p = j then 1 else 0) :
    ∃ v : ι → O K, (∀ j, constantCoeff (v j) = if p = j then 1 else 0) ∧
      (∀ j, v p * v j = b j) ∧ ∀ j, b j = 0 → v j = 0 := by
  obtain ⟨y, hy, hcy⟩ := sqrt_one (x := b p) (by simpa using hb p)
  have hn : constantCoeff y ≠ 0 := by rw [hcy]; exact one_ne_zero
  refine ⟨fun j => y⁻¹ * b j, ?_, ?_, ?_⟩
  · intro j
    rw [map_mul, constantCoeff_inv, hcy, inv_one, one_mul, hb]
  · intro j
    have hyp : y⁻¹ * b p = y := by
      rw [← hy, sq, ← mul_assoc, MvPowerSeries.inv_mul_cancel y hn, one_mul]
    change (y⁻¹ * b p) * (y⁻¹ * b j) = b j
    rw [hyp, ← mul_assoc, MvPowerSeries.mul_inv_cancel y hn, one_mul]
  · intro j hj
    change y⁻¹ * b j = 0
    rw [hj, mul_zero]

-- At each step the rows outside the active set vanish identically.
private theorem gram_rows [DecidableEq ι] (S : Finset ι) (B : ι → ι → O K)
    (hs : ∀ i j, B j i = B i j)
    (hb : ∀ i ∈ S, ∀ j, constantCoeff (B i j) = if i = j then 1 else 0)
    (hz : ∀ i ∉ S, ∀ j, B i j = 0) :
    ∃ A : ι → ι → O K,
      (∀ i ∈ S, ∀ j, constantCoeff (A i j) = if i = j then 1 else 0) ∧
      ∀ i j, ∑ k ∈ S, A k i * A k j = B i j := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    refine ⟨0, by simp, fun i j => ?_⟩
    rw [Finset.sum_empty, hz i (Finset.notMem_empty i)]
  | @insert p S hp ih =>
    obtain ⟨v, hv, he, hvz⟩ := gram_row p (B p) (hb p (Finset.mem_insert_self p S))
    let R := fun i j => B i j - v i * v j
    have hrs : ∀ i j, R j i = R i j := by
      intro i j
      unfold R
      rw [hs i j, mul_comm]
    have hrb : ∀ i ∈ S, ∀ j, constantCoeff (R i j) = if i = j then 1 else 0 := by
      intro i hi j
      have hpi : p ≠ i := by rintro rfl; exact hp hi
      unfold R
      rw [map_sub, map_mul, hv i, ite_eq_right hpi, zero_mul, sub_zero,
        hb i (Finset.mem_insert_of_mem hi)]
    have hrz : ∀ i ∉ S, ∀ j, R i j = 0 := by
      intro i hi j
      unfold R
      by_cases h : i = p
      · rw [h, he, sub_self]
      · have hi' : i ∉ insert p S := by simp [h, hi]
        have hv0 := hvz i ((hs i p).trans (hz i hi' p))
        rw [hz i hi', hv0, zero_mul, sub_zero]
    obtain ⟨A, ha, hA⟩ := ih R hrs hrb hrz
    refine ⟨Function.update A p v, ?_, ?_⟩
    · intro i hi j
      by_cases h : i = p
      · rw [h, Function.update_self, hv]
      · rw [Function.update_of_ne h, ha i ((Finset.mem_insert.mp hi).resolve_left h)]
    · intro i j
      rw [Finset.sum_insert hp, Function.update_self]
      have hh : ∑ k ∈ S, Function.update A p v k i * Function.update A p v k j = R i j := by
        rw [← hA i j]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkp : k ≠ p := by rintro rfl; exact hp hk
        rw [Function.update_of_ne hkp]
      rw [hh]
      exact add_sub_cancel _ _

-- Cholesky factorization with the factor reducing to the identity at the origin.
theorem gram [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (O K)) (hs : B.transpose = B)
    (hb : B.map constantCoeff = 1) :
    ∃ A : Matrix ι ι (O K), A.map constantCoeff = 1 ∧ A.transpose * A = B := by
  have hsym : ∀ i j, B j i = B i j := fun i j => congrFun (congrFun hs i) j
  have hcc : ∀ i ∈ (Finset.univ : Finset ι), ∀ j,
      constantCoeff (B i j) = if i = j then 1 else 0 := by
    intro i _ j
    rw [← Matrix.one_apply, ← hb]
    rfl
  obtain ⟨A, ha, hA⟩ := gram_rows Finset.univ B hsym hcc (by simp)
  refine ⟨Matrix.of A, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · rw [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply, ha i (Finset.mem_univ i)]
  · exact hA i j

end EMF

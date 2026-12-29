import Conjectures.TriangleLogSaving.Dg03.Defs

/-!
Directional differencing on a finite subset of the integer lattice.
The sum is extended by zero before applying Cauchy–Schwarz, as in the
one-dimensional transport in TriangleLogSaving.Pf16.Differences.
-/

namespace Dg03.VdC
noncomputable section
open Finset

abbrev Point := ℤ × ℤ × ℤ

def overlap (S : Finset Point) (v : Point) : Finset Point :=
  S.filter (fun z => z + v ∈ S)

private def pad (S : Finset Point) (g : Point → ℝ) (v z : Point) : ℝ :=
  if z + v ∈ S then g (z + v) else 0

private lemma translate {S U : Finset Point} {v : Point}
    (hv : ∀ z ∈ S, z - v ∈ U) (f g : Point → ℝ) :
    (∑ z ∈ U, f z * pad S g v z) = ∑ z ∈ S, f (z - v) * g z := by
  simp only [pad, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun z _ => z + v) (fun z _ => z - v) ?_ ?_ ?_ ?_ ?_
  · exact fun z hz => (mem_filter.mp hz).2
  · exact fun z hz => mem_filter.mpr ⟨hv z hz, by simpa using hz⟩
  · exact fun z _ => add_sub_cancel_right z v
  · exact fun z _ => sub_add_cancel z v
  · intro z _
    simp

private lemma cross {S U : Finset Point} {v : Point}
    (hv : ∀ z ∈ S, z - v ∈ U) (g : Point → ℝ) (w : Point) :
    (∑ z ∈ U, pad S g w z * pad S g v z) =
      ∑ z ∈ overlap S (w - v), g z * g (z + (w - v)) := by
  rw [translate hv, overlap, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [pad, show z - v + w = z + (w - v) by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-v)]]
  simp only [ite_mul, zero_mul, mul_comm (g z)]

private lemma squareSum (U : Finset Point) (T : ℕ) (F : ℕ → Point → ℝ) :
    (∑ z ∈ U, (∑ i ∈ range T, F i z)^2) =
      ∑ i ∈ range T, ∑ j ∈ range T, ∑ z ∈ U, F i z * F j z := by
  simp only [sq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  exact sum_comm

theorem shiftCS {S U : Finset Point} {T : ℕ} (v : ℕ → Point)
    (hv : ∀ i < T, ∀ z ∈ S, z - v i ∈ U)
    (f g : Point → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (hinv : ∀ i < T, ∀ z, f (z - v i) = f z)
    {D P : ℝ} (hP : 0 ≤ P) (hdiag : (∑ z ∈ S, g z ^ 2) ≤ D)
    (hoff : ∀ i < T, ∀ j < T, i ≠ j →
      (∑ z ∈ overlap S (v i - v j), g z * g (z + (v i - v j))) ≤ P) :
    ((T : ℝ) * ∑ z ∈ S, f z * g z) ^ 2 ≤
      (U.card : ℝ) * (T * (D + T * P)) := by
  let F := fun i => pad S g (v i)
  have hsum : (∑ z ∈ U, f z * ∑ i ∈ range T, F i z) =
      (T : ℝ) * ∑ z ∈ S, f z * g z := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ range T, ∑ z ∈ S, f z * g z := by
        refine sum_congr rfl fun i hi => ?_
        rw [show F i = pad S g (v i) from rfl, translate (hv i (mem_range.mp hi))]
        simp_rw [hinv i (mem_range.mp hi)]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_sum]
  have hfsq : (∑ z ∈ U, f z ^ 2) ≤ (U.card : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ U, (1 : ℝ)^2 :=
        sum_le_sum fun z _ => sq_le_sq.mpr (by simpa using hf z)
      _ = _ := by simp
  have hgsq : (∑ z ∈ U, (∑ i ∈ range T, F i z)^2) ≤ T * (D + T * P) := by
    rw [squareSum]
    calc
      _ ≤ ∑ _ ∈ range T, (D + T * P) := by
        refine sum_le_sum fun i hi => ?_
        calc
          _ ≤ ∑ j ∈ range T, ((if i = j then D else 0) + P) := by
            refine sum_le_sum fun j hj => ?_
            change (∑ z ∈ U, pad S g (v i) z * pad S g (v j) z) ≤ _
            rw [cross (hv j (mem_range.mp hj))]
            by_cases hij : i = j
            · subst j
              simp only [sub_self, overlap, add_zero, filter_mem_eq_inter, inter_self,
                ← sq, ite_true]
              exact hdiag.trans (le_add_of_nonneg_right hP)
            · rw [ite_eq_right hij, zero_add]
              exact hoff i (mem_range.mp hi) j (mem_range.mp hj) hij
          _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, card_range,
                         nsmul_eq_mul]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [← hsum]
  exact (sum_mul_sq_le_sq_mul_sq U f (fun z => ∑ i ∈ range T, F i z)).trans
    (mul_le_mul hfsq hgsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end
end Dg03.VdC

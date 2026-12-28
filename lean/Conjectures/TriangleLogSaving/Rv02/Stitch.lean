import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace TriangleRv02
open Finset

lemma variation_sq (ε n₀ : ℝ) (he : 0 < ε) (D : ℕ → ℝ) (s : Finset ℕ)
    (h : (∑ q ∈ s, |D (q+1) - D q|) ≤ Real.sqrt (ε/2)*n₀) :
    (∑ q ∈ s, (max 0 (D (q+1)-D q))^2) ≤ ε/2*n₀^2 := by
  calc
    _ ≤ ∑ q ∈ s, |D (q+1) - D q|^2 :=
      sum_le_sum fun _ _ => pow_le_pow_left₀ (le_max_left _ _)
        (max_le (abs_nonneg _) (le_abs_self _)) 2
    _ ≤ (∑ q ∈ s, |D (q+1) - D q|)^2 :=
      sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ (Real.sqrt (ε/2)*n₀)^2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ ε/2)]

set_option maxRecDepth 8192 in
theorem stitch (K Q : ℕ) (ε n₀ : ℝ) (he : 0 < ε) (hH : 1 ≤ Real.log K)
    (D : ℕ → ℝ)
    (lo : ∀ b : ℕ, b ≤ Nat.sqrt K → (b:ℝ) ≤ (Real.log K)^400 →
      (∑ q ∈ Ico Q b, |D (q+1)-D q|) ≤ Real.sqrt (ε/2)*n₀)
    (hi : ∀ s : Finset ℕ,
      (∀ n ∈ s, (n+1)^2 ≤ K ∧ Real.log K ^ 384 < ((n+1:ℕ):ℝ)) →
      (∑ n ∈ s, (max 0 (D (n+1)-D n))^2) ≤ ε/2*n₀^2) :
    (∑ q ∈ Ico Q (Nat.sqrt K), (max 0 (D (q+1)-D q))^2) ≤ ε*n₀^2 := by
  let H := Real.log K
  let b := min (Nat.sqrt K) ⌊H^384⌋₊
  have hb : b ≤ Nat.sqrt K := min_le_left _ _
  have hc : (b:ℝ) ≤ (Real.log K)^400 := by
    have hg : (b:ℝ) ≤ H^384 :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    exact hg.trans (pow_le_pow_right₀ hH (by decide : 384 ≤ 400))
  let s := Ico Q (Nat.sqrt K)
  have eq : s.filter (fun n => n < b) = Ico Q b := by
    ext n
    simp only [s,mem_filter,mem_Ico]
    omega
  have ht : ∀ n ∈ s.filter (fun n => ¬n < b),
      (n+1)^2 ≤ K ∧ Real.log K ^ 384 < ((n+1:ℕ):ℝ) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have hn' := (mem_Ico.mp h₁).2
    have hf : ⌊H^384⌋₊ ≤ n := by unfold b at h₂; omega
    refine ⟨Nat.le_sqrt'.mp hn',?_⟩
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one (H^384)).trans_le (add_le_add_left (Nat.cast_le.mpr hf) _)
  rw [← sum_filter_add_sum_filter_not s (fun n => n < b),eq]
  refine (add_le_add (variation_sq ε n₀ he D _ (lo b hb hc)) (hi _ ht)).trans ?_
  exact le_of_eq (by ring)

end TriangleRv02
end

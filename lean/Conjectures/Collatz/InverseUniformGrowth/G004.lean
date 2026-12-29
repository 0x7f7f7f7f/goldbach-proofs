import Conjectures.Collatz.InverseUniformGrowth.G016
section
 
noncomputable section
namespace MathFind.Bridge

open Finset Real Ternary.Cover
open scoped Classical

theorem clipped_next (j : ℕ) (x : ℤ) (w : Word) :
    probe (min (j+1) (ones w)) x w - probe (min j (ones w)) x w =
    score j x w := by
  by_cases hj : j < ones w
  · rw [min_eq_left (show j+1 ≤ ones w from hj),min_eq_left hj.le]
    simp [score,probe,hj,hj.le,show j+1 ≤ ones w from hj]
  · rw [min_eq_right (show ones w ≤ j+1 by omega),min_eq_right (not_lt.mp hj)]
    simp [score,hj]

theorem clipped_sum (j : ℕ) (x : ℤ) (w : Word) :
    probe (min j (ones w)) x w = 1 + ∑ i ∈ range j, score i x w := by
  have h := sum_range_sub (fun i => probe (min i (ones w)) x w) j
  simp_rw [clipped_next] at h
  have h0 : probe (min 0 (ones w)) x w = 1 := by simp [probe]
  rw [h0] at h
  linarith only [h]

theorem score_after_stop {i n : ℕ} {w : Word} (x : ℤ) (ht : i < ones (w.take n)) :
    score i x w = score i x (w.take n) := by
  have h := score_append i x (w.take n) (w.drop n) ht
  rwa [List.take_append_drop] at h

theorem flag_diff (d i h : ℕ) (x : ℤ) (w : Word) :
    flag d i h x (w.take ((h+1)*d)) =
    score i x (w.take ((h+1)*d)) - score i x (w.take (h*d)) := by
  have hle : h*d ≤ (h+1)*d := Nat.mul_le_mul_right _ (by omega)
  have ht : (w.take ((h+1)*d)).take (h*d) = w.take (h*d) := by
    rw [List.take_take,min_eq_left hle]
  unfold flag
  rw [ht]
  by_cases hz : ones (w.take (h*d)) ≤ i
  · rw [ite_eq_left hz]
    have h0 : score i x (w.take (h*d)) = 0 := by simp [score,not_lt.mpr hz]
    rw [h0,sub_zero]
  · rw [ite_eq_right hz]
    have h1 := score_after_stop (w := w.take ((h+1)*d)) (i := i) (n := h*d)
      x (by rw [ht];omega)
    rw [ht] at h1
    rw [h1,sub_self]

theorem score_blocks (d i n : ℕ) (x : ℤ) (w : Word) (hw : w.length = n*d) :
    score i x w =
      ∑ h ∈ range n, flag d i h x (w.take ((h+1)*d)) := by
  simp_rw [flag_diff]
  rw [sum_range_sub (fun h => score i x (w.take (h*d))) n]
  have ht : w.take (n*d) = w := List.take_of_length_le hw.le
  rw [ht,zero_mul,List.take_zero]
  simp [score,ones]

 
def onPrefix (N m : ℕ) (f : Word → ℝ) (u : Word) :=
  avg (N-m) (fun v => f (u++v))

theorem factor_prefix {m N : ℕ} (hm : m ≤ N) (f g : Word → ℝ) :
    avg N (fun w => f w * g (w.take m)) =
      avg m (fun u => onPrefix N m f u * g u) := by
  have h := avg_cat m (N-m) (fun w => f w * g (w.take m))
  rw [Nat.add_sub_of_le hm] at h
  rw [h]
  apply avg_eqOn
  intro u hu
  have h0 (v : Word) : (u++v).take m = u := by rw [← hu,List.take_left]
  have he (v : Word) : f (u++v)*g ((u++v).take m) = g u*f (u++v) := by
    rw [h0,mul_comm]
  simp_rw [he]
  rw [avg_mul,mul_comm]
  rfl

def blockTerm (d n i h : ℕ) (x : ℤ) (f : Word → ℝ) : ℝ :=
  avg ((h+1)*d) (fun u => onPrefix (n*d) ((h+1)*d) f u * flag d i h x u)

theorem clipped_identity (d n j : ℕ) (x : ℤ) (f : Word → ℝ) :
    avg (n*d) (fun w => f w * probe (min j (ones w)) x w) =
      avg (n*d) f + ∑ i ∈ range j, ∑ h ∈ range n, blockTerm d n i h x f := by
  let B := fun i h (w : Word) => f w * flag d i h x (w.take ((h+1)*d))
  have he (w : Word) (hw : w.length = n*d) :
      f w * probe (min j (ones w)) x w =
        f w + ∑ i ∈ range j, ∑ h ∈ range n, B i h w := by
    rw [clipped_sum,mul_add,mul_one,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [score_blocks d i n x w hw,mul_sum]
  rw [avg_eqOn _ he,avg_add,avg_sum _ _ (fun i w => ∑ h ∈ range n, B i h w)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [avg_sum _ _ (B i)]
  apply sum_congr rfl
  intro h hh
  exact factor_prefix (Nat.mul_le_mul_right d (show h+1 ≤ n from mem_range.mp hh))
    f (flag d i h x)


 
theorem clipped_bound {d n : ℕ} {f : Word → ℝ} {E : ℕ × ℕ → ℝ}
    (hf : ∀ w, f w ≤ 1) (he : Summable E) (hn : ∀ p, 0 ≤ E p)
    (hb : ∀ i h, h < n → ∀ x : ℤ, |blockTerm d n i h x f| ≤ E (i,h))
    (j : ℕ) (x : ℤ) :
    avg (n*d) (fun w => f w * probe (min j (ones w)) x w) ≤ 1 + ∑' p, E p := by
  rw [clipped_identity,he.tsum_prod]
  apply add_le_add
  · exact (avg_mono (n*d) (g := fun _ => 1) hf).trans_eq (avg_const _ _)
  · refine le_trans ?_ (he.prod.sum_le_tsum (range j)
      (fun i _ => tsum_nonneg (fun h => hn (i,h))))
    apply sum_le_sum
    intro i _
    refine le_trans ?_ ((he.prod_factor i).sum_le_tsum (range n) (fun h _ => hn (i,h)))
    exact sum_le_sum fun h hh => (le_abs_self _).trans (hb i h (mem_range.mp hh) x)

end MathFind.Bridge
end
end

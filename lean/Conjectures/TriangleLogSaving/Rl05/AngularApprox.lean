import Conjectures.TriangleLogSaving.Rl05.AngularTail

noncomputable section
namespace Twist.RL
open Osc Finset Real Set
variable {D : Device} {b : Base} {K : ℕ} {P : Arc D} {m : ℝ → ℝ} {t r : ℝ}

lemma height_near (h : Sized D b K) (hr : D.A.sum 0 r = 0) (hd : D.A.sum 1 r = 0)
    (ht : |t-r| ≤ b.w (-599990)) :
    |height D b K t - scale D b r * (t-r)^2| ≤ b.w (-27) := by
  have he := Angles.expansion hr t
  rw [Angles.order,if_pos hd] at he
  have hx : 100000 * |t-r| * |t-r|^2 ≤ b.w (-1200028) := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [b.pow] at h2
    exact b.mul_le (b.mul_le (h.num (by norm_num)) ht (abs_nonneg _) (k := -599989)
      (by decide)) h2 (sq_nonneg _) (by decide)
  have hu := (abs_norm_sub_norm_le _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (b.add_le (top_error h t) (he.trans hx) (k := -1200027) (by decide) (by decide)))
  rw [Angles.power_norm,sq_abs] at hu
  rw [height,scale,mul_assoc,← mul_sub,abs_mul,abs_of_pos (b.p _)]
  exact b.mul_le le_rfl hu (abs_nonneg _) (by decide)

lemma proxy_near (h : Sized D b K) (hm : Regular b m) (hr : r ∈ P.zeros)
    (hd : D.A.sum 1 r = 0) (ht : |t-r| ≤ b.w (-599990)) :
    |actual D b K m t - proxy D b m r t| ≤ penalty b r t := by
  rw [actual,proxy,if_pos hd,sub_sub_sub_cancel_right]
  have hv : 0 ≤ height D b K t := mul_nonneg (b.nn 1200000) (norm_nonneg _)
  have hp : 0 ≤ scale D b r := mul_nonneg (b.nn 1200000) (norm_nonneg (D.A.vec r))
  exact (shape_near hv (mul_nonneg hp (sq_nonneg (t-r))) (hm.lo t) (hm.pos r)
    (height_near h (P.at_zero hr) hd ht) (hm.diff ht)).trans (penalty_core ht)

lemma Arc.isolated (h : Sized D b K) (hp : P.Calibrated b) (hr : r ∈ P.zeros)
    (ht : |t-r| ≤ b.w (-599990)) {s : ℝ} (hs : s ∈ P.zeros) (hn : s ≠ r) :
    b.w (-599990) ≤ |t-s| := by
  by_contra he
  apply hn
  apply Angles.iso (P.at_zero hr) (P.at_zero hs)
  have hf := abs_sub_le s t r
  rw [abs_sub_comm s t] at hf
  have hg := hf.trans (b.add_le (le_of_not_ge he) ht (k := -599989) (by decide) (by decide))
  have hv := b.mul_le (h.num (show (100000:ℝ) ≤ 10^80 by norm_num)) hg (abs_nonneg _)
    (k := -1) (by decide)
  exact (hv.trans (hp.coeff _ hr).1).trans_lt (half_lt_self (P.vec_pos hr))

lemma Arc.far (h : Sized D b K) (hp : P.Calibrated b) (hm : Regular b m)
    (ht : t ∈ Icc P.a (P.a+2*π))
    (hd : ∀ r ∈ P.zeros, D.A.sum 1 r = 0 → b.w (-599990) ≤ |t-r|) :
    |actual D b K m t| ≤ b.w (-800000) + ∑ r ∈ P.zeros, penalty b r t := by
  have hn : 0 ≤ ∑ r ∈ P.zeros, penalty b r t := sum_nonneg (fun _ _ => penalty_nn ..)
  rcases hp.cover t ht with h0 | ⟨r,hr,ha⟩
  · have hf := recover h (b.small (show (-1199980:ℤ) ≤ 0 by decide))
      (show b.w (-1)*1 ≤ ‖D.A.sum 0 t‖ by rwa [mul_one])
    have hv := point_tail (hm.pos t) (hm.hi t) zero_le_one hf
    rw [one_pow,mul_one] at hv
    exact (hv.trans (b.le (by decide))).trans (le_add_of_nonneg_right hn)
  refine le_trans ?_ ((single_le_sum (f := fun r => penalty b r t) (fun _ _ => penalty_nn ..) hr).trans
    (le_add_of_nonneg_left (b.nn _)))
  by_cases he : D.A.sum 1 r = 0
  · rw [Angles.order,if_pos he] at ha
    have hi := pow_le_pow_left₀ (b.nn _) (hd r hr he) 2
    rw [b.pow] at hi
    exact double_tail (hm.pos t) (hm.hi t) (hd r hr he) (recover h hi ha)
  rw [Angles.order,if_neg he,pow_one] at ha
  rcases le_total |t-r| (b.w (-610000)) with hu | hu
  · have hv : 0 ≤ height D b K t := mul_nonneg (b.nn 1200000) (norm_nonneg _)
    exact (shape_small hv (hm.pos t)).trans (penalty_minor hu)
  exact simple_tail (hm.pos t) (hm.hi t) hu (recover h ((b.le (by decide)).trans hu) ha)

lemma Arc.difference (h : Sized D b K) (hp : P.Calibrated b) (hm : Regular b m)
    (ht : t ∈ Icc P.a (P.a+2*π)) :
    |actual D b K m t - ∑ r ∈ P.zeros, proxy D b m r t| ≤
      b.w (-800000) + 2 * ∑ r ∈ P.zeros, penalty b r t := by
  have hn : 0 ≤ ∑ r ∈ P.zeros, penalty b r t := sum_nonneg (fun _ _ => penalty_nn ..)
  by_cases hx : ∃ r ∈ P.zeros, D.A.sum 1 r = 0 ∧ |t-r| ≤ b.w (-599990)
  · obtain ⟨r,hr,he,htr⟩ := hx
    refine le_trans ?_ ((le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_left (b.nn _)))
    rw [← add_sum_erase P.zeros _ hr,← add_sum_erase P.zeros (fun r => penalty b r t) hr,← sub_sub]
    refine (abs_sub ..).trans (add_le_add (proxy_near h hm hr he htr)
      ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)))
    intro s hs
    obtain ⟨hne,hz⟩ := mem_erase.mp hs
    exact proxy_tail hp hm hz (fun _ => Arc.isolated h hp hr htr hz hne)
  have hd : ∀ r ∈ P.zeros, D.A.sum 1 r = 0 → b.w (-599990) ≤ |t-r| :=
    fun r hr he => le_of_not_ge (fun ht' => hx ⟨r,hr,he,ht'⟩)
  refine (abs_sub ..).trans ((add_le_add (Arc.far h hp hm ht hd)
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun r hr => proxy_tail hp hm hr (hd r hr))))).trans_eq ?_)
  ring

end Twist.RL
end

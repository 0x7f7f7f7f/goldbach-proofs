import Conjectures.TriangleLogSaving.Rl05.DeterministicDanger

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory Ruler
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {b : Base} {R : Ruler b} {u : Trio} {w T : ℝ}
  {O : Finset Occ} {f : ℂ → ℂ} {j : ℤ} {J : ℤ → Trio}

private def portion (R : Ruler b) (j : ℤ) (T : ℝ) (p : Duel) :=
  if p.1.1.im = 0 ∧ p.2.1.im = 0 then R.entryAt j T p else 0

private def scene (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) (w : ℝ) :=
  ∑ p ∈ O.offDiag, R.tape w p * portion R j T p

private lemma pair_sign {x y : ℂ} (hm : Matched x y) :
    (x.im = 0 ∧ y.im = 0) ↔ 0 ≤ splitSq x y := by
  constructor
  · intro he
    rw [splitSq,he.1,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact sq_nonneg _
  intro hs
  have hx : x.im = 0 := by
    rcases hm.edge with hx|he
    · exact hx
    rw [splitSq,he,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0)] at hs
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact ⟨hx,by rw [hm.vertical,hx,neg_zero]⟩

private lemma scene_bound (hj : j ∈ indices T) (R : Ruler b) (O : Finset Occ) (w : ℝ) :
    |scene R j T O w| ≤ funds j T O * 81 := by
  apply sum_crude hj (R := R)
  intro p hp
  rw [abs_mul,abs_of_nonneg (R.tape_nn ..)]
  apply (mul_le_of_le_one_left (abs_nonneg _) ((R.tape_le ..).trans (bell_le _))).trans
  unfold portion
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

private lemma small_scene (hj : j ∈ indices T) (hc : funds j T O ≤ b.w 20)
    (R : Ruler b) (w : ℝ) (u : Trio) :
    |scene R j T O w - frozen j T w * RL.pred R u| ≤ b.w 30 := by
  have hg : |frozen j T w * RL.pred R u| ≤ 2 := by
    unfold RL.pred
    split
    · exact R.guess_le ..
    rw [mul_zero, abs_zero]
    exact zero_le_two
  exact (abs_sub ..).trans (b.add_le ((scene_bound hj R O w).trans
    (b.mul_le hc (R.rich.num (by norm_num)) (by norm_num) (k := 21) le_rfl))
    (hg.trans b.w2) (by decide) (by decide))

private lemma scene_price (h : Scope O f j) (hj : j ∈ indices T) (hT : b.w 59000 ≤ T)
    (hc : funds j T O ≤ b.w 20) (hw : |w-j| ≤ 21/10) (ha : Approx f w R.q R.M u) :
    |scene R j T O w - frozen j T w * RL.pred R u| ≤ danger R u := by
  by_cases hb : b.w 30 ≤ danger R u
  · exact (small_scene hj hc R w u).trans hb
  have hn : ¬R.alert f w := fun ht => hb ((peril_alarm ha ht).trans (peril_le_danger ..))
  have hsign (p : Duel) (hp : p ∈ O.offDiag) (hx : R.close w p) :
      (p.1.1.im = 0 ∧ p.2.1.im = 0) ↔ 0 ≤ discr u := by
    have hm := h.matched hn hp hx.1 hx.2
    apply (pair_sign hm).trans
    by_contra he
    exact hb (danger_flip (known ha (h.pair hp) hx.1 hx.2) hm he)
  by_cases hd : 0 ≤ discr u
  · have he : scene R j T O w = R.stage j T O w := by
      apply sum_congr rfl
      intro p hp
      by_cases hx : R.close w p
      · rw [portion,if_pos ((hsign p hp hx).mpr hd)]
      rw [tape,if_neg hx,zero_mul,zero_mul]
    rw [he,RL.pred,if_pos hd]
    exact (h.stage_price hj hT hc hw ha).trans (peril_le_danger ..)
  have he : scene R j T O w = 0 := by
    apply sum_eq_zero
    intro p hp
    by_cases hx : R.close w p
    · rw [portion,if_neg (mt (hsign p hp hx).mp hd),mul_zero]
    rw [tape,if_neg hx,zero_mul]
  rw [he,RL.pred,if_neg hd,mul_zero,sub_zero,abs_zero]
  exact (danger_low R).nn u

private def allScenes (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) :=
  ∑ n ∈ R.nodes, scene R j T O (R.point j n)

private lemma scene_loss (h : Scope O f j) (hs : R.Sound f j J) (hj : j ∈ indices T)
    (hc : funds j T O ≤ b.w 20) :
    |RL.act R j T O - allScenes R j T O| ≤ b.w (-179975) + R.hazard J := by
  have he : allScenes R j T O = ∑ p ∈ O.offDiag, R.ribbon j p * portion R j T p := by
    unfold allScenes scene
    rw [sum_comm]
    exact sum_congr rfl fun p _ => (sum_mul ..).symm
  have hl (p : Duel) (hp : p ∈ O.offDiag) :
      |portion R j T p - R.ribbon j p * portion R j T p| ≤ fuel j T p * R.bill J := by
    unfold portion
    split
    · exact h.miss_bound hs hj hp
    rw [mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (fuel_nn ..) (R.bill_nn _)
  change |(∑ p ∈ O.offDiag, portion R j T p) - allScenes R j T O| ≤ _
  rw [he,← sum_sub_distrib]
  apply (sum_cost hl).trans
  apply (mul_le_mul_of_nonneg_right hc (R.bill_nn J)).trans_eq
  exact mul_div_cancel₀ _ (b.p 20).ne'

lemma deterministic {O : Finset Occ} {f : ℂ → ℂ} {j : ℤ} {J : ℤ → Trio}
    (h : Ruler.Scope O f j) (hs : R.Sound f j J) (hj : j ∈ indices T)
    (hT : b.w 59000 ≤ T) (hc : Ruler.funds j T O ≤ b.w 20) :
    |RL.act R j T O - expect R j T J| ≤
      b.w (-179975) + R.hazard J + ∑ n ∈ R.nodes, danger R (J n) := by
  apply (abs_sub_le _ (allScenes R j T O) _).trans
  apply add_le_add (scene_loss h hs hj hc)
  rw [allScenes,expect,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun n hn => scene_price h hj hT hc (point_bound hn j) (hs n hn))

end Twist.RL
end

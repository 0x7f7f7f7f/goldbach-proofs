import Conjectures.TriangleLogSaving.Rv02.Energy
import Conjectures.TriangleLogSaving.Rv03.Summary

noncomputable section
namespace TriangleRv02
open MeasureTheory PrimeRows TriangleRv03 Finset Function
variable {K p j : ℕ} {d : ℕ → ℝ} {a b c f : Ph K}
    {t E L A B C J : ℝ} {θ R : ℂ → ℂ}

lemma table_period (K : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (a b : ℕ → ℝ)
    (h : ∀ n ∈ Icc 1 K, ∃ m : ℤ, a n = b n + 2*Real.pi*m) :
    observation K t E L θ R a = observation K t E L θ R b := by
  exact sum_congr rfl fun j _ => response_period K t E L j θ R a b h

lemma model_turn (p : ℕ) (r : ℝ) (q : Package K t E L θ R A B C J)
    (hb : Valid d b) (h : ∀ x n, n ∈ Icc 1 K →
      ∃ m : ℤ, a x n = b (rotate p r x) n + 2*Real.pi*m) :
    modelMean K t E L θ R a = modelMean K t E L θ R b := by
  refine Eq.trans ?_ (shift_mean (rotate_mp K p r) (q.integrable hb))
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => table_period K t E L θ R _ _ (h x))

lemma same_law (hp : Pivot K p) (q : Package K t E L θ R A B C J) :
    SameLaw p (modelMean K t E L θ R) := by
  refine ⟨fun d => ?_,fun d r => ?_,fun d e he => ?_⟩
  · apply model_turn p (1/2) q
      (valid_usual hp.large ((Nat.pow_le_pow_left (Nat.sub_le p 1) 2).trans hp.low) d)
    exact fun x n hn => old_phase hp.prime (sq_le hp.low) d x hn
  · apply model_turn p r q (valid_usual hp.large hp.low d)
    exact fun x n hn => new_phase hp.prime (sq_le hp.low) r d x hn
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => table_period K t E L θ R _ _ ?_
    intro n hn
    exact ⟨0,by simp [usual,he n hn]⟩

lemma ticket_fixed (h : Pivot K p) (q : Package K t E L θ R A B C J)
    (hu : unitCost ≤ J) (hj : j < K)
    (ha : Member p d a) (hb : Member p d b) (hc : Member p d c) :
    Fixed (μ K) (disk K t E L j) replace
      (fun x => ticket (Real.sqrt p) (draw θ R a x) (draw θ R b x) (draw θ R c x))
      (J*Real.log K) := by
  have hx := (q.cont j hj).1
  have hy := (q.cont j hj).2
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.prime.pos)
  refine ⟨fun _ _ => budget_nn hs _ _ _,?_,?_,?_⟩
  · have h₁ := disk_meas q.lp (Valid.joint (ha.valid h) hx hy)
    have h₂ := disk_meas q.lp (Valid.joint (hb.valid h) hx hy)
    have h₃ := disk_meas q.lp (Valid.joint (hc.valid h) hx hy)
    exact (aestronglyMeasurable_const.add
      (aestronglyMeasurable_const.mul ((h₂.sub h₁).norm.pow 2))).add
      (aestronglyMeasurable_const.mul ((h₃.sub h₁).norm.pow 2))
  · intro x y z
    unfold ticket budget
    rw [Valid.replace_draw (ha.valid h),Valid.replace_draw (hb.valid h),
      Valid.replace_draw (hc.valid h)]
    simp only [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  · filter_upwards [ae_restrict_mem (sheet_compact (K:=K) (t:=t) (E:=E) (j:=j) q.lp).measurableSet] with z hz
    have he := energy h ha hb hc θ R z (q.amp j hj z hz) q.hp
    exact ⟨he.int,he.le.trans (mul_le_mul_of_nonneg_right hu (by linarith [q.hp]))⟩

lemma cell_unfold (K : ℕ) (t E L : ℝ) (j : ℕ) (θ R : ℂ → ℂ) (a : Ph K) :
    cellMean K t E L j θ R a =
    ∫ x, score (fun y => W K t E L j (draw θ R a y))
        (fun y => D K t E L j (draw θ R a y)) x ∂μ K := by
  simp only [cellMean,response,score,draw]

lemma rect_edge (q : Package K t E L θ R A B C J)
    (hj : j < K) (hl : 1 ≤ j) (hr : j+1 < K) (a b : Ph K) (x : X K) :
    ‖W K t E L j (draw θ R b x) - W K t E L j (draw θ R a x)‖ ≤
     B*L^2 * ∫ z, |lg (draw θ R b x z)-lg (draw θ R a x z)| ∂disk K t E L j := by
  simp only [draw,disk,lg]
  exact (q.screen j hj).edge hl hr _ _ (q.good_on j hj (b x)) (q.good_on j hj (a x))
    (q.regular (b x)).1 (q.regular (a x)).1

lemma rect_joint (q : Package K t E L θ R A B C J)
    (hj : j < K) (hl : 1 ≤ j) (hr : j+1 < K) (a b c f : Ph K) (x : X K) :
    let w := fun v => W K t E L j (draw θ R v x)
    let u := fun v => D K t E L j (draw θ R v x)
    ‖rect (w a) (w b) (w c) (w f)‖ + |rect (u a) (u b) (u c) (u f)| ≤
     B*L^2 * ∫ z, gap (draw θ R a x) (draw θ R b x)
        (draw θ R c x) (draw θ R f x) z ∂disk K t E L j := by
  simp only [draw,disk,lg,rect,gap]
  have hd := q.good_on j hj
  exact (q.screen j hj).mixed hl hr _ _ _ _ (hd (a x)) (hd (b x)) (hd (c x)) (hd (f x))
    (q.regular (a x)).1 (q.regular (b x)).1 (q.regular (c x)).1 (q.regular (f x)).1

set_option maxHeartbeats 300000 in
lemma rect_cell (h : Pivot K p) (q : Package K t E L θ R A B C J)
    (hu : unitCost ≤ J) (hj : j < K) (hl : 1 ≤ j) (hr : j+1 < K)
    (ha : Member p d a) (hb : Member p d b) (hc : Member p d c) (hf : Member p d f)
    (hs : Flat a b c f) :
    let T := cellMean K t E L j θ R
    |rect (T a) (T b) (T c) (T f)| ≤
      totalRate A B C J * Real.log K^16 * (p:ℝ)^(-(9/16):ℝ) := by
  letI := probability K
  letI := sheet_finite K t E q.lp j
  have hpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.prime.pos)
  have hv : 0 ≤ J*Real.log K := mul_nonneg (zero_le_one.trans q.charge) (zero_le_one.trans q.hp)
  have hdraw (x : X K) (z : ℂ) :
      draw θ R a x z + draw θ R f x z = draw θ R b x z + draw θ R c x z := by
    simp only [sample_draw]
    rw [add_add_add_comm, hs.sum x (θ z) z,add_add_add_comm]
  have hi := read_four
    (μ:=μ K) (ν:=disk K t E L j) (merge:=replace) (k:=fee K A C)
    (C:=costRate K A C * 10000) (B:=B*L^2) (D:=J*Real.log K) (P:=Real.sqrt p)
    (a:=draw θ R a) (b:=draw θ R b) (c:=draw θ R c) (d:=draw θ R f)
    (u:=fun x => W K t E L j (draw θ R a x)) (v:=fun x => W K t E L j (draw θ R b x))
    (w:=fun x => W K t E L j (draw θ R c x)) (r:=fun x => W K t E L j (draw θ R f x))
    (i:=fun x => D K t E L j (draw θ R a x)) (j:=fun x => D K t E L j (draw θ R b x))
    (l:=fun x => D K t E L j (draw θ R c x)) (m:=fun x => D K t E L j (draw θ R f x))
    (q.room hj) hpos hv
    (q.read hj (ha.valid h)) (q.read hj (hb.valid h))
    (q.read hj (hc.valid h)) (q.read hj (hf.valid h))
    (ticket_fixed h q hu hj ha hb hc) hdraw
    (rect_edge q hj hl hr a b) (rect_edge q hj hl hr a c) (fun x => rect_joint q hj hl hr a b c f x)
  simp only [cell_unfold]
  refine hi.trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg p),
    show (1/2:ℝ)*(-(9/8)) = -(9/16) by norm_num]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right q.coefficient (by positivity)

end TriangleRv02
end

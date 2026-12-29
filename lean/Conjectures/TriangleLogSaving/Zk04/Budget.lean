import Conjectures.TriangleLogSaving.Zk04.Count

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal


open Finset

private lemma range_facts {T : ℝ} (hT : 10 ≤ T) (z : ℂ) (hz : z.re < 4)
    (a : Root T) (n : ℕ) (hn : bucket z.im a = n) :
    let p := ‖10 + (a.val-1/2) - z‖
    let u := T-z.re
    5 ≤ p ∧ (n:ℝ) ≤ p ∧ u ≤ T*p ∧ (|z.im| ≤ u/4 → T ≤ 2*p) := by
  intro p u
  have hp : 9-z.re ≤ p := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re,Complex.add_re,Complex.re_ofNat,Complex.one_re,
      Complex.div_ofNat_re]
    linarith [a.property.1.1]
  have hq : |a.val.im-z.im| ≤ p := by
    unfold p
    simpa using Complex.abs_im_le_norm (10+(a.val-1/2)-z)
  have h1 : 5 ≤ p := by linarith
  have h2 : (n:ℝ) ≤ p := by
    rw [← hn]
    exact (Nat.floor_le (abs_nonneg _)).trans ((abs_abs_sub_abs_le _ _).trans hq)
  refine ⟨h1,h2,?_,?_⟩
  · unfold u
    nlinarith
  · intro hy
    have hh := (abs_sub_abs_le_abs_sub a.val.im z.im).trans hq
    unfold u at hy
    linarith [a.property.2]

private lemma logcap {T u y n p : ℝ} (ht : 10 ≤ T) (hu : 0 < u) (hn : 0 ≤ n)
    (hp : 5 ≤ p) (hnp : n ≤ p) (hup : u ≤ T*p) :
    let L := Real.log T + Real.log (1+(y/u)^2)
    1 ≤ L ∧ 1+Real.log (10+|y|+n) ≤ 10*p*L ∧
    (|y| ≤ u/4 → T ≤ 2*p → 1+Real.log (10+|y|+n) ≤ 10*p) := by
  let r := 1+(y/u)^2
  have hr : 1 ≤ r := by unfold r; linarith [sq_nonneg (y/u)]
  have ht0 : 0 < T := by linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have he : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le ht0]
    linarith [Real.exp_one_lt_d9]
  have hm : |y| ≤ r*u := by
    rw [← div_le_iff₀ hu,← abs_of_pos hu,← abs_div]
    unfold r
    nlinarith [sq_abs (y/u),sq_nonneg (|y/u|-1/2)]
  have htr : 10 ≤ T*r := by nlinarith
  have hw : 10+|y|+n ≤ T*r*(4*p) := by
    have hx := mul_le_mul_of_nonneg_left hup hr0.le
    nlinarith [mul_le_mul_of_nonneg_right htr hp0.le]
  have hl := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul ht0.ne' hr0.ne'] at hl
  have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < 4*p)
  have hll : 1 ≤ Real.log T + Real.log r := by linarith [Real.log_nonneg hr]
  refine ⟨hll,?_,?_⟩
  · change _ ≤ 10*p*(Real.log T+Real.log r)
    nlinarith
  · intro hy hpt
    have hh : |y/u| ≤ 1/4 := by rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]; linarith
    have hh' : r ≤ 2 := by
      unfold r
      nlinarith [sq_abs (y/u),abs_nonneg (y/u)]
    linarith [Real.log_le_sub_one_of_pos ht0,Real.log_le_sub_one_of_pos hr0]

private def cap : ℝ := 2000000000000000000
private lemma cap_pos : 0 < cap := by unfold cap; norm_num

private lemma crush {p L V n w : ℝ} (hp : 5 ≤ p) (hn : 0 ≤ n) (hnp : n ≤ p)
    (hv : 0 ≤ V) (hw : w ≤ 10*p*L) (hl : L ≤ 512*p^9*V) :
    (10/p)^12*(80*w) ≤ cap*V/(n+1)^2 := by
  have hp0 : 0 < p := by linarith
  have he : w ≤ 10*p*(512*p^9*V) :=
    hw.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hn' : (n+1)^2 ≤ (2*p)^2 := by gcongr; linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (10/p)^12*(80*(10*p*(512*p^9*V)))*(2*p)^2 := by gcongr
    _ = 1638400000000000000 * V := by field_simp; ring
    _ ≤ cap*V := by unfold cap; gcongr; norm_num

private lemma spike_le {T : ℝ} (hT : 10 ≤ T) (z : ℂ) (hz : z.re < 4)
    (a : Root T) (n : ℕ) (hn : bucket z.im a = n) :
    let L := Real.log T + Real.log (1+(z.im/(T-z.re))^2)
    let w := 1+Real.log (10+|z.im|+n)
    ‖spike a.val z‖*(80*w) ≤ cap*L/((n:ℝ)+1)^2 ∧
    (|z.im| ≤ (T-z.re)/4 → ‖spike a.val z‖*(80*w) ≤ cap*(1/T^9)/((n:ℝ)+1)^2) := by
  intro L w
  let p := ‖10+(a.val-1/2)-z‖
  obtain ⟨hp,hnp,hup,hp'⟩ := range_facts hT z hz a n hn
  obtain ⟨hl,hw,h'⟩ := logcap hT (show 0 < T-z.re by linarith)
    (y := z.im) (Nat.cast_nonneg (α:=ℝ) n) hp hnp hup
  have hT0 : 0 < T := by linarith
  have he : ‖spike a.val z‖ = (10/p)^12 := by
    unfold spike p
    rw [norm_pow,norm_div]
    norm_num
  rw [he]
  have hp0 : 1 ≤ p := by change 5 ≤ p at hp; linarith
  constructor
  · refine crush hp (by positivity) hnp (zero_le_one.trans hl) hw ?_
    have hm : 1 ≤ p^9 := one_le_pow₀ hp0
    exact le_mul_of_one_le_left (zero_le_one.trans hl) (by change 1 ≤ 512*p^9; linarith)
  · intro hy
    refine crush hp (by positivity) hnp (L := 1) (by positivity) (by rw [mul_one]; exact h' hy (hp' hy)) ?_
    have hm := pow_le_pow_left₀ hT0.le (hp' hy) 9
    rw [mul_pow] at hm
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),one_mul]
    norm_num at hm
    exact hm

private def decay (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2
private lemma dec_summable : Summable decay := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)
  unfold decay
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private lemma sumall {T : ℝ} (hT : 10 ≤ T) (z : ℂ) (A : Finset (Root T))
    (V : ℝ) (hv : 0 ≤ V) (hb : ∀ a : Root T, ∀ n : ℕ, bucket z.im a = n →
      ‖spike a.val z‖*(80*(1+Real.log (10+|z.im|+n))) ≤ cap*V/((n:ℝ)+1)^2) :
    ∑ a ∈ A, (ord a.val : ℝ) * ‖spike a.val z‖ ≤ (cap * ∑' n, decay n)*V := by
  classical
  let b : Root T → ℕ := bucket z.im
  have hc := cap_pos
  have hd (n : ℕ) (_ : n ∉ A.image b) : 0 ≤ decay n := by unfold decay;positivity
  rw [← sum_fiberwise_of_maps_to (t := A.image b) (g := b) (fun i hi => mem_image_of_mem b hi)]
  apply le_trans _ (show cap * V * (∑ n ∈ A.image b, decay n) ≤ _ from
    (mul_le_mul_of_nonneg_left (dec_summable.sum_le_tsum _ hd) (by positivity : 0 ≤ cap*V)).trans_eq
      (by ring))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  have h1 := Real.log_nonneg (show 1 ≤ 10+|z.im|+n by
    linarith [abs_nonneg z.im, Nat.cast_nonneg (α:=ℝ) n])
  let C := 80*(1+Real.log (10+|z.im|+n))
  have hC : 0 < C := by unfold C; positivity
  have ha := countSum hT (A.filter fun a => b a = n) z.im n (fun _ h => (mem_filter.mp h).2)
  have he : cap*V*decay n = cap*V/((n:ℝ)+1)^2 := by unfold decay; ring
  rw [he]
  apply (mul_le_mul_iff_left₀ hC).mp
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha
    (show 0 ≤ cap*V/((n:ℝ)+1)^2 by positivity) |>.trans_eq (mul_comm _ _))
  rw [sum_mul]
  refine sum_le_sum fun a h => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb a n (mem_filter.mp h).2) (by positivity)

theorem budget : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
    ∀ z : ℂ, z.re < 4 → ∀ A : Finset (Root T),
       let s := ∑ a ∈ A, (ord a.val : ℝ) * ‖spike a.val z‖
       s ≤ D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2)) ∧
       (|z.im| ≤ (T-z.re)/4 → s ≤ 1/T^8) := by
  let K := cap * ∑' n, decay n
  let D := max K 1
  refine ⟨D,le_max_right _ _,?_⟩
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop D] with T hT hD
  intro z hz A s
  have hT0 : 0 < T := by linarith
  have hl := Real.log_nonneg (show 1 ≤ T by linarith)
  have hv := Real.log_nonneg (show 1 ≤ 1+(z.im/(T-z.re))^2 by linarith [sq_nonneg (z.im/(T-z.re))])
  constructor
  · exact (sumall hT z A _ (add_nonneg hl hv) fun a n hn => (spike_le hT z hz a n hn).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hl hv))
  · intro hy
    exact (sumall hT z A (1/T^9) (by positivity) fun a n hn =>
      (spike_le hT z hz a n hn).2 hy).trans ((mul_le_mul_of_nonneg_right
        ((le_max_left K 1).trans hD) (by positivity : 0 ≤ 1/T^9)).trans_eq (by field_simp))

end Causal

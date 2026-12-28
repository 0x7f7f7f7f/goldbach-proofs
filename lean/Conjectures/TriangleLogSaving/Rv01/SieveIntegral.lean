import Conjectures.TriangleLogSaving.Rv01.SieveRange

noncomputable section
namespace TriangleRv01.Sieve.Probe
open Finset MeasureTheory Real
open scoped Classical

variable {c : Case} (d : Probe c) {a : ℝ} {n m : ℕ}

def bound (a : ℝ) := d.B * (20*(1+c.H)) * exp (delta c*(a-d.u))

lemma core (ha : 0 ≤ a) (hk : 0 < c.K)
    (hn : d.firstN a ≤ d.lastN a) :
    ‖(∑ n ∈ Ico (d.firstN a) (d.lastN a), d.term a n) -
      d.segment (pt a (d.firstN a)) (pt a (d.lastN a))‖ ≤
        2*d.B*exp (a-d.u)*(1+c.H) := by
  let N := d.firstN a
  let M := d.lastN a
  have hN : 0 < N := d.start_pos a
  have hM : 0 < M := hN.trans_le hn
  have hm : pt a M ≤ d.v := (d.stop_iff hM).mp le_rfl
  have hu (n) (h : n ∈ Ico N M) : d.u ≤ pt a n :=
    (d.start_le a).trans (pt_mono a hN (mem_Ico.mp h).1)
  have hv (n) (h : n ∈ Ico N M) : pt a (n+1) ≤ d.v :=
    (pt_mono a (Nat.succ_pos n) (mem_Ico.mp h).2).trans hm
  have hpos (n) (h : n ∈ Ico N M) : 0 < n := hN.trans_le (mem_Ico.mp h).1
  have hi (n) (h : n ∈ Ico N M) : IntervalIntegrable d.f volume (pt a n) (pt a (n+1)) :=
    d.integrable (hu _ h) (pt_mono a (hpos _ h) (Nat.le_succ n)) (hv _ h)
  have hs : Ico N M ⊆ Icc 1 c.K := by
    intro n h
    exact mem_Icc.mpr ⟨hpos _ h, (mem_Ico.mp h).2.le.trans (d.stop_cap hk ha)⟩
  have hb := d.pos
  have hh : (∑ n ∈ Ico N M, (n:ℝ)⁻¹) ≤ 1+c.H :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (harmonic_sum _)
  rw [segment,← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := pt a) hn (fun n hh => hi n (mem_Ico.mpr hh)),
    ← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*d.B*exp (a-d.u)))
  rw [mul_sum]
  refine sum_le_sum fun n h => (d.cell (hpos _ h) (hu _ h) (hv _ h)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.reciprocal (hpos _ h) (hu _ h)) (by positivity))
    (by positivity)

private lemma combine {x y a b z : ℂ} :
    ‖x + y - (a + z + b)‖ ≤ ‖x-z‖ + ‖y‖ + ‖a‖ + ‖b‖ := by
  rw [show x+y-(a+z+b) = (x-z+y)-a-b by ring]
  apply (norm_sub_le ..).trans
  apply add_le_add _ le_rfl
  apply (norm_sub_le ..).trans
  exact add_le_add (norm_add_le ..) le_rfl

lemma fine (ha : 0 ≤ a) (hk : 0 < c.K) :
    ‖(∑ n ∈ d.rows a, d.term a n) - d.segment d.u d.v‖ ≤
       d.B * (20*(1+c.H)) * exp (a-d.u) := by
  have hb := d.pos
  have hH : 0 ≤ c.H := log_natCast_nonneg _
  have h₁ : 0 ≤ d.B * exp (a-d.u) := by positivity
  have h₂ : 0 ≤ d.B * exp (a-d.u) * c.H := by positivity
  rw [d.rows_eq hk ha]
  by_cases hn : d.firstN a ≤ d.lastN a
  · let N := d.firstN a
    let M := d.lastN a
    have hN : 0 < N := d.start_pos a
    have hM : 0 < M := hN.trans_le hn
    have h3 : pt a M ≤ d.v := (d.stop_iff hM).mp le_rfl
    have h4 : pt a N ≤ pt a M := pt_mono a hN hn
    have h5 : d.u ≤ pt a N := d.start_le _
    have h6 := h5.trans h4
    have he : d.segment d.u d.v = d.segment d.u (pt a N) +
        d.segment (pt a N) (pt a M) + d.segment (pt a M) d.v := by
      rw [segment,segment,segment,segment,
        intervalIntegral.integral_add_adjacent_intervals
          (d.integrable le_rfl h5 (h4.trans h3)) (d.integrable h5 h4 h3),
        intervalIntegral.integral_add_adjacent_intervals (d.integrable le_rfl h6 h3)
          (d.integrable h6 h3 le_rfl)]
    rw [he,← Ico_add_one_right_eq_Icc,sum_Ico_succ_top hn]
    apply combine.trans
    have hl := (d.short le_rfl h5 (h4.trans h3)).trans
      (mul_le_mul_of_nonneg_left (d.start_price a) hb)
    have hr := (d.short h6 h3 le_rfl).trans
      (mul_le_mul_of_nonneg_left (d.stop_price hn) hb)
    have ht := (d.term_le ⟨h6,h3⟩).trans
      (mul_le_mul_of_nonneg_left (d.reciprocal hM h6) hb)
    apply (add_le_add (add_le_add (add_le_add (d.core ha hk hn) ht) hl) hr).trans
    linarith
  rw [Icc_eq_empty_of_lt (lt_of_not_ge hn),sum_empty,zero_sub,norm_neg]
  have hv : d.v ≤ pt a (d.firstN a) := le_of_not_ge
    (fun h => hn ((d.stop_iff (d.start_pos a)).mpr h))
  apply (d.short le_rfl d.order le_rfl).trans
  apply (mul_le_mul_of_nonneg_left ((sub_le_sub_right hv _).trans (d.start_price a)) hb).trans
  linarith

lemma rough (a : ℝ) :
    ‖(∑ n ∈ d.rows a, d.term a n) - d.segment d.u d.v‖ ≤ d.B*(20*(1+c.H)) := by
  have hm : (∑ n ∈ d.rows a, (n:ℝ)⁻¹) ≤ 1+c.H :=
    (sum_le_sum_of_subset_of_nonneg (show d.rows a ⊆ Icc 1 c.K from filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (harmonic_sum _)
  have ht : ‖∑ n ∈ d.rows a, d.term a n‖ ≤ d.B * (1+c.H) := by
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hm d.pos)
    rw [mul_sum]
    exact sum_le_sum fun n hn => d.term_le (d.rows_mem.mp hn).2
  apply (norm_sub_le ..).trans
  apply (add_le_add ht (d.short le_rfl d.order le_rfl)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ d.pos
  linarith [d.first,d.order,d.last]

lemma bound_nn (a : ℝ) : 0 ≤ d.bound a := by
  have hb := d.pos
  have hH : 0 ≤ c.H := log_natCast_nonneg _
  unfold bound
  positivity

lemma basic (h : Stage c) (ha : 0 ≤ a) :
    ‖(∑ n ∈ d.rows a, d.term a n) - d.segment d.u d.v‖ ≤ d.bound a := by
  have hb := d.pos
  have hH := h.H_pos
  rcases le_total a d.u with hu|hu
  · have hk : 0 < c.K := lt_of_lt_of_le (by decide : 0 < 1000) h.time.large
    apply (d.fine ha hk).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    exact le_mul_of_le_one_left (sub_nonpos.mpr hu) h.delta_one
  apply (d.rough a).trans
  exact le_mul_of_one_le_right (by positivity)
    (one_le_exp (mul_nonneg h.delta_pos.le (sub_nonneg.mpr hu)))

end TriangleRv01.Sieve.Probe
end

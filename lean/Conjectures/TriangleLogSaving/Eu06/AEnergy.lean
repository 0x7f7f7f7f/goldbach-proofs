import Conjectures.TriangleLogSaving.Ek04.FreqDelta
import Mathlib.NumberTheory.Divisors

/- A pair at a common vertex v has either equal endpoints or difference with
   a positive representative divisible by v, up to sign. This lets us perform
   Cauchy–Schwarz over all vertices without charging the large degrees twice. -/
noncomputable section
open Finset EK04 EK04.Freq
open scoped BigOperators Classical
namespace EU6.Mix
variable {P : ℕ} [Fact P.Prime]

private def corr (H : ZMod P → ℝ) (t : ZMod P) : ℝ := |𝔼 u, H u * H (u+t)|

private lemma corr_bound (H : ZMod P → ℝ) (hH : ∀ u, |H u| ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hF : ∀ i, ‖coeff H i‖ ≤ η) : ∑ t, corr H t ≤ (P:ℝ) * η := by
  have h := coeff_delta_small H hH η hF 1 0 one_ne_zero
  have he (t : ZMod P) : ‖coeff (delta H (1*t)) 0‖ = corr H t := by
    simp only [coeff, one_mul, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
      ← ofReal_avg, Complex.norm_real, Real.norm_eq_abs]
    rfl
  simp only [he] at h
  have hc := expect_mul_sq_le_sq_mul_sq univ (corr H) (fun _ => 1)
  simp only [one_pow, mul_one, Fintype.expect_const] at hc
  rw [← Fintype.card_mul_expect, ZMod.card]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (hc.trans h) hη) (by positivity)

private def divis (t : ZMod P) := t.val.divisors ∪ (-t).val.divisors

private def weight (H : ZMod P → ℝ) (v : ℕ) (t : ZMod P) : ℝ :=
  (if t = 0 then 1 else 0) + (if v ∈ divis t then corr H t else 0)

private lemma weight_nn (H : ZMod P → ℝ) (v : ℕ) (t : ZMod P) : 0 ≤ weight H v t := by
  unfold weight corr
  split <;> split <;> positivity

private lemma sum_weight (H : ZMod P → ℝ) (hH : ∀ u, |H u| ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hF : ∀ i, ‖coeff H i‖ ≤ η) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ n < P, (n.divisors.card : ℝ) ≤ D) (V : Finset ℕ) :
    ∑ v ∈ V, ∑ t, weight H v t ≤ (V.card:ℝ) + 2 * D * (P * η) := by
  have hc (t : ZMod P) : ((V.filter fun v => v ∈ divis t).card:ℝ) ≤ 2 * D := by
    have hs : (V.filter fun v => v ∈ divis t) ⊆ divis t := fun _ hv => (mem_filter.mp hv).2
    have hu := (card_le_card hs).trans (card_union_le t.val.divisors (-t).val.divisors)
    refine le_trans (b:= (t.val.divisors.card:ℝ) + (-t).val.divisors.card) (by exact_mod_cast hu) ?_
    rw [two_mul]
    exact add_le_add (hdiv _ t.val_lt) (hdiv _ (-t).val_lt)
  simp only [weight, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    nsmul_eq_mul, mul_one]
  refine add_le_add le_rfl ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (corr_bound H hH η hη hF) (by positivity :
    0 ≤ 2 * D))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc t) (abs_nonneg _)

private lemma mem_divis (v : ℕ) (x y : ZMod P) (hx : v ∣ x.val) (hy : v ∣ y.val)
    (hne : x-y ≠ 0) : v ∈ divis (x-y) := by
  have aux {x y : ZMod P} (hx : v ∣ x.val) (hy : v ∣ y.val)
      (hne : x-y ≠ 0) (h : y.val ≤ x.val) : v ∈ (x-y).val.divisors := by
    refine Nat.mem_divisors.mpr ⟨?_,(ZMod.val_pos.mpr hne).ne'⟩
    rw [ZMod.val_sub h]
    exact Nat.dvd_sub hx hy
  apply mem_union.mpr
  rcases le_total y.val x.val with h | h
  · exact Or.inl (aux hx hy hne h)
  · right
    rw [neg_sub]
    exact aux hy hx (by rwa [← neg_sub, neg_ne_zero]) h

private lemma one_row (H : ZMod P → ℝ) (hH : ∀ u, |H u| ≤ 1)
    (v : ℕ) (F : Finset (ZMod P)) (hF : ∀ x ∈ F, v ∣ x.val)
    (x : ZMod P) (hx : x ∈ F) :
    ∑ y ∈ F, (𝔼 n, H (n-x) * H (n-y)) ≤ ∑ t, weight H v t := by
  have he (y : ZMod P) :
      (𝔼 n, H (n-x) * H (n-y)) = 𝔼 u, H u * H (u+(x-y)) := by
    refine Fintype.expect_equiv (Equiv.subRight x) _ _ fun n => ?_
    change H (n-x)*_ = H (n-x)*H (n-x+(x-y))
    rw [show n-x+(x-y) = n-y by ring]
  refine le_trans (b:=∑ y ∈ F, weight H v (x-y)) (sum_le_sum fun y hy => ?_) ?_
  · rw [he, weight]
    by_cases h : x-y = 0
    · rw [h]
      simp only [ite_true, divis, neg_zero, ZMod.val_zero, Nat.divisors_zero, union_empty,
        notMem_empty, ite_false, add_zero]
      apply expect_le univ_nonempty
      intro u _
      simpa [sq_abs, sq] using (pow_le_pow_left₀ (abs_nonneg _) (hH u) 2)
    · rw [ite_eq_right h, ite_eq_left (mem_divis v x y (hF x hx) (hF y hy) h),zero_add]
      exact le_abs_self _
  · have hi : Function.Injective (fun y : ZMod P => x-y) := fun _ _ h => sub_right_inj.mp h
    have hs := sum_le_sum_of_subset_of_nonneg (f:=weight H v)
      (subset_univ (F.image fun y => x-y)) (fun t _ _ => weight_nn H v t)
    rw [sum_image hi.injOn] at hs
    exact hs

private lemma fiber_sq (H : ZMod P → ℝ) (hH : ∀ u, |H u| ≤ 1)
    (v : ℕ) (F : Finset (ZMod P)) (hF : ∀ x ∈ F, v ∣ x.val) :
    (𝔼 n, |∑ x ∈ F, H (n-x)|) ^ 2 ≤ (F.card:ℝ) * ∑ t, weight H v t := by
  have hc := expect_mul_sq_le_sq_mul_sq univ
    (fun n => |∑ x ∈ F, H (n-x)|) (fun _ => 1)
  simp only [one_pow, mul_one, Fintype.expect_const, sq_abs] at hc
  refine hc.trans ?_
  simp only [sq, sum_mul_sum, expect_sum_comm]
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => one_row H hH v F hF x hx

theorem grouped_sq (H : ZMod P → ℝ) (hH : ∀ u, |H u| ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hF : ∀ i, ‖coeff H i‖ ≤ η) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ n < P, (n.divisors.card : ℝ) ≤ D) (S : Finset (ZMod P)) (l : ZMod P → ℕ)
    (hl : ∀ x ∈ S, l x ∣ x.val) :
    (𝔼 n, ∑ v ∈ S.image l, |∑ x ∈ S with l x = v, H (n-x)|) ^ 2 ≤
      (P:ℝ) * (((S.image l).card:ℝ) + 2 * D * (P * η)) := by
  let F (v : ℕ) := S.filter fun x => l x = v
  have hf (v : ℕ) (x : ZMod P) (hx : x ∈ F v) : v ∣ x.val := by
    obtain ⟨hxS,rfl⟩ := mem_filter.mp hx
    exact hl _ hxS
  have hs : (∑ v ∈ S.image l, ((F v).card:ℝ)) = S.card := by
    simpa [F] using (sum_fiberwise_of_maps_to (s:=S) (t:=S.image l) (g:=l)
      (fun _ hx => mem_image_of_mem l hx) (fun _ => (1:ℝ)))
  rw [expect_sum_comm]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (S.image l)
    (f:=fun v => ((F v).card:ℝ)) (g:=fun v => ∑ t, weight H v t)
    (fun _ _ => Nat.cast_nonneg _) (fun v _ => sum_nonneg fun t _ => weight_nn H v t)
    (fun v _ => fiber_sq H hH v (F v) (hf v))).trans ?_
  rw [hs]
  exact mul_le_mul (by exact_mod_cast (card_le_univ S).trans_eq (ZMod.card P))
    (sum_weight H hH η hη hF D hD hdiv _) (sum_nonneg fun v _ =>
      sum_nonneg fun t _ => weight_nn H v t) (by positivity)

end EU6.Mix

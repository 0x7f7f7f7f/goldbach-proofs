import Conjectures.TriangleLogSaving.Zn06.Echo

/- The alternating Dirichlet series supplies the delayed correction away from
   the low frequencies. The series is used only in its half-plane of absolute
   convergence. -/
noncomputable section
open MeasureTheory ZE Filter
open scoped Real Topology
namespace OneSide

def eta (s : ℂ) := (1-2*ix s (Real.log 2)) * riemannZeta s
def reciprocal (s : ℂ) (i : ℕ) := ix s (ell i)
def signed (s : ℂ) (i : ℕ) := (-1:ℂ)^i * reciprocal s i
def rest (s : ℂ) (i : ℕ) := (-1:ℂ)^i * reciprocal s (i+1)

private lemma reciprocal_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (reciprocal s) (riemannZeta s) := by
  have h : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hs
  have he : reciprocal s = fun n => LSeries.term 1 s (n+1) := by
    funext n
    have hn : ((n+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hlog : Complex.log ((n+1 : ℕ):ℂ) = (ell n : ℂ) := by
      rw [ell,Complex.ofReal_log (by positivity)]
      push_cast; rfl
    rw [reciprocal, LSeries.term_of_ne_zero (Nat.succ_ne_zero n),Pi.one_apply,
      Complex.cpow_def_of_ne_zero hn,hlog,one_div,← Complex.exp_neg,ix]
    ring_nf
  have hz := LSeries_one_eq_riemannZeta hs
  change (∑' i, LSeries.term 1 s i) = _ at hz
  rw [← h.sum_add_tsum_nat_add 1,Finset.sum_range_one,LSeries.term_zero,zero_add] at hz
  rw [he,← hz]
  exact ((summable_nat_add_iff 1).mpr h).hasSum

private lemma signed_sum {s : ℂ} (hs : 1 < s.re) : HasSum (signed s) (eta s) := by
  have h := reciprocal_sum hs
  have ha : Summable (signed s) := .of_norm_bounded h.summable.norm (fun i => by
    simp [signed])
  have he := h.summable.comp_injective (i := fun n : ℕ => 2*n) (by intro i j hij; dsimp only at hij; omega)
  have ho := h.summable.comp_injective (i := fun n : ℕ => 2*n+1) (by intro i j hij; dsimp only at hij; omega)
  have he' (i : ℕ) : signed s (2*i) = reciprocal s (2*i) := by simp [signed,pow_mul]
  have ho' (i : ℕ) : signed s (2*i+1) = -reciprocal s (2*i+1) := by simp [signed,pow_succ,pow_mul]
  have hh (i : ℕ) : reciprocal s (2*i+1) = ix s (Real.log 2) * reciprocal s i := by
    have hx : ell (2*i+1) = Real.log 2 + ell i := by
      unfold ell
      rw [← Real.log_mul (by norm_num) (by positivity)]
      push_cast
      ring_nf
    rw [reciprocal,reciprocal,hx,ix,ix,ix,Complex.ofReal_add,mul_add,Complex.exp_add]
  have h₁ := tsum_even_add_odd (f := reciprocal s) he ho
  rw [h.tsum_eq] at h₁
  simp_rw [hh,tsum_mul_left,h.tsum_eq] at h₁
  have h₂ := tsum_even_add_odd (f := signed s)
    (he.congr fun i => (he' i).symm) (ho.neg.congr fun i => (ho' i).symm)
  simp_rw [he',ho',hh,tsum_neg,tsum_mul_left,h.tsum_eq] at h₂
  refine ha.hasSum_iff.mpr ?_
  rw [← h₂,eta]
  linear_combination h₁

private lemma rest_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (rest s) (1-eta s) := by
  have h := signed_sum hs
  have he (i : ℕ) : rest s i = -signed s (i+1) := by
    simp [rest,signed,pow_succ]
  have ht := (summable_nat_add_iff 1).mpr h.summable
  have hh := h.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one,h.tsum_eq,show signed s 0 = 1 by simp [signed,reciprocal,ell,ix]] at hh
  have h₁ : -(∑' n : ℕ, signed s (n+1)) = 1-eta s := by rw [← hh]; ring
  rw [← h₁]
  exact (ht.hasSum.neg).congr_fun (fun i => (he i))

lemma echo_lap {a : ℝ} {v : ℝ → ℝ} (hv : Box v (2/a)) (z : ℂ) (hz : z.re < -1/2) :
    lap (echo v) z = (eta (1/2-z)-1) * lap v z := by
  let s := (1:ℂ)/2-z
  let F (x : ℝ) := Complex.exp (z*x) * (v x:ℂ)
  let f (i : ℕ) (x : ℝ) := rest s i * F (x-ell (i+1))
  have hi : Integrable F := hv.lap_int z
  have hr := rest_sum (s := s) (by unfold s; norm_num; linarith)
  have hfi (i : ℕ) : Integrable (f i) := (hi.comp_sub_right _).const_mul _
  have hnorm : Summable (fun i => ∫ x, ‖f i x‖) := by
    refine (hr.summable.norm.mul_right (∫ x, ‖F x‖)).congr (fun i => ?_)
    unfold f
    simp_rw [norm_mul,integral_const_mul,integral_sub_right_eq_self (fun x => ‖F x‖)]
  have hv' (i : ℕ) (x : ℝ) :
      f i x = Complex.exp (z*x) * (altRow (etaTerm v x) i:ℂ) := by
    have he : ell (i+1) = Real.log (i+2) := by unfold ell; push_cast; ring_nf
    have hh : ix s (ell (i+1)) * Complex.exp (z * ((x-ell (i+1):ℝ):ℂ)) =
        Complex.exp (z*x) * (Real.exp (-ell (i+1)/2):ℂ) := by
      rw [ix,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
      unfold s
      push_cast
      ring_nf
    dsimp only [f,F,rest,reciprocal,altRow,etaTerm]
    rw [← he,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
      Complex.ofReal_one,← mul_assoc,mul_assoc ((-1:ℂ)^i),hh]
    ring
  have hsum (x : ℝ) : (∑' i, f i x) = -(Complex.exp (z*x) * (echo v x:ℂ)) := by
    simp_rw [hv',tsum_mul_left,echo,alt,Complex.ofReal_neg,Complex.ofReal_tsum]
    ring
  have h₁ (i : ℕ) : (∫ x, f i x) = rest s i * lap v z := by
    unfold f
    rw [integral_const_mul,integral_sub_right_eq_self]
    rfl
  have h₂ := (hasSum_integral_of_summable_integral_norm hfi hnorm).tsum_eq
  simp_rw [h₁,tsum_mul_right,hr.tsum_eq,hsum,integral_neg] at h₂
  change (1-eta s) * lap v z = -lap (echo v) z at h₂
  change _ = (eta s - 1) * _
  linear_combination h₂

end OneSide

import Conjectures.TriangleLogSaving.Zk02.Moment

noncomputable section
open MeasureTheory Filter ZE
open scoped Real
namespace StableZ

private lemma tol_budget {B F T w y : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    (hw : 1 ≤ w) (hww : w^2 ≤ F*T) (hbig : 326436*B*F ≤ T)
    (hy : T^2*y ≤ B) :
    1/(2*w) + (2+81608/(1/(2*w)))*y ≤ 1/w := by
  have hw' : 0 < w := by linarith
  have h : y ≤ B/T^2 := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  suffices (2+81608/(1/(2*w)))*y ≤ 1/(2*w) by
    exact (add_le_add_right this _).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2+81608/(1/(2*w)))).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    one_div (2*w), div_inv_eq_mul]
  calc
    _ ≤ (2*w+81608*(2*w))*B*(2*w) := by gcongr; linarith
    _ = 326436*B*w^2 := by ring
    _ ≤ 326436*B*(F*T) := mul_le_mul_of_nonneg_left hww (by positivity)
    _ = 326436*B*F*T := by ring
    _ ≤ T^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hbig hT.le

theorem high : ∀ B : ℝ, 1 ≤ B → ∀ᶠ T : ℝ in atTop, ∀ L : ℕ, 6 ≤ L → (L:ℝ) ≤ Real.log T →
    ∀ f : ℝ → ℝ, Tail T f → Y T f ≤ B → ∀ t : ℝ, T ≤ t → |cf f t| ≤ 1/(L:ℝ)^16 := by
  intro B hB
  let F : ℝ := Nat.factorial 32
  filter_upwards [eventually_ge_atTop (100:ℝ), eventually_ge_atTop (326436*B*F),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with T hT hbig hlog
  change 100 ≤ Real.log T at hlog
  have ht : 0 < T := by linarith
  have he := Real.pow_div_factorial_le_exp (Real.log T) (by linarith) 32
  rw [Real.exp_log ht, div_le_iff₀ (by positivity), mul_comm] at he
  intro L hL hlt f hf hY t htt
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hw : 1 ≤ (L:ℝ)^16 := one_le_pow₀ hL'
  have hww : ((L:ℝ)^16)^2 ≤ F*T := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hlt 32).trans he
  obtain ⟨s,hs,hi,hi'⟩ := window t (hT.trans htt) (hlog.trans (Real.log_le_log ht htt))
  have hk := hf.2.2.2 s hs ((htt.trans_lt hi).trans_le (le_abs_self _))
  have hnear : |t - s.im| ≤ 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw' : 0 < (L:ℝ)^16 := by linarith
  exact (nearTol hf hs hk t hnear (1/(2*(L:ℝ)^16)) (by positivity)).trans
    (tol_budget (by linarith) ht hw hww hbig hY)

end StableZ

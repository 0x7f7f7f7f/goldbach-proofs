import Conjectures.TriangleLogSaving.Zn06.Seam
import Conjectures.TriangleLogSaving.Zk04.Inverse

/- Use the causal inversion theorem of ZK04 after taking out a delay
   of 1/4, then restore this delay in the spatial variable. -/
noncomputable section
open MeasureTheory Filter ZE
namespace OneSide

structure Patch (T : ℝ) (B : ℂ → ℂ) (k w p : ℝ → ℝ) : Prop where
  fast : ZE.fast 2 p
  left : ∀ x : ℝ, x < 1/4 → p x = 0
  small : ∀ x : ℝ, |p x| ≤ (Real.exp 1 / T^4) * cover T x
  laplace : ∀ z : ℂ, |z.re| < 1 → lap p z = lap w z * (lap k z * (B z-1))

variable {δ C T u a : ℝ} {m n : ℕ} {B : ℂ → ℂ} {w : ℝ → ℝ}

private lemma shift_lap (g : ℝ → ℝ) (b : ℝ) (z : ℂ) :
    lap (fun x => g (x-b)) z = Complex.exp (z*b) * lap g z := by
  unfold lap
  rw [← integral_sub_right_eq_self (fun x : ℝ => Complex.exp (z*x) * (g x:ℂ)) b,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← mul_assoc,← Complex.exp_add,Complex.ofReal_sub]
  ring_nf

private lemma shifted_bound (hT : 10 ≤ T) {g : ℝ → ℝ} (hg : Causal.posSupp g)
    (hb : ∀ x : ℝ, |g x| ≤ Causal.env T 2 3 * Real.exp (-(3*x))) (x : ℝ) :
    |g (x-1/4)| ≤ (Real.exp 1 / T^4) * cover T x := by
  have hp : 0 < T := by linarith
  rcases lt_or_ge x (1/4) with hx|hx
  · rw [hg _ (by linarith),abs_zero]
    exact mul_nonneg (by positivity) (cover_pos hp _).le
  have he : Causal.env T 2 3 ≤ 1/T^4 := by
    have hh : 0 < T-3 := by linarith
    unfold Causal.env
    field_simp
    linarith
  have hh : Real.exp (-(3*(x-1/4))) ≤ Real.exp 1 * cover T x := by
    rw [← div_le_iff₀' (Real.exp_pos _),← Real.exp_sub]
    apply le_min
    · exact Real.exp_le_exp.mpr (by linarith)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (le_mul_of_one_le_left
      (Real.exp_pos _).le (one_le_pow₀ (by linarith)))
  exact (hb _).trans ((mul_le_mul he hh (Real.exp_pos _).le (by positivity)).trans_eq (by ring))

lemma patch_exists (ht : 10 ≤ T) (ha : 0 < a)
    (hb : Barrier δ T C m B) (hw : Law w (1/a))
    (hs : Causal.Bound T 2 (seam B (mask δ T a) w)) :
    ∃ p, Patch T B (mask δ T a) w p := by
  obtain ⟨g,hg,hp,hl,hq⟩ := Causal.inverse T ht 2 le_rfl _ (seam_analytic hb hw ha)
    (seam_real hb _ _) hs
  have h0 : 0 < T := by linarith
  let p (x : ℝ) := g (x-1/4)
  have hc : Continuous p := hg.1.comp (by fun_prop)
  have hz (x : ℝ) (hx : x < 1/4) : p x = 0 := hp _ (by linarith)
  have he := shifted_bound ht hp (hq 3 le_rfl)
  refine ⟨p,cover_fast hc (fun x hx => hz x (by linarith)) (by positivity) h0 he,hz,he,
    fun z h => ?_⟩
  rw [shift_lap,hl z h,seam,← mul_assoc,← mul_assoc (Complex.exp _) (ix _ _),ix,← Complex.exp_add]
  ring_nf
  simp

end OneSide

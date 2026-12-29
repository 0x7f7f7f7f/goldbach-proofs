import Conjectures.TriangleLogSaving.Zn06.Capture

noncomputable section
open MeasureTheory ZE Filter Finset
namespace OneSide

structure Target (V U : ℝ → ℂ) (A : ℝ) : Prop where
  cont : Continuous V
  cap : ∀ x : ℝ, 0 ≤ x → ‖V x‖ ≤ 1
  supp : ∀ x : ℝ, Real.log 2 ≤ x → V x = 0
  close : ∀ x : ℝ, 0 ≤ x → ‖U x - V x‖ ≤ A^2 * Real.exp (-(2*x))

private lemma cost_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (x/2) * Real.exp (-(2*(x+ell n))) ≤ 1 / ((n:ℝ)+1)^2 := by
  have he : Real.exp (ell n) = (n:ℝ)+1 := Real.exp_log (by positivity)
  rw [← Real.exp_add, ← he, sq, ← Real.exp_add, one_div, ← Real.exp_neg, Real.exp_le_exp]
  linarith

private lemma closeness {U V : ℝ → ℂ} {A : ℝ} (hv : Target V U A) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (x/2) * ‖coeff n * testDiff U (x+ell n) - (if n=0 then V x else 0)‖ ≤
      2*A^2 / ((n:ℝ)+1)^2 := by
  have hn0 : 0 ≤ ell n := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have he : coeff n * V (x+ell n) = if n=0 then V x else 0 := by
    split
    · subst n; simp [coeff,ell]
    · rename_i hn
      have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hl : Real.log 2 ≤ ell n := Real.log_le_log (by norm_num) (by linarith)
      rw [hv.supp _ (by linarith),mul_zero]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h₁ := hv.close (x+ell n) (by linarith)
  have h₂ := hv.close (x+ell n+Real.log 2) (by linarith)
  rw [hv.supp _ (by linarith),sub_zero] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -(2*(x+ell n+Real.log 2)) ≤ -(2*(x+ell n)) by linarith)) (sq_nonneg A))
  rw [← he, ← mul_sub, norm_mul, testDiff, sub_right_comm]
  have ha := (norm_sub_le (U (x+ell n)-V (x+ell n)) (U (x+ell n+Real.log 2))).trans
    (add_le_add h₁ h₂')
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (coeff_le n)).trans ha) (Real.exp_pos (x/2)).le).trans
  have h := mul_le_mul_of_nonneg_left (cost_exp hx n) (sq_nonneg A)
  rw [one_div] at h
  rw [div_eq_mul_inv (2*A^2)]
  linarith only [h]

private lemma coeff_bound {U V : ℝ → ℂ} {A : ℝ} {f : ℝ → ℝ}
    (hv : Target V U A) (hc : Continuous U) (hf : fast 2 f) (hp : prob f)
    (hs : ∀ x, x < 0 → f x = 0) (n : ℕ) :
    ‖coeff n * avg f (testDiff U) (ell n) - (if n = 0 then avg f V 0 else 0)‖ ≤
      2*A^2 / ((n:ℝ)+1)^2 := by
  let e (x : ℝ) := weighted f x * (if n=0 then V x else 0)
  let g (x : ℝ) := weighted f x *
      (coeff n * testDiff U (x+ell n) - (if n=0 then V x else 0))
  have hfc := hf.1
  have hvc := hv.cont
  have hce : Continuous e := by by_cases h : n=0 <;> simp only [e,h,ite_true,ite_false,weighted] <;> fun_prop
  have hcg : Continuous g := by
    by_cases h : n=0 <;> simp only [g,h,ite_true,ite_false,weighted,testDiff] <;> fun_prop
  have hie : Integrable e := by
    refine (paid_int hf hp).mono' hce.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rcases lt_or_ge x 0 with hx|hx
    · simp [e,weighted,paid,hs _ hx]
    dsimp only [e]
    rw [norm_mul,weighted_norm hp]
    apply mul_le_of_le_one_right (show 0 ≤ paid f x from mul_nonneg (Real.exp_pos _).le (hp.1 _))
    split
    · exact hv.cap _ hx
    · simp
  have he : (∫ x, e x) = if n=0 then avg f V 0 else 0 := by
    by_cases h : n=0 <;> simp [e,h,avg]
  let c := 2*A^2 / ((n:ℝ)+1)^2
  have hle (x : ℝ) : ‖g x‖ ≤ f x * c := by
    rcases lt_or_ge x 0 with hx|hx
    · simp [g,weighted,hs _ hx]
    dsimp only [g]
    rw [norm_mul,weighted_norm hp,paid,mul_comm (Real.exp (x/2)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (closeness hv n x hx) (hp.1 _)
  have hig := (hp.2.1.mul_const c).mono' hcg.aestronglyMeasurable (ae_of_all _ hle)
  have heq : coeff n * avg f (testDiff U) (ell n) = ∫ x, g x + e x := by
    rw [avg, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [g,e]
    ring
  rw [← he, heq, integral_add hig hie, add_sub_cancel_right]
  exact (norm_integral_le_of_norm_le (hp.2.1.mul_const c) (ae_of_all _ hle)).trans_eq
    (by rw [integral_mul_const,hp.2.2,one_mul])

lemma right_bound {F : ℂ → ℂ} {U V : ℝ → ℂ} {A : ℝ} {f : ℝ → ℝ}
    (hv : Target V U A) (hc : Continuous U) (hf : fast 2 f) (hp : prob f)
    (hs : ∀ x, x < 0 → f x = 0) (p : Pair (5/4) F U) :
    ‖(∫ t : ℝ, freq f F (point (5/4) t)) - avg f V 0‖ ≤ 4*A^2 := by
  have h := (right_sum hf p).sub (hasSum_ite_eq (0:ℕ) (avg f V 0))
  apply le_of_tendsto h.tendsto_sum_nat.norm
  refine Eventually.of_forall fun N => (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (s := range N) (fun n _ => coeff_bound hv hc hf hp hs n)).trans
  let g := fun n : ℕ => -1 / ((n:ℝ)+1)
  have hle (n : ℕ) : 2*A^2 / ((n:ℝ)+1)^2 ≤ 4*A^2 * (g (n+1)-g n) := by
    dsimp only [g]
    push_cast
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg A)]
  apply (sum_le_sum (s := range N) (fun n _ => hle n)).trans
  rw [← mul_sum, sum_range_sub]
  apply mul_le_of_le_one_right (by positivity)
  have hg : g N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith [show g 0 = -1 by norm_num [g]]

theorem extract {F : ℂ → ℂ} {U V : ℝ → ℂ} {A B L : ℝ} {f : ℝ → ℝ}
    (hu : Probe U A B) (hv : Target V U A)
    (ha : 0 < A) (ha' : A ≤ 1) (hl : 2 ≤ L) (hb : B ≤ A*L)
    (hf : fast 2 f) (hp : prob f) (hs : ∀ x, x < 0 → f x = 0)
    (p : Pair (5/4) F U) (q : Pair (-1/4) F U)
    (shift : (∫ t : ℝ, freq f F (point (5/4) t)) = ∫ t : ℝ, freq f F (point (-1/4) t)) :
    ‖avg f V 0‖ ≤ 1804*A^2 + 720*A*Real.log L * ((∫ x, paid f x)-1) := by
  have h := right_bound hv hu.cont hf hp hs p
  rw [shift,norm_sub_rev] at h
  have h' := norm_sub_norm_le (avg f V 0) (∫ t : ℝ, freq f F (point (-1/4) t))
  linarith only [h,h',left_bound hu ha ha' hl hb hf hp hs q]

end OneSide

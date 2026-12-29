import Conjectures.TriangleLogSaving.Wp02.Grid

/- Adapted from kamyururi's D02dV2 crude estimates and allezgavin's WP03 Short.
   Use Y m as the common upper scale for every budget. -/
noncomputable section
namespace WLo
open Set MeasureTheory ZUpper

private lemma crude_scale {X T : ℝ} (hx : 2 ≤ X) (ht : 1 ≤ T)
    (htx : T ≤ 2*X^2) (Y : ℝ) :
    ZUpper.F Y T ≤ (4 * crudeC * Real.log (2*X)^2) * T := by
  have hu : 0 < T := by linarith
  have hv : 0 < X := by linarith
  have hl : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  have h : Real.log (2*T) ≤ 2 * Real.log (2*X) := by
    have h' := Real.log_le_log (by positivity : 0 < 2*T) (show 2*T ≤ (2*X)^2 by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h'
    exact h'
  have hc := crudeC_pos
  apply (f_crude Y ht).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h 2)
    (show 0 ≤ crudeC*T by positivity)).trans_eq
  ring

private lemma crude_risk {X B : ℝ} (hx : 2 ≤ X) (hb : 1 ≤ B) (hbx : 2*B ≤ 2*X^2)
    (Y : ℝ) : risk Y B ≤ 5 * (4 * crudeC * Real.log (2*X)^2) := by
  let R := 4 * crudeC * Real.log (2*X)^2
  have hr : 0 ≤ R := by have := crudeC_pos; unfold R; positivity
  have hb0 : 0 < B := by linarith
  have h₂ : B ≤ 2*B := by linarith
  have h1 : ZUpper.F Y B ≤ R*B := crude_scale hx hb (h₂.trans hbx) Y
  have h2 : ZUpper.F Y (2*B) ≤ R*(2*B) := crude_scale hx (hb.trans h₂) hbx Y
  have h3 : (ZUpper.F Y (2*B)+ZUpper.F Y B)/B ≤ 3*R := (div_le_iff₀ hb0).mpr (by linarith)
  unfold risk
  apply (add_le_add h3 (show (∫ u in B..2*B, (ZUpper.F Y u+ZUpper.F Y B)/u^2) ≤ 2*R from ?_)).trans_eq
  · unfold R; ring
  calc
    _ ≤ ∫ _u in B..2*B, (2*R)/B := by
      apply intervalIntegral.integral_mono_on h₂ (f_int Y B hb0 h₂) intervalIntegrable_const
      intro u hu
      have hu0 := hb0.trans_le hu.1
      have h4 : ZUpper.F Y u ≤ R*u := crude_scale hx (hb.trans hu.1) (hu.2.trans hbx) Y
      have h5 : ZUpper.F Y B ≤ R*u := h1.trans (mul_le_mul_of_nonneg_left hu.1 hr)
      calc
        (ZUpper.F Y u + ZUpper.F Y B)/u^2 ≤ (2*R*u)/u^2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (2*R)/u := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb0 hu.1
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring

private lemma crude_geometric (J : ℕ) : (∑ j ∈ Finset.range J, (1/Real.sqrt 2)^j) ≤ 4 := by
  let w := 1 / Real.sqrt 2
  have h0 : 0 < w := by unfold w; positivity
  have h : w ≤ 3/4 := by
    unfold w
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [geom_sum_eq (by linarith : w ≠ 1), div_le_iff_of_neg (by linarith : w-1 < 0)]
  linarith [pow_nonneg h0.le J]

private lemma crude_budget {X : ℝ} {m L : ℕ} (hx : 2 ≤ X) (ht : (2:ℝ)^m ≤ X)
    (hL : (2:ℝ)^L < 2*X^2) (Y : ℝ) :
    budget Y ((2:ℝ)^m) (L-m) ≤ 84*crudeC*Real.log (2*X)^2 := by
  let R := 4 * crudeC * Real.log (2*X)^2
  have hr : 0 ≤ R := by have := crudeC_pos; unfold R; positivity
  have hf : ZUpper.F Y (2^m) / (2:ℝ)^m ≤ R := by
    rw [div_le_iff₀ (by positivity)]
    exact crude_scale hx (one_le_pow₀ (by norm_num)) (by nlinarith) Y
  have hfee : fee Y (2^m) (L-m) ≤ 4*(5*R) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (L-m), (1/Real.sqrt 2)^j * (5*R) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply crude_risk hx (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
        have h1 := Finset.mem_range.mp hj
        rw [← pow_add,mul_comm,← pow_succ]
        exact (pow_le_pow_right₀ (by norm_num) (by omega : j+m+1 ≤ L)).trans hL.le
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (crude_geometric _) (by positivity)
  exact (add_le_add hf hfee).trans_eq (by unfold R; ring)

private lemma uniform_bd {m j : ℕ} (hx : 2 ≤ Y m) (hj : j ≤ m) (r : ℕ) :
    bd m j r ≤ 168 * crudeC * Real.log (2 * Y m)^2 := by
  have ht : (2:ℝ)^(j-r) ≤ Y m :=
    pow_le_pow_right₀ (by norm_num) ((Nat.sub_le j r).trans hj)
  have hL : (2:ℝ)^(2*(m-r)) < 2*(Y m)^2 := by
    have h : (2:ℝ)^(2*(m-r)) ≤ (Y m)^2 := by
      unfold Y
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans_lt (by nlinarith)
  exact (add_le_add (crude_budget hx ht hL (Y (m-r)))
    (crude_budget hx ht hL (2*Y (m-r)))).trans_eq (by ring)

private lemma total_bd {m j : ℕ} (hx : 2 ≤ Y m) (hj : j ≤ m) :
    (∑ r ∈ Finset.range (j+1), (1/2:ℝ)^r * bd m j r) ≤
      8400 * crudeC * Real.log (Y m)^2 := by
  have hc := crudeC_pos
  have hgeo : (∑ r ∈ Finset.range (j+1), (1/2:ℝ)^r) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1), div_le_iff_of_neg
      (by norm_num : (1/2:ℝ)-1 < 0)]
    linarith [show 0 ≤ (1/2:ℝ)^(j+1) by positivity]
  have hl := ZLayer.log_bound hx (y := 2*Y m) (by linarith) (by linarith)
  refine (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
    (uniform_bd hx hj r) (show 0 ≤ (1/2:ℝ)^r by positivity))).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hgeo (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl hc.le]

theorem aCrude (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 4 ≤ m → ∀ j : ℕ, j ≤ m →
        A m j ≤ C * (Real.log (Y m))^2 := by
  obtain ⟨C,hC,h⟩ := gridBound hrh
  refine ⟨max 1 (C*(2+8400*crudeC)), le_max_left _ _, ?_⟩
  intro m hm j hj
  have hx : 16 ≤ Y m :=
    (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hm)
  have hl : 1 ≤ Real.log (Y m) :=
    (Real.le_log_iff_exp_le (ypos m)).mpr (by linarith [Real.exp_one_lt_d9])
  refine (h m hm j hj).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [total_bd (by linarith : 2 ≤ Y m) hj, one_le_pow₀ hl (n:=2),
    div_le_self (sq_nonneg (Real.log (Y m))) (ypos1 j)]

end WLo

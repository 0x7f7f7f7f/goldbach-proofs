import Conjectures.TriangleLogSaving.Zk02.Moment

noncomputable section
open MeasureTheory ZE
open scoped Real
namespace StableZ

private lemma interp_grid {L : ℕ} (hL : 6 ≤ L) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ L-2 ∧ |z - (k:ℝ)/L| ≤ 4/(L:ℝ) ∧
      |z - (k:ℝ)/((L:ℝ)-1)| ≤ 4/(L:ℝ) := by
  have h : (6:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0:ℝ) < L := by linarith
  have h1 : (0:ℝ) < (L:ℝ)-1 := by linarith
  let k := ⌊((L:ℝ)-3)*z⌋₊ + 1
  have hfloor : (k:ℝ) ≤ ((L:ℝ)-3)*z + 1 := by
    unfold k
    push_cast
    exact add_le_add_left (Nat.floor_le (mul_nonneg (by linarith) hz)) _
  have hlt : ((L:ℝ)-3)*z < (k:ℝ) := by
    unfold k
    push_cast
    exact Nat.lt_floor_add_one _
  have hk : k+2 ≤ L := by
    have hk' : (k:ℝ)+2 ≤ L := by nlinarith
    exact_mod_cast hk'
  refine ⟨k, Nat.succ_pos _, by omega, ?_, ?_⟩
  · rw [← mul_div_cancel_right₀ z h0.ne', ← sub_div, abs_div, abs_of_pos h0]
    apply div_le_div_of_nonneg_right _ h0.le
    rw [abs_le]
    constructor <;> linarith
  · calc
      _ ≤ 2 / ((L:ℝ)-1) := by
        rw [← mul_div_cancel_right₀ z h1.ne', ← sub_div, abs_div, abs_of_pos h1]
        apply div_le_div_of_nonneg_right _ h1.le
        rw [abs_le]
        constructor <;> linarith
      _ ≤ _ := by rw [div_le_div_iff₀ h1 h0]; linarith

private lemma interp_G {z w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hw : 0 ≤ w) :
    |G z - G w| ≤ (π+2)*|z-w| := by
  have hc := Real.abs_cos_sub_cos_le (π*z) (π*w)
  have hs := Real.abs_sin_sub_sin_le (π*z) (π*w)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at hc hs
  have h₁ : |(1-z)*(Real.cos (π*z) - Real.cos (π*w))| ≤ π*|z-w| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hz')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hc
  have h₂ : |(w-z)*Real.cos (π*w)| ≤ |z-w| := by
    rw [abs_mul, abs_sub_comm w z]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h₃ : |(Real.sin (π*z)-Real.sin (π*w))/π| ≤ |z-w| := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, mul_comm |z-w| π]
    exact hs
  rw [show G z - G w = (1-z)*(Real.cos (π*z) - Real.cos (π*w)) + (w-z)*Real.cos (π*w)
      + (Real.sin (π*z)-Real.sin (π*w))/π by
        unfold G
        rw [abs_of_nonneg hz, abs_of_nonneg hw]
        ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq
    (by ring))

private lemma interp_point {T : ℝ} (hT : 0 < T) (z w x : ℝ) :
    |Real.cos (z*T*x) - Real.cos (w*T*x)| ≤
      |z-w| * (1 + 8*T^2*(Real.cosh (x/2)-1)) := by
  have hs := mul_le_mul_of_nonneg_left (lowerPoint x) (sq_nonneg T)
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hT, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : (T*|x|)^2 = T^2*x^2 := by rw [mul_pow, sq_abs]
  linarith only [hs, he, sq_nonneg (T*|x|-1), sq_nonneg (T*|x|), (zero_le_one : (0:ℝ) ≤ 1)]

private lemma interp_cf {T B : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : Tail T f)
    (hB : Y T f ≤ B) (z w : ℝ) :
    |cf f (z*T) - cf f (w*T)| ≤ |z-w| * (1 + 8*B) := by
  have hp := hf.2.1
  have hc := nCostInt hf.1
  have hi : Integrable (fun x => 8*T^2 * (Real.cosh (x/2)*f x - f x)) :=
    (hc.sub hp.2.1).const_mul _
  have hj : Integrable (fun x => f x + 8*T^2 * (Real.cosh (x/2)*f x - f x)) :=
    hp.2.1.add hi
  have hz := cfInt hp (z*T)
  have hw := cfInt hp (w*T)
  unfold cf
  rw [← integral_sub hz hw]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, |z-w| * (f x + 8*T^2 * (Real.cosh (x/2)*f x - f x)) := by
      apply integral_mono (hz.sub hw).abs (hj.const_mul _)
      intro x
      change |Real.cos (z*T*x)*f x - Real.cos (w*T*x)*f x| ≤
        |z-w| * (f x + 8*T^2 * (Real.cosh (x/2)*f x - f x))
      rw [← sub_mul, abs_mul, abs_of_nonneg (hp.1 x)]
      exact (mul_le_mul_of_nonneg_right (interp_point hT z w x) (hp.1 x)).trans_eq (by ring)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hp.2.1 hi, integral_const_mul, integral_sub hc hp.2.1,
        hp.2.2]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      change 1 + 8*T^2 * (cost f - 1) ≤ _
      unfold Y at hB
      linarith

theorem interp : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (f : ℝ → ℝ), 0 < T → Tail T f → Y T f ≤ B →
    ∀ L : ℕ, 6 ≤ L → ∀ D : ℝ,
    (∀ k : ℕ, 1 ≤ k → k ≤ L-2 →
       |cf f ((k:ℝ)*(T/((L:ℝ)-1))) - G ((k:ℝ)/L)| ≤ D) →
    ∀ t : ℝ, |t| ≤ 1 → |cf f (t*T) - G t| ≤ D + C/(L:ℝ) := by
  intro B hB
  have hb : 0 < B := by linarith
  refine ⟨4 * (1 + 8*B) + 4 * (π+2), by positivity, ?_⟩
  intro T f hT hf hy L hL D hD t ht
  have he : |cf f (t*T) - G t| = |cf f (|t| * T) - G (|t|)| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · have he' : cf f (|t| * T) = cf f (t*T) := by
        simp only [cf, abs_of_nonpos h, neg_mul, Real.cos_neg]
      rw [he']
      simp only [G, abs_neg, abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [he]
  obtain ⟨k,hk,hk',h₁,h₂⟩ := interp_grid hL (abs_nonneg t) ht
  have hc := (interp_cf hT hf hy |t| ((k:ℝ)/((L:ℝ)-1))).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [show (k:ℝ)/((L:ℝ)-1)*T = k*(T/((L:ℝ)-1)) by ring] at hc
  have hg := (interp_G (abs_nonneg t) ht (show 0 ≤ (k:ℝ)/L by positivity)).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [abs_sub_comm (G _) (G _)] at hg
  apply (abs_sub_le _ (cf f ((k:ℝ)*(T/((L:ℝ)-1)))) _).trans
  apply (add_le_add hc ((abs_sub_le _ (G ((k:ℝ)/L)) _).trans (add_le_add (hD k hk hk') hg))).trans_eq
  ring

end StableZ

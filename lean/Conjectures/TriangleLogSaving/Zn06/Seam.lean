import Conjectures.TriangleLogSaving.Zn06.Barrier

/- On the passband the delayed product is close to one. Elsewhere its
   polynomial growth is absorbed by the short window. -/
noncomputable section
open MeasureTheory Filter ZE
namespace OneSide

def seam (B : ℂ → ℂ) (k w : ℝ → ℝ) (z : ℂ) :=
  ix z (1/4) * lap w z * (lap k z * (B z-1))

def gain (C : ℝ) := 20*C+1

variable {δ C T u a : ℝ} {m n : ℕ} {B : ℂ → ℂ} {w : ℝ → ℝ}

private lemma mix_bounds (h : Size δ T u a n) (hc : 0 < C)
    (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hb : Barrier δ T C m B) (z : ℂ) (hz : z.re ≤ 3)
    (hs : (1-δ)*T ≤ |z.im| →
      ‖lap (mask δ T a) z‖ * ((1+z.im^2)^(m+1) * T^(m+1+10)) ≤ Real.exp (|z.re|/a)) :
    ‖lap (mask δ T a) z * (B z-1)‖ * (1+(z.im/(T-z.re))^2) ≤
      gain C * u / T^8 * (Real.exp (|z.re|/a) * Real.exp z.re) := by
  have ht := h.tp
  have hu := h.up
  have ht' : 512 ≤ T := h.big.trans h.ut
  have hv : 1 ≤ T-z.re := by linarith
  have hV : 0 < T-z.re := by linarith
  rw [norm_mul]
  rcases le_total |z.im| ((1-δ)*T) with hy|hy
  · have hq : 1+(z.im/(T-z.re))^2 ≤ 5 := by
      have hr : |z.im/(T-z.re)| ≤ 2 := by
        rw [abs_div,abs_of_pos hV,div_le_iff₀ hV]
        nlinarith
      nlinarith [sq_abs (z.im/(T-z.re)),abs_nonneg (z.im/(T-z.re))]
    apply (mul_le_mul (mul_le_mul (mask_bound h hd hd' z) (hb.low _ hz hy)
      (norm_nonneg _) (by positivity)) hq (by positivity) (by positivity)).trans
    calc
      _ = 20*C*u/T^8 * (Real.exp (|z.re|/a)*Real.exp z.re) := by ring
      _ ≤ _ := by unfold gain; gcongr; linarith
  have hq : 1+(z.im/(T-z.re))^2 ≤ 1+z.im^2 := by
    rw [div_pow]
    exact add_le_add le_rfl (div_le_self (sq_nonneg _) (one_le_pow₀ hv))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hb.global _ hz) (norm_nonneg _)) hq
    (by positivity) (by positivity)).trans
  have hh := mul_le_mul_of_nonneg_right (hs hy) (Real.exp_pos z.re).le
  have h₁ : 1 ≤ gain C * u := one_le_mul_of_one_le_of_one_le (by unfold gain; linarith)
    (by linarith [h.big])
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ gain C*u/T^8))
  have ht₁ : T^m ≤ gain C*u/T^8*T^(m+1+10) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← pow_add]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) h₁)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  calc
    _ = T^m * (‖lap (mask δ T a) z‖ * (1+z.im^2)^(m+1) * Real.exp z.re) := by
      rw [pow_succ]; ring
    _ ≤ gain C*u/T^8*T^(m+1+10) *
        (‖lap (mask δ T a) z‖ * (1+z.im^2)^(m+1) * Real.exp z.re) := by gcongr
    _ = _ := by ring

private lemma left_power {σ : ℝ} (h : Size δ T u a n) (hz : σ ≤ 3) :
    Real.exp (3*σ/4 + 2*(|σ|/a)) * (T-σ)^2 ≤ 16*Real.exp 5*T^2 := by
  have ha := h.ap
  have ht := h.tp
  have ht' : 1 ≤ T := by linarith [h.ut,h.big]
  have hh : 2*(|σ|/a) ≤ |σ|/4 := by
    rw [← mul_div_assoc,div_le_iff₀ ha]
    nlinarith [mul_nonneg (abs_nonneg σ) (show 0 ≤ a-8 by linarith [h.le,h.big])]
  have hv : T-σ ≤ T*4*Real.exp (|σ|/4) := by
    have hl := Real.add_one_le_exp (|σ|/4)
    nlinarith [neg_le_abs σ,mul_le_mul_of_nonneg_left hl ht.le,
      mul_le_mul_of_nonneg_right ht' (abs_nonneg σ)]
  have hq : 3*σ/4 + 2*(|σ|/a) + (|σ|/4 + |σ|/4) ≤ 5 := by
    rcases le_total 0 σ with hs|hs
    · rw [abs_of_nonneg hs] at *
      linarith
    rw [abs_of_nonpos hs] at *
    linarith
  calc
    _ ≤ Real.exp (3*σ/4 + 2*(|σ|/a)) * (T*4*Real.exp (|σ|/4))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [h.ut,h.big]) hv _) (by positivity)
    _ = 16 * Real.exp (3*σ/4 + 2*(|σ|/a) + (|σ|/4 + |σ|/4)) * T^2 := by
      rw [Real.exp_add _ (|σ|/4+|σ|/4),Real.exp_add (|σ|/4)]; ring
    _ ≤ _ := by gcongr

lemma seam_bound (h : Size δ T u a n) (hc : 0 < C) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hb : Barrier δ T C m B) (hw : Law w (1/a))
    (hg : gain C * (16*Real.exp 5) ≤ u)
    (hs : ∀ z : ℂ, (1-δ)*T ≤ |z.im| →
      ‖lap (mask δ T a) z‖ * ((1+z.im^2)^(m+1) * T^(m+1+10)) ≤ Real.exp (|z.re|/a)) :
    Causal.Bound T 2 (seam B (mask δ T a) w) := by
  intro z hz
  have ht := h.tp
  have hu := h.up
  have hv : 0 < T-z.re := by linarith [h.ut,h.big]
  have hp : 0 < gain C := by unfold gain; positivity
  have hi : ‖ix z (1/4)‖ = Real.exp (-z.re/4) := by
    rw [ix,Complex.norm_exp]
    congr 1
    norm_num
    ring
  rw [le_div_iff₀ (by positivity),seam,norm_mul,norm_mul,hi,mul_assoc]
  have hh := mix_bounds h hc hd hd' hb z hz (hs z)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hw.bound z) (by positivity)) hh
    (by positivity) (by positivity)).trans
  rw [div_pow,← mul_div_assoc (1/T^7) (T^2),le_div_iff₀ (by positivity)]
  calc
    _ = gain C*u/T^8 *
      (Real.exp (3*z.re/4 + 2*(|z.re|/a)) * (T-z.re)^2) := by
        rw [show 3*z.re/4+2*(|z.re|/a) =
          -z.re/4+|z.re| *(1/a)+(|z.re|/a+z.re) by ring,
          Real.exp_add,Real.exp_add,Real.exp_add]; ring
    _ ≤ gain C*u/T^8 * (16*Real.exp 5*T^2) :=
      mul_le_mul_of_nonneg_left (left_power h hz) (by positivity)
    _ ≤ _ := by
      have h₁ : gain C*(16*Real.exp 5)*u ≤ T :=
        (mul_le_mul_of_nonneg_right (hg.trans h.le) hu.le).trans_eq h.rel
      field_simp
      linarith

lemma lap_star (v : ℝ → ℝ) (z : ℂ) : lap v (star z) = star (lap v z) := by
  simp [lap,← integral_conj,← Complex.exp_conj]

lemma seam_analytic (hb : Barrier δ T C m B) (hw : Law w (1/a))
    (ha : 0 < a) : Causal.analyticLeft (seam B (mask δ T a) w) := by
  intro z hz
  have hi : AnalyticAt ℂ (fun r => ix r (1/4)) z := by unfold ix; fun_prop
  exact (hi.mul (hw.toBox.analytic _)).mul
    (((window_box ha _).analytic _).mul ((hb.analytic z hz).sub analyticAt_const))

lemma seam_real (hb : Barrier δ T C m B) (k w : ℝ → ℝ) : Causal.realLeft (seam B k w) := by
  intro z hz
  rw [seam,seam,hb.real z hz,lap_star,lap_star]
  simp [ix,map_ofNat,← Complex.exp_conj]

end OneSide

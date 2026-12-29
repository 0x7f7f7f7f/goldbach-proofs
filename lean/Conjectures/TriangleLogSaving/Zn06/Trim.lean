import Conjectures.TriangleLogSaving.Zn06.Early
import Conjectures.TriangleLogSaving.Zn06.OffBand

noncomputable section
open MeasureTheory Filter ZE
open scoped Real
namespace OneSide

variable {δ C T a u : ℝ} {n : ℕ} {f : ℝ → ℝ}

private lemma flux_scale (h : Size δ T u a n) {D q : ℝ} (_hd : 1 ≤ D) (hD : D ≤ u)
    (hq : |q| ≤ T^4) : 6 * (‖1-center q‖ + D*a) + 1 ≤ 7/a * T^8 := by
  have ht : 512 ≤ T := h.big.trans h.ut
  have ht' : 1 ≤ T := by linarith
  have hp := h.ap
  have h₁ : ‖1-center q‖ ≤ 2+T^4 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    have hx := cnorm (center q)
    norm_num [center,point] at hx ⊢
    linarith
  have h₂ : D*a ≤ T := by rw [← h.rel,mul_comm a]; gcongr
  have h₃ : T ≤ T^4 := le_self_pow₀ ht' (by decide)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have h₄ : 6 * (‖1-center q‖ + D*a) + 1 ≤ 25*T^4 := by linarith
  calc
    _ ≤ (25*T^4)*T := mul_le_mul h₄ h.atT hp.le (by positivity)
    _ = 25*T^5 := by ring
    _ ≤ 7*T*T^5 := by gcongr; linarith
    _ = 7*T^6 := by ring
    _ ≤ 7*T^8 := by gcongr; norm_num

private lemma trim_bound (h : Size δ T u a n) (hu : 400000 ≤ u) (_hc : 0 < C)
    (hl : 200000*C*(Real.log T)^2 ≤ u) {v : ℝ} (hv : 0 ≤ v) (hcost : T*v ≤ C*Real.log T) :
    1804*(7/a)^2 + 720*(7/a)*Real.log (T^8) * v ≤ u/(2*a^2) := by
  have ha := h.ap
  have ht : a*v ≤ C*Real.log T := (mul_le_mul_of_nonneg_right h.atT hv).trans hcost
  have hl' := mul_le_mul_of_nonneg_left ht h.tl.le
  rw [Real.log_pow]
  push_cast
  field_simp
  nlinarith [mul_nonneg _hc.le (sq_nonneg (Real.log T))]

theorem trim_est (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 < C) (hn : 2 ≤ n) :
    ∀ᶠ u : ℝ in atTop, ∀ T a : ℝ, Size δ T u a n →
      ∀ f : ℝ → ℝ, Proper T f → T*charge f ≤ C*Real.log T →
      1-δ ≤ (∫ x, early a f x) ∧
      ∀ q : ℝ, (1+2*δ)*T ≤ |q| → |q| ≤ T^4 →
        ‖lap (early a f) (point 0 q)‖ ≤ u/(2*a^2) := by
  obtain ⟨D,hD,hb⟩ := cut_diff
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (400000:ℝ),
    trace_spec hd hd' (by omega : n ≠ 0),eventually_logs n 1 (4*C/δ),
    eventually_logs n 2 (200000*C)] with u hu hu' hr hl hs T a h f hf hv
  rw [← h.pow,pow_one] at hl
  rw [← h.pow] at hs
  have ht := h.big.trans h.ut
  have ha : 7 ≤ a := by linarith [h.le]
  constructor
  · apply le_trans _ (hf.mass_early h.ap)
    rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hl
    rw [sub_le_sub_iff_left]
    apply le_of_mul_le_mul_right _ h.up
    rw [show 4*a*charge f*u = 4*(T*charge f) by rw [← h.rel]; ring]
    linarith
  intro q hq hq'
  obtain ⟨P,hP⟩ := low_exists (T := T) (by linarith)
  obtain ⟨he,hk⟩ := hr a T (-q) (by linarith) h.pow h.rel (by simpa using hq) P hP
  have hl' : 2 ≤ T^8 := by
    exact le_trans (by linarith : 2 ≤ T) (le_self_pow₀ (by linarith) (by decide))
  rw [lap_early]
  exact (offband_at ht ha h.atT hl' hb (flux_scale h hD hu (by simpa using hq'))
    hP he hk hf.fast hf.prob hf.pos hf.kill).trans (trim_bound h hu' hc hs hf.nonneg hv)

end OneSide

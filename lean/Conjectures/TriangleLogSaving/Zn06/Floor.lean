import Conjectures.TriangleLogSaving.Zn06.Trim

noncomputable section
open MeasureTheory Filter ZE
open scoped Real ContDiff
namespace OneSide

def down (δ : ℝ) := (1+2*δ)/(1-δ)^2
def ratio (T v : ℝ) := T*v/Real.log T

variable {δ C T a u : ℝ} {n : ℕ} {f g : ℝ → ℝ}

lemma Size.margin (h : Size δ T u a n) :
    u/a^2 ≤ Real.exp (-(2*(1-δ)*Real.log T)) := by
  have hu : 1 ≤ u := by linarith [h.big]
  have hp := h.tp
  have ha := h.ap
  have h₁ : u^3 ≤ Real.exp (2*(δ*Real.log T)) :=
    (pow_le_pow_right₀ hu (by decide : 3 ≤ 4)).trans (h.save.trans
      (Real.exp_le_exp.mpr (by linarith [h.log,Real.log_nonneg hu])))
  rw [show -(2*(1-δ)*Real.log T) = 2*(δ*Real.log T) - 2*Real.log T by ring,Real.exp_sub,
    two_mul (Real.log T),Real.exp_add,← sq]
  rw [Real.exp_log hp,le_div_iff₀ (by positivity)]
  convert h₁ using 1
  rw [← h.rel]
  field_simp

private lemma spectral_cap (h : Size δ T u a n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hf : Proper T f) (hg : Law g 2)
    (hhi : ∀ q : ℝ, T^4 ≤ |q| → ‖lap (dil (T^2) g) (point 0 q)‖ ≤ 1/T^2)
    (hm : 1-δ ≤ (∫ x, early a f x))
    (hl : ∀ q : ℝ, (1+2*δ)*T ≤ |q| → |q| ≤ T^4 →
        ‖lap (early a f) (point 0 q)‖ ≤ u/(2*a^2)) :
    ∃ w R, Law w R ∧ mean w ≤ 2*charge f/(1-δ) + 2/T^2 ∧
      ∀ q : ℝ, (1+2*δ)*T ≤ |q| → ‖lap w (point 0 q)‖ ≤ u/a^2 := by
  let m := ∫ x, early a f x
  have hp : 0 < m := by unfold m; linarith
  have ha := h.ap
  have ht := h.tp
  have hz : 0 < 1-δ := by linarith
  have he := hf.early_box ha
  have hen : Law (normed m (early a f)) (1/a) :=
    law_of_mass he (fun x hx => by simp [early,hf.pos _ hx])
      (fun x => mul_nonneg cut.nonneg (hf.prob.1 _)) rfl hp
  have he' := hg.scale (show 0 < T^2 by positivity)
  refine ⟨_,_,hen.conv he',?_,fun q hq => ?_⟩
  · rw [mean_conv hen he',mean_dil (by positivity),mean_normed]
    refine add_le_add ?_ (div_le_div_of_nonneg_right hg.mean_le (by positivity))
    exact (div_le_div_of_nonneg_right (hf.mean_early ha) hp.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hf.nonneg) hz hm)
  rw [lap_conv (hen.toBox.lap_int _) (he'.toBox.lap_int _),norm_mul]
  rcases le_total (T^4) |q| with hh|hh
  · apply (mul_le_of_le_one_left (norm_nonneg _) (hen.cap _ (by simp [point]))).trans
    exact (hhi q hh).trans (by have := h.ut; have := h.big; have := h.atT; gcongr; linarith)
  apply (mul_le_of_le_one_right (norm_nonneg _) (he'.cap _ (by simp [point]))).trans
  rw [lap_normed,norm_div,Complex.norm_of_nonneg hp.le,div_le_iff₀ hp]
  apply (hl q hq hh).trans
  have h₁ : 1/2 ≤ m := by unfold m; linarith
  rw [show u/(2*a^2) = u/a^2*(1/2) by ring]
  have := h.up
  gcongr

private lemma rate_arith (h : Size δ T u a n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    {v : ℝ} (_hv : 0 ≤ v) :
    (2*v/(1-δ)+2/T^2) * ((1+2*δ)*T) ≤
      down δ * (ratio T v + 1/Real.log T) * (2*(1-δ)*Real.log T) := by
  have ht := h.tp
  have hl := h.tl
  have hh : 0 < 1-δ := by linarith
  have h₁ : 1/T^2 ≤ 1/(T*(1-δ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [h.big,h.ut]
  calc
    _ ≤ (2*v/(1-δ)+2/(T*(1-δ))) * ((1+2*δ)*T) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact add_le_add le_rfl (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    _ = _ := by unfold down ratio; field_simp

theorem rate_lower (hd : 0 < δ) (hd' : δ ≤ 1/2) (hc : 0 < C) :
    ∀ᶠ T : ℝ in atTop, ∀ v ∈ Causal.values T, T*v ≤ C*Real.log T →
      down δ * (ratio T v + 1/Real.log T) ∈ rates := by
  obtain ⟨n,hn,hN⟩ := choose_power hd
  obtain ⟨g,hg,hs⟩ := smooth_law
  apply eventually_size hn hN
  have ht := tendsto_pow_atTop (α := ℝ) (by omega : n ≠ 0)
  filter_upwards [trim_est hd (by linarith) hc hn,ht.eventually (high_decay hg hs)] with
    u hu hh T a h v hv hc'
  rw [← h.pow] at hh
  obtain ⟨f,hf,hp,hs,hk,rfl⟩ := hv
  have he : Proper T f := ⟨hf,hp,hs,hk⟩
  obtain ⟨hm,hl⟩ := hu T a h f he hc'
  obtain ⟨w,R,hw,hb,hq⟩ := spectral_cap h hd hd' he hg hh hm hl
  have ht := h.tp
  have hl' := h.tl
  have hz : 0 < 1-δ := by linarith
  let b := (1+2*δ)*T
  have hb' : 0 < b := by unfold b; positivity
  refine ⟨_,_,2*(1-δ)*Real.log T,hw.scale (inv_pos.mpr hb'),by positivity,?_,?_⟩
  · rw [mean_dil (inv_pos.mpr hb'),div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hb hb'.le).trans (rate_arith h hd hd' he.nonneg)
  intro y hy
  rw [lap_dil (inv_pos.mpr hb'),point_div,div_inv_eq_mul]
  apply (hq _ ?_).trans h.margin
  rw [abs_mul,abs_of_pos hb']
  exact le_mul_of_one_le_left hb'.le hy

end OneSide

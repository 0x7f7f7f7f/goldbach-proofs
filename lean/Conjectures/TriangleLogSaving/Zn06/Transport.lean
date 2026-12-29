import Conjectures.TriangleLogSaving.Zn06.Arch

noncomputable section
open MeasureTheory ZE GridStability ZetaWindow
open private GridStability.xi_order_at_zero from Conjectures.TriangleLogSaving.Ze02.Vertical.Quotient
namespace OneSide

private lemma empty_ker : HalfLog.ker (fun _ => 0) := by
  refine ⟨fun _ => rfl, ⟨fun _ => contDiff_const, fun j => ⟨1,one_pos,fun x => ?_⟩⟩, ?_⟩
  · simp
    positivity
  · intro s hs
    exact ⟨(GridStability.xi_order_at_zero hs).1,fun j _ => by simp [ZetaWindow.J]⟩

private lemma edge_bound {G F : ℂ → ℂ} {U : ℝ → ℂ}
    (hG : AnalyticOnNhd ℂ G band) {a : ℝ} (ha : |a-1/2| < 1)
    (p : Pair a F U) (r : ℂ → ℂ)
    (hr : ∀ t, line (r (point a t)))
    (he : ∀ t, G (point a t) = F (point a t) / riemannZeta (r (point a t))) :
    Integrable (fun t => G (point a t)) := by
  obtain ⟨c,hc,hz⟩ := zeta_floor
  have h : Continuous (fun t => G (point a t)) :=
    hG.continuousOn.comp_continuous (by unfold point; fun_prop) (fun t => by simpa [point,band] using ha)
  refine (p.line.norm.div_const c).mono' h.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [he,norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hz _ (hr t))

private lemma edge_left {F : ℂ → ℂ} {f : ℝ → ℝ} (s : ℂ) (hs : s.re = -1/4) :
    freq f F s = mult F s * (∫ v, row s v) * lap f (1/2-s) / riemannZeta (1-s) := by
  have he := wave_factor hs
  have hn := riemannZeta_ne_zero_of_one_lt_re (s := 1-s) (by simp [hs]; norm_num)
  have hn' : riemannZeta s ≠ 0 := fun h => hn (he.symm.trans (by simp [h]))
  rw [freq, div_eq_div_iff hn' hn, ← he]
  ring

set_option maxHeartbeats 600000 in
theorem transport {F : ℂ → ℂ} {U : ℝ → ℂ} {f : ℝ → ℝ} {T : ℝ}
    (hf : fast 2 f) (hs : ∀ x, x < 0 → f x = 0)
    (hk : ∀ s, ZE.zero s → T < |s.im| → kills f s)
    (hF : AnalyticOnNhd ℂ F band)
    (hl : ∀ s, ZE.zero s → |s.im| ≤ T → analyticOrderAt xi s ≤ analyticOrderAt F s)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re-1/2| ≤ 19/20 → ‖F s‖ ≤ C)
    (hc : Continuous U) (hi : Integrable U)
    (p : Pair (5/4) F U) (q : Pair (-1/4) F U) :
    (∫ t : ℝ, freq f F (point (5/4) t)) = ∫ t : ℝ, freq f F (point (-1/4) t) := by
  obtain ⟨Q,hQ,he⟩ := numerator hf hk hF hl
  obtain ⟨C,hC,hc'⟩ := num_bound hf hs hb
  obtain ⟨D,hD,hd⟩ := bounded_factors empty_ker
  have hh : ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, |s.re-1/2| ≤ 19/20 →
      ‖xi s‖ ≤ M ∧ ‖num f F s‖ ≤ M :=
    ⟨D+C,by positivity,fun s h => ⟨(hd _ h).1.trans (by linarith), (hc' _ h).trans (by linarith)⟩⟩
  obtain ⟨B,hB,hb'⟩ := strip_bound xi_diff hQ he hh (xi_floor zeta_floor)
  obtain ⟨K,hK,hk'⟩ := arch_bound hB hb'
  let G := fun z => arch z * Q z
  have hG : AnalyticOnNhd ℂ G band := arch_analytic.mul hQ
  have h₁ (t : ℝ) : G (point (5/4) t) = freq f F (point (5/4) t) :=
    side_eq he _ (Or.inl (by norm_num [point]))
  have h₂ (t : ℝ) : G (point (-1/4) t) = freq f F (point (-1/4) t) :=
    side_eq he _ (Or.inr (by norm_num [point]))
  have pr := (p.difference (Real.log 2)).withLap (by norm_num) hf
  have pl := (q.waveLine hc hi).withLap (by norm_num) hf
  have hr := edge_bound hG (by norm_num : |(5/4:ℝ)-1/2| < 1) pr id
    (by intro t; norm_num [line,point]) h₁
  have ht := edge_bound hG (by norm_num : |(-1/4:ℝ)-1/2| < 1) pl (fun z => 1-z)
    (by intro t; norm_num [line,point])
    (fun t => (h₂ t).trans (edge_left _ (by norm_num [point])))
  have hv := slide hG hK hk' hr ht
  simpa only [h₁,h₂] using hv

end OneSide

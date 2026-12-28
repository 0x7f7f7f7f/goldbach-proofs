import Conjectures.TriangleLogSaving.Rl05.RealReader

/- Restrict the trace link of Br01.Z46Rehold to the real axis.
The strict screen is retained, including at the two end windows. -/
noncomputable section
namespace Twist.RL

open Osc Many Finset MeasureTheory
open PrimeRows (X)
open scoped Classical

variable {K : ℕ} {t E L d c h : ℝ} {G F : ℂ → ℂ}

def realRoots (t E L : ℝ) (F : ℂ → ℂ) :=
  {z : ℂ | z.im = 0 ∧ z ∈ roots t E L F}

def realWindow (t E d L c : ℝ) (F : ℂ → ℂ) :=
  let W := ∑ᶠ z ∈ realRoots t E L F, (analyticOrderNatAt F z:ℂ) * weightAt d L c z
  let D := ∑ᶠ z ∈ realRoots t E L F, (analyticOrderNatAt F z:ℝ) * ‖weightAt d L c z‖^2
  ‖W‖^2 - D

lemma real_finite (hf : (roots t E L F).Finite) : (realRoots t E L F).Finite :=
  hf.subset (fun _ hz => hz.2)

lemma real_regular (p : Pane K t E L) (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) :
    (realRoots t E L (field G K a)).Finite ∧ ∀ z ∈ realRoots t E L (field G K a),
      AnalyticAt ℂ (field G K a) z ∧ 0 < analyticOrderNatAt (field G K a) z :=
  ⟨real_finite (p.finite hg a),fun _ hz => (p.regular hg a).2 _ hz.2⟩

lemma real_trace (hf : (roots t E L F).Finite) (g : ℂ → ℂ) :
    trace F (onlyReal g) hf.toFinset = trace F g (real_finite hf).toFinset := by
  have he : (real_finite hf).toFinset = hf.toFinset.filter (fun z => z.im = 0) := by
    ext z
    simp only [Set.Finite.mem_toFinset,mem_filter,realRoots,Set.mem_setOf_eq,and_comm]
  rw [he,trace,trace,sum_filter]
  exact sum_congr rfl fun _ _ => by simp [onlyReal,mul_ite]

lemma real_chart (hh : 0 < h) (a b c : ℝ) (g : ℂ → ℂ) :
    screen a b (onlyReal g ∘ chart h c) = onlyReal (screen a b (g ∘ chart h c)) := by
  funext z
  simp only [screen,onlyReal,Function.comp_apply,chart_im,div_eq_zero_iff,hh.ne',or_false]
  split_ifs <;> rfl

lemma real_trace_link (v : View h E d L) (hf : (roots t E L F).Finite)
    (hh : (zeros (slab (d*h) (L/h)) (F ∘ chart h c)).Finite) {g : ℂ → ℂ}
    (ho : ∀ w, 1 ≤ |(w.re-c)/d| → g w = 0) :
    trace (F ∘ chart h c) (onlyReal (screen (slopeAt h E) (shiftAt t E c)
      (g ∘ chart h c))) hh.toFinset = trace F g (real_finite hf).toFinset := by
  rw [← real_trace hf,← real_chart v.pos]
  exact v.trace_link hf hh fun w hz => by simp [onlyReal,ho w hz]

lemma real_const (u : ℂ) (f : ℂ → ℂ) :
    onlyReal (fun z => u*f z) = fun z => u*onlyReal f z := by
  funext z
  simp [onlyReal,mul_ite]

lemma real_window_eq (v : View h E d L) (hf : (roots t E L F).Finite)
    (hh : (zeros (slab (d*h) (L/h)) (F ∘ chart h c)).Finite) :
    realWindow t E d L c F =
      ‖trace (F ∘ chart h c) (onlyReal (screen (slopeAt h E) (shiftAt t E c)
        (window (d*h) (L/h)))) hh.toFinset‖^2 -
      (trace (F ∘ chart h c) (onlyReal (screen (slopeAt h E) (shiftAt t E c)
        (fun z => (squareWindow (d*h) (L/h) z:ℂ)))) hh.toFinset).re := by
  have hw := real_trace_link v hf hh (g := weightAt d L c) (fun _ hz => weight_off hz _)
  have hd := real_trace_link v hf hh (g := fun w => ((‖weightAt d L c w‖^2:ℝ):ℂ))
    (fun w hz => by simp [weight_off hz L])
  have he : weightAt d L c ∘ chart h c =
      fun z => cis (L*c)*window (d*h) (L/h) z := funext (v.weight_chart c)
  have hs : (fun w => ((‖weightAt d L c w‖^2:ℝ):ℂ)) ∘ chart h c =
      fun z => (squareWindow (d*h) (L/h) z:ℂ) := by
    funext z
    rw [Function.comp_apply,v.weight_chart,norm_mul,cis_norm,one_mul]
    rfl
  rw [he,screen_const,real_const,trace_const] at hw
  rw [hs] at hd
  unfold realWindow
  rw [finsum_mem_eq_finite_toFinset_sum _ (real_finite hf),
    finsum_mem_eq_finite_toFinset_sum _ (real_finite hf),hd,
    ← one_mul ‖trace _ _ hh.toFinset‖,← cis_norm (L*c),← norm_mul,hw]
  simp only [trace,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.ofReal_re,
    Complex.natCast_im,zero_mul,sub_zero]

lemma real_one_charge {H : X K → ℂ → ℂ}
    (v : View h E d L) (hf : (roots t E L F).Finite) (x : X K) (hg : H x = F ∘ chart h c)
    (hh : (zeros (slab (d*h) (L/h)) (H x)).Finite) :
    realWindow t E d L c F = realCharge H (d*h) (L/h) (slopeAt h E) (shiftAt t E c) x := by
  have hx : (zeros (slab (d*h) (L/h)) (F ∘ chart h c)).Finite := hg ▸ hh
  unfold realCharge Osc.score tally
  rw [hg,finsum_mem_eq_finite_toFinset_sum _ hx,finsum_mem_eq_finite_toFinset_sum _ hx]
  exact real_window_eq v hf hx

variable {Q i : ℕ} {b : Base} {g : Many.Grid K}

def realAt (G : ℂ → ℂ) (K Q : ℕ) (t E L : ℝ) (u : Tune) (i : ℕ) (x : X K) :=
  realWindow t E (E/K) L (peak t (E/K) i) (Many.rnd G K Q (lifted x u) x)

def realObs (G : ℂ → ℂ) (K Q : ℕ) (t E L : ℝ) (u : Tune) (x : X K) :=
  ∑ i ∈ range K, realAt G K Q t E L u i x

def trueObs (G : ℂ → ℂ) (K Q : ℕ) (L : ℝ) (u : Tune) (x : X K) :=
  ∑ i ∈ range K, realWindow (epoch K) (extent K) (extent K/K) L (peak (epoch K) (extent K/K) i)
    (field G K (PrimeRows.angle Q x + Many.correction {2} u))

lemma trueObs_eq (hq : 2 ≤ Q) (u : Tune) :
    trueObs G K Q L u = realObs G K Q (epoch K) (extent K) L (Many.modify {2} u) := by
  funext x
  simp only [trueObs,realObs,realAt,Many.rnd,Many.phase_exact (include_two hq)]

lemma real_single (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) (hi : i < K) (u : Tune) :
    realAt G K g.Q t E L u i = realCharge (Many.setup g hg t E u i).unheld
      (E/K*Real.log K) (L/Real.log K) (slopeAt (Real.log K) E)
      (shiftAt t E (peak t (E/K) i)) := by
  funext x
  have hw := open_window p ha hg hf hi u
  have he : realCharge (Many.setup g hg t E u i).unheld (E/K*Real.log K)
      (L/Real.log K) (slopeAt (Real.log K) E) (shiftAt t E (peak t (E/K) i)) x =
      realCharge (Many.setup g hg t E u i).orig (E/K*Real.log K)
      (L/Real.log K) (slopeAt (Real.log K) E) (shiftAt t E (peak t (E/K) i)) x := by
    simp only [realCharge,Osc.score,hw.uncast]
  rw [he]
  exact real_one_charge p.view (p.finite hg _) x rfl (hw.orig_finite x)

lemma realAt_int (p : Pane K t E L) (ha : Chamber g b) (hg : Rsv.IsLogGamma G)
    (hf : L/Real.log K ≤ b.w 3000000) (hi : i < K) (u : Tune) :
    Integrable (realAt G K g.Q t E L u i) (law K) := by
  rw [real_single p ha hg hf hi]
  exact real_raw_int (open_window p ha hg hf hi u) _ _

lemma realAt_bound (p : Pane K t E L) (ha : Chamber g b) (hg : Rsv.IsLogGamma G)
    (hf : L/Real.log K ≤ b.w 3000000) (hi : i < K) (u : Tune) :
    |∫ x, realAt G K g.Q t E L u i x ∂law K| ≤ b.w 4800020 := by
  rw [real_single p ha hg hf hi]
  exact real_raw_bound (open_window p ha hg hf hi u) _ _

lemma trueObs_int (p : Pane K (epoch K) (extent K) L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) (hq : 2 ≤ g.Q) (u : Tune) :
    Integrable (trueObs G K g.Q L u) (PrimeRows.μ K) := by
  rw [trueObs_eq hq,show PrimeRows.μ K = law K from cube_eq.symm]
  exact integrable_finsetSum _ fun _ hi => realAt_int p ha hg hf (mem_range.mp hi) _

end Twist.RL
end

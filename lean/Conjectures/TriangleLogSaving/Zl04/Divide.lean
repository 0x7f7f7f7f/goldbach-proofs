import Conjectures.TriangleLogSaving.Za01

/- The strip argument adapts xiao-qiu-qiu's Za01.Laplace.Result, Za01.Zeros
and Zd04.RapidTransform.Result. Only a local exponential margin is used. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology ENat
namespace PhiCone
namespace StripDiv

private lemma tail {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Integrable (fun x : ℝ => |x| ^ j * Real.exp (-b * |x|)) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ j * Real.exp (-b * x)) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (by linarith) zero_lt_one hb
  have hp : IntegrableOn (fun x : ℝ => |x| ^ j * Real.exp (-b * |x|)) (Set.Ioi 0) :=
    hi.congr_fun (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero] using hp

variable {f : ℝ → ℝ} {C : ℝ}

private lemma major {r : ℝ} (hr : r < 1) (_hC : 0 < C)
    (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) (j : ℕ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ s : ℂ, |(s-1/2).re| ≤ r → ∀ x : ℝ,
      ‖(x : ℂ)^j * Complex.exp ((s-1/2)*x) * f x‖ ≤ g x := by
  refine ⟨_, (tail (sub_pos.mpr hr) j).const_mul C, fun s hs x => ?_⟩
  have hz : ((s-1/2) * (x : ℂ)).re ≤ r * |x| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right hs (abs_nonneg x)))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz)
    (by positivity : 0 ≤ |x| ^ j)) (hf x) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show -(1-r)*|x| = r*|x| + -|x| by ring, Real.exp_add]
  ring

private lemma moment (hc : Continuous f) (hC : 0 < C)
    (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) {s : ℂ} (hs : |(s-1/2).re| < 1)
    (j : ℕ) : HasDerivAt (fun z => J f z j) (J f s (j+1)) s := by
  let G (n : ℕ) (z : ℂ) (x : ℝ) := (x : ℂ)^n * Complex.exp ((z-1/2)*x) * f x
  have hm (n : ℕ) (z : ℂ) : AEStronglyMeasurable (G n z) volume :=
    Continuous.aestronglyMeasurable (by unfold G; fun_prop)
  obtain ⟨_, hi, hu⟩ := major hs hC hf j
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  have hn : {z : ℂ | |(z-1/2).re| < r} ∈ 𝓝 s :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hr
  obtain ⟨_, hg, hv⟩ := major hr' hC hf (j+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G j) (F' := G (j+1))
    hn (Eventually.of_forall (hm j)) (hi.mono' (hm j s) (ae_of_all _ (hu s le_rfl)))
    (hm (j+1) s) (ae_of_all _ fun x z hz => hv z (le_of_lt hz) x) hg ?_).2
  refine ae_of_all _ fun x z _ => ?_
  have h := (((hasDerivAt_id' z).sub_const (1/2 : ℂ)).mul_const (x : ℂ)).cexp
  unfold G
  convert (h.const_mul ((x : ℂ)^j)).mul_const (f x : ℂ) using 1
  ring

private lemma near {s : ℂ} (hs : |(s-1/2).re| < 1) :
    ∀ᶠ z : ℂ in 𝓝 s, |(z-1/2).re| < 1 :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds hs

private lemma jets (hc : Continuous f) (hC : 0 < C)
    (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) {s : ℂ} (hs : |(s-1/2).re| < 1)
    (j : ℕ) : iteratedDeriv j (trans f) s = J f s j := by
  induction j generalizing s with
  | zero => simp [ZetaWindow.trans, J]
  | succ j ih =>
    have he : iteratedDeriv j (trans f) =ᶠ[𝓝 s] fun z => J f z j :=
      (near hs).mono fun _ hz => ih hz
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (moment hc hC hf hs j).deriv

private noncomputable def xiFactor (s : ℂ) : ℂ :=
  s * (s - 1) * Complex.Gammaℝ s / 2

private theorem xiFactor_ne {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xiFactor s ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos hs)
    (sub_ne_zero.mpr hs1)) (Complex.Gammaℝ_ne_zero_of_re_pos hs)) two_ne_zero

private theorem xi_factorization {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = riemannZeta s * xiFactor s := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hsub := sub_ne_zero.mpr hs1.symm
  rw [xi, xiFactor, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  field_simp
  ring

private theorem zero_of_xi_eq_zero {s : ℂ} (hs : xi s = 0) : zero s := by
  have hleft : 0 < s.re := by
    by_contra! h
    have hr : 1 ≤ (1 - s).re := by simpa using h
    exact xi_ne hr ((xi_sym s).trans hs)
  have hright : s.re < 1 := lt_of_not_ge fun h ↦ xi_ne h hs
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re hright.ne
  rw [xi_factorization hleft hs1] at hs
  exact ⟨hleft, hright, (mul_eq_zero.mp hs).resolve_right (xiFactor_ne hleft hs1)⟩

private theorem xi_order_finite (s : ℂ) : analyticOrderAt xi s ≠ ⊤ := by
  intro htop
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s xi_diff.analyticAt).mp htop
  exact xi_zero (congrFun he 0)

/- The archimedean factor is an analytic unit throughout the open strip.
Finiteness for zeta follows from finiteness for xi, including at multiple zeros. -/
private theorem xi_order_at_zero {s : ℂ} (hs : zero s) :
    0 < analyticOrderNatAt riemannZeta s ∧
      (analyticOrderNatAt riemannZeta s : ℕ∞) = analyticOrderAt xi s := by
  obtain ⟨hl, hr, hz⟩ := hs
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re hr.ne
  have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hG : AnalyticAt ℂ Complex.Gammaℝ s := by
    simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt s).fun_inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hl))
  have hu : AnalyticAt ℂ xiFactor s := by
    unfold xiFactor
    fun_prop
  have he : xi =ᶠ[𝓝 s] riemannZeta * xiFactor := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hl),
      eventually_ne_nhds hs1] with z h0 h1
    exact xi_factorization h0 h1
  have ho : analyticOrderAt xi s = analyticOrderAt riemannZeta s := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hu,
      hu.analyticOrderAt_eq_zero.mpr (xiFactor_ne hl hs1), add_zero]
  have hfin : analyticOrderAt riemannZeta s ≠ ⊤ := ho ▸ xi_order_finite s
  refine ⟨Nat.pos_of_ne_zero ?_, (Nat.cast_analyticOrderNatAt hfin).trans ho.symm⟩
  intro hn
  apply ha.analyticOrderAt_ne_zero.mpr hz
  rw [← Nat.cast_analyticOrderNatAt hfin, hn, Nat.cast_zero]

/- Cancel the same power in the local factorizations. The denominator of the
resulting quotient stays nonzero, even at the center of the neighborhood. -/
private theorem exists_local_quotient {F G : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z)
    (hfin : analyticOrderAt G z ≠ ⊤) (hle : analyticOrderAt G z ≤ analyticOrderAt F z) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧
      ∀ᶠ w in 𝓝 z, F w = q w * G w ∧ (w ≠ z → G w ≠ 0) := by
  obtain ⟨g, hg, hg0, hge⟩ := hG.analyticOrderAt_ne_top.mp hfin
  rw [← Nat.cast_analyticOrderNatAt hfin] at hle
  obtain ⟨f, hf, hfe⟩ := (natCast_le_analyticOrderAt hF).mp hle
  refine ⟨f / g, hf.div hg hg0, ?_⟩
  filter_upwards [hfe, hge, hg.continuousAt.eventually_ne hg0] with w hw gw hn
  rw [hw, gw, smul_eq_mul, smul_eq_mul, Pi.div_apply]
  constructor
  · rw [mul_left_comm, div_mul_cancel₀ _ hn]
  · exact fun h ↦ mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) hn

private lemma divideLocal (hc : Continuous f) (hv : vanish f) (hC : 0 < C)
    (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) (s : ℂ) :
    ∃ q : ℂ → ℂ, (|(s-1/2).re| < 1 →
      AnalyticAt ℂ q s ∧ ∀ᶠ w in 𝓝 s, trans f w = q w * xi w ∧ (w ≠ s → xi w ≠ 0)) ∧
      (¬ |(s-1/2).re| < 1 → q s = 0) := by
  by_cases hs : |(s-1/2).re| < 1
  · have ha : AnalyticAt ℂ (trans f) s := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [near hs] with z hz
      have he : trans f = fun z => J f z 0 := by funext w; simp [ZetaWindow.trans, J]
      rw [he]
      exact (moment hc hC hf hz 0).differentiableAt
    have ho : analyticOrderAt xi s ≤ analyticOrderAt (trans f) s := by
      by_cases h : xi s = 0
      · have hz := zero_of_xi_eq_zero h
        rw [← (xi_order_at_zero hz).2,
          natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
        intro j hj
        rw [jets hc hC hf hs, (hv s hz).2 j hj]
      rw [(xi_diff.analyticAt s).analyticOrderAt_eq_zero.mpr h]
      exact bot_le
    obtain ⟨q, hq⟩ := exists_local_quotient ha (xi_diff.analyticAt s) (xi_order_finite s) ho
    exact ⟨q, fun _ => hq, fun h => (h hs).elim⟩
  exact ⟨fun _ => 0, fun h => (hs h).elim, fun _ => rfl⟩

private lemma glue (hc : Continuous f) (hv : vanish f) (hC : 0 < C)
    (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    ∃ Q : ℂ → ℂ, ∀ s : ℂ, (|(s-1/2).re| < 1 →
      AnalyticAt ℂ Q s ∧ trans f s = Q s * xi s ∧ ∀ᶠ w in 𝓝[≠] s, xi w ≠ 0) ∧
      (¬ |(s-1/2).re| < 1 → Q s = 0) := by
  choose q hq hout using divideLocal hc hv hC hf
  refine ⟨fun s => q s s, fun s => ⟨fun hs => ?_, hout s⟩⟩
  obtain ⟨ha, hn⟩ := hq s hs
  refine ⟨ha.congr ?_, hn.self_of_nhds.1, ?_⟩
  · filter_upwards [hn, near hs] with w hw hw'
    by_cases h : w = s
    · rw [h]
    exact mul_right_cancel₀ (hw.2 h) (hw.1.symm.trans (hq w hw').2.self_of_nhds.1)
  · filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw'
    exact hw.2 hw'

private lemma quotient (hc : Continuous f) (hs : sym f) (hv : vanish f)
    (hC : 0 < C) (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    ∃ Q : ℂ → ℂ, (∀ s : ℂ, |(s-1/2).re| < 1 →
      AnalyticAt ℂ Q s ∧ trans f s = Q s * xi s) ∧
      (∀ s, Q (1-s) = Q s) ∧ (∀ s, Q (star s) = star (Q s)) := by
  obtain ⟨Q, hQ⟩ := glue hc hv hC hf
  have h1 (s : ℂ) : |(1-s-1/2).re| = |(s-1/2).re| := by
    rw [show 1-s-1/2 = -(s-1/2) by ring, Complex.neg_re, abs_neg]
  have h2 (s : ℂ) : |(star s-1/2).re| = |(s-1/2).re| := by simp
  refine ⟨Q, fun s h => ⟨((hQ s).1 h).1, ((hQ s).1 h).2.1⟩, ?_, ?_⟩
  · intro s
    by_cases h : |(s-1/2).re| < 1
    · obtain ⟨ha, _, hn⟩ := (hQ s).1 h
      have hd : ContinuousAt (fun w => Q (1-w)) s :=
        ((hQ (1-s)).1 (by rwa [h1])).1.continuousAt.comp
          (f := fun w : ℂ => 1-w) (by fun_prop)
      refine tendsto_nhds_unique_of_eventuallyEq
        (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
        (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hn, (near h).filter_mono nhdsWithin_le_nhds] with w hw hw'
      apply mul_right_cancel₀ hw
      have he := trans_sym hs w
      rwa [((hQ (1-w)).1 (by rwa [h1])).2.1, ((hQ w).1 hw').2.1, xi_sym] at he
    rw [(hQ s).2 h, (hQ (1-s)).2 (by rwa [h1])]
  · intro s
    by_cases h : |(s-1/2).re| < 1
    · obtain ⟨ha, _, hn⟩ := (hQ s).1 h
      have hd : ContinuousAt (fun w => Q (star w)) s :=
        ((hQ (star s)).1 (by rwa [h2])).1.continuousAt.comp
          (f := fun w : ℂ => star w) (by fun_prop)
      have he : ContinuousAt (fun w => star (Q w)) s := ha.continuousAt.star
      refine tendsto_nhds_unique_of_eventuallyEq
        (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
        (he.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hn, (near h).filter_mono nhdsWithin_le_nhds] with w hw hw'
      have hx : xi (star w) = star (xi w) := by rw [← phi_transform, trans_conj]
      apply mul_right_cancel₀ (show star (xi w) ≠ 0 by simpa using hw)
      have ht := trans_conj f w
      rwa [((hQ (star w)).1 (by rwa [h2])).2.1, ((hQ w).1 hw').2.1, hx, star_mul,
        mul_comm (star (xi w))] at ht
    rw [(hQ s).2 h, (hQ (star s)).2 (by rwa [h2]), star_zero]

end StripDiv

open StripDiv

theorem divide (f : ℝ → ℝ) (hc : Continuous f)
    (hs : sym f) (hv : vanish f)
    (hd : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    let F := fun z : ℂ => trans f (z + 1/2)
    (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 9/10 → ‖F z‖ ≤ C) ∧
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q {z : ℂ | |z.re| < 1} ∧
     (∀ z : ℂ, |z.re| < 1 → F z = xi (z + 1/2) * Q z) ∧
     (∀ z : ℂ, Q (-z) = Q z) ∧ (∀ z : ℂ, Q (star z) = star (Q z)) := by
  obtain ⟨C, hC, hf⟩ := hd
  intro F
  constructor
  · obtain ⟨g, hg, hu⟩ := major (show (9:ℝ)/10 < 1 by norm_num) hC hf 0
    refine ⟨1 + |∫ x, g x|, by positivity, fun z hz => ?_⟩
    have he := hu (z+1/2) (by rwa [add_sub_cancel_right])
    simp only [pow_zero, one_mul] at he
    exact (norm_integral_le_of_norm_le hg (ae_of_all _ he)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨Q, ha, he, hr⟩ := quotient hc hs hv hC hf
  refine ⟨fun z => Q (z+1/2), ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (ha (z+1/2) (by rw [add_sub_cancel_right]; exact hz)).1.comp
      (f := fun z : ℂ => z+1/2) (by fun_prop)
  · intro z hz
    exact (ha (z+1/2) (by rwa [add_sub_cancel_right])).2.trans (mul_comm _ _)
  · intro z
    change Q (-z+1/2) = Q (z+1/2)
    rw [show -z+1/2 = 1-(z+1/2) by ring, he]
  · intro z
    rw [← hr, star_add]
    simp

end PhiCone

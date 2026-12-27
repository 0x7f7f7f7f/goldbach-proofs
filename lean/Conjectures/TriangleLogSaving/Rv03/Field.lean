import Conjectures.TriangleLogSaving.Rv03.FieldDefs
import Conjectures.TriangleLogSaving.Rv03.Geometry
import Conjectures.TriangleLogSaving.Br01.Z47Center

noncomputable section
namespace TriangleRv03
open Filter

private theorem sample_bound {K : ℕ} {θ R : ℂ → ℂ} {z : ℂ} {A : ℝ}
    (hk : 1 ≤ (K:ℝ)) (ha : 1 ≤ A)
    (hr : ‖R z‖ ≤ A * (K:ℝ)^(-1/4:ℝ))
    (hθ : ∀ n ∈ Finset.Icc 1 K, |(θ z - z*(Real.log n : ℂ)).im| ≤ 17)
    (a : ℕ → ℝ) : ‖sample K θ R a z‖ ≤ (A + 2*Real.exp 17)*K := by
  have h₀ : ‖R z‖ ≤ A*K :=
    hr.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num : (-1:ℝ)/4 ≤ 0)).trans hk)
      (zero_le_one.trans ha))
  let q (n : ℕ) := θ z + (a n : ℂ) - z*(Real.log n : ℂ)
  have hb (n) (hn : n ∈ Finset.Icc 1 K) :
      ‖2 * Complex.cos (q n) / (Real.sqrt n : ℂ)‖ ≤ 2*Real.exp 17 := by
    have hi : |(q n).im| ≤ 17 := by
      simpa only [q,Complex.sub_im,Complex.add_im,Complex.ofReal_im,add_zero] using hθ n hn
    have hp : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr
      (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have h₁ : ‖Complex.exp (q n * Complex.I)‖ ≤ Real.exp 17 := by
      rw [Complex.norm_exp,Complex.mul_I_re,Real.exp_le_exp]
      exact (neg_le_abs _).trans hi
    have h₂ : ‖Complex.exp (-q n * Complex.I)‖ ≤ Real.exp 17 := by
      rw [Complex.norm_exp,Complex.mul_I_re,Complex.neg_im,neg_neg,Real.exp_le_exp]
      exact (le_abs_self _).trans hi
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Complex.two_cos,two_mul]
    exact (div_le_self (norm_nonneg _) hp).trans
      ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  rw [sample,add_mul]
  refine (norm_add_le _ _).trans (add_le_add h₀ ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp [mul_comm]

private theorem sheet_close {K j : ℕ} {t E L : ℝ} (p : Osc.Pane K t E L)
    (hj : j < K) {z : ℂ} (hz : z ∈ sheet K t E L j) : Osc.Close K z := by
  have hL : 100 ≤ L := by linarith [p.freq,p.log]
  obtain ⟨hl,hr,_,ht⟩ := (area p.large p.dx p.dy hL p.freq hj).loc z hz
  exact ⟨p.large,p.log,by linarith [p.lo],by linarith [p.hi],ht⟩

private theorem on_sheet_good {K : ℕ} {G : ℂ → ℂ} {z : ℂ}
    (hz : Osc.Close K z) (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) :
    AnalyticAt ℂ (Osc.field G K a) z ∧ analyticOrderAt (Osc.field G K a) z ≠ ⊤ := by
  refine ⟨hz.zone.field_an hg a,fun h => ?_⟩
  apply hz.zone.noCluster hg a
  exact Eventually.frequently (Eventually.filter_mono nhdsWithin_le_nhds
    (hz.inner.and (analyticOrderAt_eq_top.mp h)))

theorem start :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : ℂ → ℂ), Rsv.IsLogGamma G → ∀ (K : ℕ) (t L : ℝ),
    1000 ≤ K → 100 ≤ Real.log K →
    2*Real.pi*K^2 ≤ t → t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 →
    let h := Real.log (t / (2*Real.pi)) / 2
    Real.log (2*Real.pi) - 3/10 ≤ L - 2*h →
    Real.log K ≤ h ∧ h ≤ Real.log K + 1 ∧
      Frame K t (2*Real.sqrt t) L (Rsv.th G) (Osc.remTerm K) A := by
  obtain ⟨A,hA,hR⟩ := Osc.rem_wide
  have ha : 1 ≤ A + 2*Real.exp 17 := hA.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨_,ha,?_⟩
  intro G hg K t L hk hlog hlo hhi h hu
  have s : Osc.SpanTime K t := ⟨hk,hlog,hlo,hhi⟩
  have p : Osc.Pane K t (2*Real.sqrt t) L := s.pane hu
  have amp (j : ℕ) (hj : j < K) (z : ℂ) (hz : z ∈ sheet K t (2*Real.sqrt t) L j)
      (n : ℕ) (hn : n ∈ Finset.Icc 1 K) :
      |(Rsv.th G z - z*(Real.log n : ℂ)).im| ≤ 17 := by
    simpa only [Osc.waveArg,Pi.zero_apply,mul_zero,zero_add,Complex.ofReal_zero,add_zero] using
      (sheet_close p hj hz).argBound hg 0 0 hn
  refine ⟨s.log_range.1,s.log_range.2,hk,hlog,p.len,p.dx,p.dy,p.freq,ha,
    p.regular hg,?_,?_,amp,?_⟩
  · exact fun _ hj a _ hz => on_sheet_good (sheet_close p hj hz) hg a
  · intro j hj
    constructor
    · exact fun z hz => (Rsv.theta_analytic G hg z (sheet_close p hj hz).zone.thin).continuousAt.continuousWithinAt
    · exact fun _ hz => (sheet_close p hj hz).zone.rem_an.continuousAt.continuousWithinAt
  · intro j hj z hz a
    have hk' : 1 ≤ (K:ℝ) := by linarith [s.k]
    exact sample_bound hk' hA (hR K z (sheet_close p hj hz)).1 (amp j hj z hz) a

end TriangleRv03

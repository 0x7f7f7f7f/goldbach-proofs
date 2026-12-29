import Mathlib

/- Adapted from the anonymous authors of constantterm/gln, Apache-2.0.
https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear
The two Landau statements are from DirichletAnalysis/SeriesAndEntireFunctions
and RankinSelbergIntegrals/PartialLFunctions. Their proofs and the power
sum estimate are adapted for this file. -/

namespace RankinProof
open Filter
namespace GeneralLinearForms.DirichletAnalysis
def St_landau : Prop := ∀ (ι : Type) (Q f : ι → ℝ) (g : ℂ → ℂ) (σ : ℝ), (∀ p, 1 < Q p) → (∀ p, 0 ≤ f p) →
  (∀ x : ℝ, σ < x → AnalyticAt ℂ g x) → (∀ᶠ x : ℝ in atTop, HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (g x)) →
  ∀ x : ℝ, σ < x → HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (g x)

end GeneralLinearForms.DirichletAnalysis
namespace GeneralLinearForms.RankinSelbergIntegrals
def LandauLemmaExponential : Prop := ∀ (ι : Type) (Q f : ι → ℝ) (g : ℂ → ℂ) (σ : ℝ), (∀ p, 1 < Q p) → (∀ p, 0 ≤ f p) →
  (∀ x : ℝ, σ < x → AnalyticAt ℂ g x) → (∀ᶠ x : ℝ in atTop, Summable (fun p => f p * Q p ^ (-x)) ∧
    g x = (Real.exp (∑' p, f p * Q p ^ (-x)) : ℝ)) → ∀ x : ℝ, σ < x → Summable fun p => f p * Q p ^ (-x)
end GeneralLinearForms.RankinSelbergIntegrals

-- Adapted from Proofs/DirichletAnalysis/LandauDerivatives.lean
section

open Filter Complex Set Metric
open scoped Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs.LandauLemma

def L {ι : Type} (Q : ι → ℝ) (p : ι) : ℝ := Real.log (Q p)

def F {ι : Type} (Q f : ι → ℝ) (n : ℕ) (p : ι) (s : ℂ) : ℂ :=
  (f p : ℂ) * (-(L Q p : ℂ)) ^ n * cexp (-(s * L Q p))

def D {ι : Type} (Q f : ι → ℝ) (n : ℕ) (s : ℂ) : ℂ := ∑' p, F Q f n p s

section
variable {ι : Type} {Q f : ι → ℝ}

lemma L_pos (hQ : ∀ p, 1 < Q p) (p : ι) : 0 < L Q p := Real.log_pos (hQ p)

lemma rpow_eq (hQ : ∀ p, 1 < Q p) (p : ι) (x : ℝ) :
    f p * Q p ^ (-x) = f p * Real.exp (-(x * L Q p)) := by
  rw [Real.rpow_def_of_pos (by linarith [hQ p]), L]; ring_nf

lemma term_eq (hQ : ∀ p, 1 < Q p) (p : ι) (x : ℝ) :
    ((f p * Q p ^ (-x) : ℝ) : ℂ) = F Q f 0 p (x : ℂ) := by
  rw [rpow_eq hQ, F]; push_cast; simp

lemma summable_mono (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {b x : ℝ}
    (hb : Summable fun p => f p * Q p ^ (-b)) (hx : b ≤ x) :
    Summable fun p => f p * Q p ^ (-x) :=
  hb.of_nonneg_of_le (fun p => mul_nonneg (hf p) (Real.rpow_nonneg (by linarith [hQ p]) _))
    (fun p => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hQ p).le (by linarith)) (hf p))

lemma summable_bound (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {a b : ℝ} (hab : b < a)
    (hb : Summable fun p => f p * Q p ^ (-b)) (n : ℕ) :
    Summable fun p => f p * L Q p ^ n * Real.exp (-(a * L Q p)) := by
  have hb' : Summable fun p => f p * Real.exp (-(b * L Q p)) := by
    simpa only [rpow_eq hQ] using hb
  refine (hb'.mul_right ((n ! : ℝ) / (a - b) ^ n)).of_nonneg_of_le
    (fun p => by have := (L_pos hQ p).le; have := hf p; positivity) (fun p => ?_)
  have hL := (L_pos hQ p).le
  have hd : 0 < a - b := by linarith
  have key : L Q p ^ n * Real.exp (-(a * L Q p)) ≤
      Real.exp (-(b * L Q p)) * ((n ! : ℝ) / (a - b) ^ n) := by
    have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hd.le hL) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    have e : Real.exp (-(a * L Q p)) * Real.exp ((a - b) * L Q p) = Real.exp (-(b * L Q p)) := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc L Q p ^ n * Real.exp (-(a * L Q p)) * (a - b) ^ n
        = Real.exp (-(a * L Q p)) * ((a - b) ^ n * L Q p ^ n) := by ring
      _ ≤ Real.exp (-(a * L Q p)) * (Real.exp ((a - b) * L Q p) * n !) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(b * L Q p)) * n ! := by rw [← e]; ring
  calc f p * L Q p ^ n * Real.exp (-(a * L Q p))
      = f p * (L Q p ^ n * Real.exp (-(a * L Q p))) := by ring
    _ ≤ f p * (Real.exp (-(b * L Q p)) * ((n ! : ℝ) / (a - b) ^ n)) :=
        mul_le_mul_of_nonneg_left key (hf p)
    _ = _ := by ring

lemma norm_F (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) (n : ℕ) (p : ι) (s : ℂ) :
    ‖F Q f n p s‖ = f p * L Q p ^ n * Real.exp (-(s.re * L Q p)) := by
  have h1 := hf p
  have h2 := (L_pos hQ p).le
  simp [F, Complex.norm_exp, abs_of_nonneg h1, abs_of_nonneg h2]

lemma norm_F_le (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) (n : ℕ) (p : ι) {a : ℝ} (s : ℂ)
    (hs : a ≤ s.re) : ‖F Q f n p s‖ ≤ f p * L Q p ^ n * Real.exp (-(a * L Q p)) := by
  rw [norm_F hQ hf]
  have h2 := L_pos hQ p
  have h3 : 0 ≤ f p * L Q p ^ n := mul_nonneg (hf p) (pow_nonneg h2.le n)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) h3

lemma hasDerivAt_F (n : ℕ) (p : ι) (s : ℂ) : HasDerivAt (F Q f n p) (F Q f (n + 1) p s) s := by
  have h : HasDerivAt (fun w : ℂ => -(w * L Q p)) (-(1 * (L Q p : ℂ))) s :=
    ((hasDerivAt_id' s).mul_const _).neg
  have := (h.cexp).const_mul ((f p : ℂ) * (-(L Q p : ℂ)) ^ n)
  have e : F Q f (n + 1) p s =
      (f p : ℂ) * (-(L Q p : ℂ)) ^ n * (cexp (-(s * L Q p)) * -(1 * (L Q p : ℂ))) := by
    simp only [F, pow_succ]; ring
  rw [e]; exact this

lemma iter (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {c : ℝ}
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x)) :
    ∀ n : ℕ, ∀ s : ℂ, c < s.re → iteratedDeriv n (D Q f 0) s = D Q f n s := by
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    obtain ⟨a, hca, has⟩ := exists_between hs
    obtain ⟨b, hcb, hba⟩ := exists_between hca
    have hU : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hsU : s ∈ {w : ℂ | a < w.re} := has
    have heq : iteratedDeriv n (D Q f 0) =ᶠ[𝓝 s] D Q f n :=
      Filter.eventually_of_mem (hU.mem_nhds hsU) fun w hw => ih w (lt_trans hca hw)
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd := Complex.hasSum_deriv_of_summable_norm (summable_bound hQ hf hba (hc b hcb) n)
      (fun p => fun w _ => (hasDerivAt_F (Q := Q) (f := f) n p w).differentiableAt.differentiableWithinAt)
      hU (fun p w hw => norm_F_le hQ hf n p w (le_of_lt hw)) hsU
    simp only [(hasDerivAt_F _ _ _).deriv] at hd
    exact hd.tsum_eq.symm

lemma diff (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {c : ℝ}
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x)) :
    DifferentiableOn ℂ (D Q f 0) {w : ℂ | c < w.re} := by
  intro s hs
  obtain ⟨a, hca, has⟩ := exists_between (show c < s.re from hs)
  obtain ⟨b, hcb, hba⟩ := exists_between hca
  have hU : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Complex.differentiableOn_tsum_of_summable_norm (summable_bound hQ hf hba (hc b hcb) 0)
    (fun p => fun w _ => (hasDerivAt_F (Q := Q) (f := f) 0 p w).differentiableAt.differentiableWithinAt)
    hU (fun p w hw => norm_F_le hQ hf 0 p w (le_of_lt hw))
  exact (this.differentiableAt (hU.mem_nhds has)).differentiableWithinAt

end

end GeneralLinearForms.Proofs.LandauLemma

end
end

-- Adapted from Proofs/DirichletAnalysis/LandauExtension.lean
section

open Filter Complex Set Metric
open scoped Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs.LandauLemma

def T {ι : Type} (Q f : ι → ℝ) (x1 r : ℝ) (n : ℕ) (p : ι) : ℝ :=
  f p * Real.exp (-(x1 * L Q p)) * ((r / 2) * L Q p) ^ n / n !

lemma dist_real (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

section
variable {ι : Type} {Q f : ι → ℝ}

lemma hasSum_D (hQ : ∀ p, 1 < Q p) {x : ℝ} (hx : Summable fun p => f p * Q p ^ (-x)) :
    HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (D Q f 0 x) := by
  have h := (Complex.summable_ofReal.2 hx).hasSum
  simp only [term_eq hQ] at h ⊢
  exact h

lemma ident (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {g : ℂ → ℂ} {σ c : ℝ} (hσc : σ ≤ c)
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x))
    (hg : ∀ x : ℝ, σ < x → AnalyticAt ℂ g x)
    (hev : ∀ᶠ x : ℝ in atTop, HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (g x)) :
    ∀ x : ℝ, c < x → g =ᶠ[𝓝 (x : ℂ)] D Q f 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hHo : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hWo : IsOpen ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) := hHo.inter (isOpen_analyticAt ℂ g)
  have hR : (fun x : ℝ => (x : ℂ)) '' Ioi c ⊆ {z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by simpa using hx, hg x (lt_of_le_of_lt hσc hx)⟩
  have hRc : IsPreconnected ((fun x : ℝ => (x : ℂ)) '' Ioi c) :=
    isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
  obtain ⟨x0, hx0d⟩ : ∃ x0 : ℝ, x0 = max N (c + 1) := ⟨_, rfl⟩
  have hx0 : c < x0 := by rw [hx0d]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hx0N : N ≤ x0 := by rw [hx0d]; exact le_max_left _ _
  have hx0R : (x0 : ℂ) ∈ (fun x : ℝ => (x : ℂ)) '' Ioi c := ⟨x0, hx0, rfl⟩
  have hUo : IsOpen (connectedComponentIn ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)) :=
    hWo.connectedComponentIn
  have hRU := hRc.subset_connectedComponentIn hx0R hR
  have hUW := connectedComponentIn_subset ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)
  have hgU : AnalyticOnNhd ℂ g
      (connectedComponentIn ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)) :=
    fun z hz => (hUW hz).2
  have hDU : AnalyticOnNhd ℂ (D Q f 0)
      (connectedComponentIn ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)) :=
    ((diff hQ hf hc).analyticOnNhd hHo).mono (fun z hz => (hUW hz).1)
  have hreal : ∀ x : ℝ, N ≤ x → g x = D Q f 0 x := by
    intro x hx
    have h := hN x hx
    simp only [term_eq hQ] at h
    exact h.tsum_eq.symm
  have hfreq : ∃ᶠ z in 𝓝[≠] (x0 : ℂ), g z = D Q f 0 z := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] x0) (𝓝[≠] (x0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by
          have hx' : x0 < x := hx
          simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using (ne_of_gt hx'))
    exact ht.frequently (Eventually.frequently
      (eventually_nhdsWithin_of_forall fun x hx => hreal x (le_trans hx0N (le_of_lt hx))))
  have hEq := hgU.eqOn_of_preconnected_of_frequently_eq hDU isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (hR hx0R)) hfreq
  intro x hx
  have hxU := hRU ⟨x, hx, rfl⟩
  exact Filter.eventually_of_mem (hUo.mem_nhds hxU) hEq

lemma T_nonneg (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) (x1 : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (p : ι) : 0 ≤ T Q f x1 r n p :=
  div_nonneg (mul_nonneg (mul_nonneg (hf p) (Real.exp_pos _).le)
    (pow_nonneg (mul_nonneg (by linarith) (L_pos hQ p).le) n)) (Nat.cast_nonneg _)

lemma tsum_T (hQ : ∀ p, 1 < Q p) (x1 r : ℝ) (p : ι) :
    HasSum (fun n => T Q f x1 r n p) (f p * Q p ^ (-(x1 - r / 2))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r / 2) * L Q p)).mul_left
    (f p * Real.exp (-(x1 * L Q p)))
  simp only [← Real.exp_eq_exp_ℝ] at h
  have e1 : (fun n => T Q f x1 r n p) =
      fun i : ℕ => f p * Real.exp (-(x1 * L Q p)) * ((r / 2 * L Q p) ^ i / (i ! : ℝ)) := by
    funext n; simp only [T]; ring
  have e2 : f p * Real.exp (-((x1 - r / 2) * L Q p)) =
      f p * Real.exp (-(x1 * L Q p)) * Real.exp (r / 2 * L Q p) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [rpow_eq hQ, e1, e2]; exact h

lemma extend (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {g : ℂ → ℂ} {σ c : ℝ} (hσc : σ < c)
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x))
    (hg : ∀ x : ℝ, σ < x → AnalyticAt ℂ g x)
    (heq : ∀ x : ℝ, c < x → g =ᶠ[𝓝 (x : ℂ)] D Q f 0) :
    ∃ c' < c, Summable fun p => f p * Q p ^ (-c') := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg c hσc).eventually_analyticAt
  obtain ⟨x1, hx1d⟩ : ∃ x1 : ℝ, x1 = c + r / 4 := ⟨_, rfl⟩
  have hx1 : c < x1 := by rw [hx1d]; linarith
  have hdiff : DifferentiableOn ℂ g (ball (x1 : ℂ) (3 * r / 4)) := by
    intro z hz
    refine (hball z ?_).differentiableAt.differentiableWithinAt
    have h1 : dist z (x1 : ℂ) < 3 * r / 4 := hz
    have h2 : dist (x1 : ℂ) (c : ℂ) = r / 4 := by
      rw [dist_real, hx1d, abs_of_nonneg (by linarith)]; ring
    show dist z (c : ℂ) < r
    linarith [dist_triangle z (x1 : ℂ) (c : ℂ)]
  have hz : ((x1 - r / 2 : ℝ) : ℂ) ∈ ball (x1 : ℂ) (3 * r / 4) := by
    rw [mem_ball, dist_real, abs_of_nonpos (by linarith)]; linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have hit : ∀ n : ℕ, iteratedDeriv n g x1 = D Q f n x1 := fun n =>
    ((heq x1 hx1).iteratedDeriv_eq n).trans (iter hQ hf hc n x1 (by simpa using hx1))
  obtain ⟨b, hcb, hbx⟩ := exists_between hx1
  have hin : ∀ n : ℕ, Summable fun p => T Q f x1 r n p := fun n =>
    ((summable_bound hQ hf hbx (hc b hcb) n).mul_left ((r / 2) ^ n / n !)).congr
      (fun p => by simp only [T]; ring)
  have hterm : ∀ n : ℕ, (n ! : ℂ)⁻¹ • (((x1 - r / 2 : ℝ) : ℂ) - x1) ^ n • iteratedDeriv n g x1 =
      ((∑' p, T Q f x1 r n p : ℝ) : ℂ) := by
    intro n
    rw [hit n, Complex.ofReal_tsum, smul_eq_mul, smul_eq_mul, D, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; funext p
    have e : (-((r : ℂ) / 2)) ^ n * (-(L Q p : ℂ)) ^ n = ((r : ℂ) / 2 * L Q p) ^ n := by
      rw [← mul_pow, neg_mul_neg]
    have hz1 : ((x1 - r / 2 : ℝ) : ℂ) - (x1 : ℂ) = -((r : ℂ) / 2) := by push_cast; ring
    rw [hz1]
    simp only [T, F]
    push_cast
    linear_combination ((n ! : ℂ)⁻¹ * (f p : ℂ) * cexp (-((x1 : ℂ) * L Q p))) * e
  have hout : Summable fun n => ∑' p, T Q f x1 r n p := by
    have h := hT.summable
    simp only [hterm] at h
    exact Complex.summable_ofReal.1 h
  have hprod : Summable fun q : ℕ × ι => T Q f x1 r q.1 q.2 :=
    (summable_prod_of_nonneg (fun q => T_nonneg hQ hf x1 hr q.1 q.2)).2 ⟨hin, hout⟩
  have hswap : Summable fun q : ι × ℕ => T Q f x1 r q.2 q.1 := hprod.prod_symm
  have hp := ((summable_prod_of_nonneg (fun q : ι × ℕ => T_nonneg hQ hf x1 hr q.2 q.1)).1 hswap).2
  exact ⟨x1 - r / 2, by rw [hx1d]; linarith, hp.congr fun p => (tsum_T hQ x1 r p).tsum_eq⟩

end

end GeneralLinearForms.Proofs.LandauLemma

end
end

-- Adapted from Proofs/DirichletAnalysis/LandauLemma.lean
section

open Filter Complex Set Metric
open scoped Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs.LandauLemma

theorem main : GeneralLinearForms.DirichletAnalysis.St_landau := by
  intro ι Q f g σ hQ hf hg hev
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ x ≥ N, Summable fun p => f p * Q p ^ (-x) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    exact ⟨N, fun x hx => Complex.summable_ofReal.1 (hN x hx).summable⟩
  let B : Set ℝ := {c | σ ≤ c ∧ ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x)}
  have hBne : max σ N ∈ B := ⟨le_max_left _ _, fun x hx =>
    hN x (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))⟩
  have hBbdd : BddBelow B := ⟨σ, fun c hc => hc.1⟩
  have hcsσ : σ ≤ sInf B := le_csInf ⟨_, hBne⟩ fun c hc => hc.1
  have hcsB : ∀ x : ℝ, sInf B < x → Summable fun p => f p * Q p ^ (-x) := by
    intro x hx
    obtain ⟨b, hbB, hbx⟩ := exists_lt_of_csInf_lt ⟨_, hBne⟩ hx
    exact hbB.2 x hbx
  have hcs : sInf B ≤ σ := by
    by_contra hne
    have hlt : σ < sInf B := lt_of_not_ge hne
    obtain ⟨c', hc', hsc'⟩ := extend hQ hf hlt hcsB hg (ident hQ hf hcsσ hcsB hg hev)
    have hm : max σ c' ∈ B := ⟨le_max_left _ _, fun x hx =>
      summable_mono hQ hf hsc' (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))⟩
    have h1 := csInf_le hBbdd hm
    have h2 : max σ c' < sInf B := max_lt hlt hc'
    linarith
  intro x hx
  have hxs : sInf B < x := lt_of_le_of_lt hcs hx
  rw [(ident hQ hf hcsσ hcsB hg hev x hxs).eq_of_nhds]
  exact hasSum_D hQ (hcsB x hxs)

end GeneralLinearForms.Proofs.LandauLemma

end
end

-- Adapted from Proofs/RankinSelbergIntegrals/EulerProducts/LandauExponential.lean
section

open Filter

noncomputable section
namespace GeneralLinearForms.Proofs.LandauExponentialExpansion
open GeneralLinearForms.RankinSelbergIntegrals

theorem hasSum_prod_mul_of_nonneg {ι κ : Type} (a : ι → ℝ) (b : κ → ℝ) (S T : ℝ) (ha : HasSum a S) (hb : HasSum b T)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) : HasSum (fun x : ι × κ => a x.1 * b x.2) (S * T) :=
  ha.mul hb (ha.summable.mul_of_nonneg hb.summable ha0 hb0)

theorem pw {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : ℝ) (h : HasSum a S) :
    ∀ m : ℕ, HasSum (fun p : Fin m → ι => ∏ i, a (p i)) (S ^ m) := by
  intro m
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact hasSum_single (fun i => Fin.elim0 i) fun b hb => absurd (funext fun i => Fin.elim0 i) hb
  | succ m ih =>
    have hm : ∀ p : Fin m → ι, 0 ≤ ∏ i, a (p i) := fun p => Finset.prod_nonneg fun i _ => ha _
    have h2 : HasSum (fun x : ι × (Fin m → ι) => a x.1 * ∏ i, a (x.2 i)) (S * S ^ m) :=
      hasSum_prod_mul_of_nonneg a (fun p : Fin m → ι => ∏ i, a (p i)) S (S ^ m) h ih (fun i => ha i) (fun p => hm p)
    rw [pow_succ', ← (Fin.consEquiv fun _ : Fin (m + 1) => ι).hasSum_iff]
    convert h2 using 1
    funext x
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem ex1 (S : ℝ) : HasSum (fun j : ℕ => S ^ (j + 1) / ((j + 1).factorial : ℝ)) (Real.exp S - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp S
  rw [← Real.exp_eq_exp_ℝ] at h
  have := (hasSum_nat_add_iff' 1).2 h
  simpa using this

theorem expand {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : ℝ) (h : HasSum a S) :
    HasSum (fun jp : (Σ j : ℕ, Fin (j + 1) → ι) => (∏ i, a (jp.2 i)) / ((jp.1 + 1).factorial : ℝ))
      (Real.exp S - 1) := by
  have exists_place_above₆ : ∀ j : ℕ, HasSum (fun p : Fin (j + 1) → ι => (∏ i, a (p i)) / ((j + 1).factorial : ℝ))
      (S ^ (j + 1) / ((j + 1).factorial : ℝ)) :=
    fun j => (pw a ha S h (j + 1)).div_const _
  have hnn : ∀ jp : (Σ j : ℕ, Fin (j + 1) → ι), 0 ≤ (∏ i, a (jp.2 i)) / ((jp.1 + 1).factorial : ℝ) :=
    fun jp => div_nonneg (Finset.prod_nonneg fun i _ => ha _) (Nat.cast_nonneg _)
  have hsum : Summable (fun jp : (Σ j : ℕ, Fin (j + 1) → ι) => (∏ i, a (jp.2 i)) / ((jp.1 + 1).factorial : ℝ)) :=
    (summable_sigma_of_nonneg hnn).2 ⟨fun j => (exists_place_above₆ j).summable,
      (ex1 S).summable.congr fun j => ((exists_place_above₆ j).tsum_eq).symm⟩
  have h3 := hsum.hasSum.sigma exists_place_above₆
  rw [(ex1 S).unique h3]
  exact hsum.hasSum

theorem main : DirichletAnalysis.St_landau → LandauLemmaExponential := by
  intro hL ι Q f g σ hQ hf hg hev x hx
  have hQ0 : ∀ p, 0 < Q p := fun p => lt_trans one_pos (hQ p)
  let f' : (Σ j : ℕ, Fin (j + 1) → ι) → ℝ := fun jp => (∏ i, f (jp.2 i)) / ((jp.1 + 1).factorial : ℝ)
  let Q' : (Σ j : ℕ, Fin (j + 1) → ι) → ℝ := fun jp => ∏ i, Q (jp.2 i)
  have hterm : ∀ y : ℝ, ∀ jp, f' jp * Q' jp ^ (-y) =
      (∏ i, (f (jp.2 i) * Q (jp.2 i) ^ (-y))) / ((jp.1 + 1).factorial : ℝ) := by
    intro y jp
    simp only [f', Q']
    rw [Finset.prod_mul_distrib, Real.finsetProd_rpow Finset.univ (fun i => Q (jp.2 i)) (fun i _ => (hQ0 _).le) (-y)]
    ring
  have hQ' : ∀ jp, 1 < Q' jp := by
    intro jp
    simp only [Q']
    rw [Fin.prod_univ_succ]
    have h1 : (1 : ℝ) ≤ ∏ i : Fin jp.1, Q (jp.2 i.succ) := by
      calc (1 : ℝ) = ∏ _i : Fin jp.1, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => (hQ _).le
    nlinarith [hQ (jp.2 0)]
  have hf' : ∀ jp, 0 ≤ f' jp := fun jp => div_nonneg (Finset.prod_nonneg fun i _ => hf _) (Nat.cast_nonneg _)
  have hg' : ∀ y : ℝ, σ < y → AnalyticAt ℂ (fun s => g s - 1) y := fun y hy => (hg y hy).sub analyticAt_const
  have hev' : ∀ᶠ y : ℝ in atTop, HasSum (fun jp => ((f' jp * Q' jp ^ (-y) : ℝ) : ℂ)) (g y - 1) := by
    filter_upwards [hev] with y hy
    obtain ⟨hs, hgy⟩ := hy
    have ha : ∀ p, 0 ≤ f p * Q p ^ (-y) := fun p => mul_nonneg (hf p) (Real.rpow_nonneg (hQ0 p).le _)
    have he := expand _ ha _ hs.hasSum
    rw [hgy]
    have e2 : ((Real.exp (∑' p, f p * Q p ^ (-y)) : ℝ) : ℂ) - 1 =
        ((Real.exp (∑' p, f p * Q p ^ (-y)) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.hasSum_ofReal]
    convert he using 1
    funext jp
    exact hterm y jp
  have hx' := hL _ Q' f' (fun s => g s - 1) σ hQ' hf' hg' hev' x hx
  have hsR : Summable fun jp => f' jp * Q' jp ^ (-x) := Complex.summable_ofReal.1 hx'.summable
  have h0 := ((summable_sigma_of_nonneg fun jp => mul_nonneg (hf' jp)
    (Real.rpow_nonneg (by linarith [hQ' jp]) _)).1 hsR).1 0
  have e : (fun p : Fin (0 + 1) → ι => f' ⟨0, p⟩ * Q' ⟨0, p⟩ ^ (-x)) =
      (fun i => f i * Q i ^ (-x)) ∘ (Equiv.funUnique (Fin 1) ι) := by
    funext p; simp [f', Q']
  rw [e] at h0
  exact (Equiv.summable_iff _).1 h0

end GeneralLinearForms.Proofs.LandauExponentialExpansion

end
end

-- Adapted from Proofs/RankinSelbergIntegrals/EulerProducts/LargePowerSum.lean
section

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs.LogarithmPowerSums


theorem newton0 (a : Multiset ℂ) (m : ℕ) : (m : ℂ) * a.esymm m = (-1) ^ (m + 1) *
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m with x.1 < m, (-1) ^ x.1 * a.esymm x.1 * (a.map (· ^ x.2)).sum := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep a
  have hl : ((Finset.univ : Finset (Fin l.length)).val.map l.get : Multiset ℂ) = Quot.mk _ l := by
    rw [Fin.univ_val_map, List.ofFn_get]; rfl
  have h := congrArg (MvPolynomial.aeval l.get) (MvPolynomial.mul_esymm_eq_sum (Fin l.length) ℂ m)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm, hl] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [MvPolynomial.psum, map_sum, ← hl, Multiset.map_map]
  simp only [map_pow, MvPolynomial.aeval_X]
  rfl

theorem newton (a : Multiset ℂ) (m : ℕ) : (m : ℂ) * a.esymm m = (-1) ^ (m + 1) *
    ∑ i ∈ Finset.range m, (-1) ^ i * a.esymm i * (a.map (· ^ (m - i))).sum := by
  rw [newton0, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [lt_self_iff_false, if_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos (Finset.mem_range.1 hi)]

theorem big (a : Multiset ℂ) (n : ℕ) (hn : 0 < n) (hc : a.card = n) (hp : ‖a.prod‖ = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ 1 ≤ ‖(a.map (· ^ j)).sum‖ := by
  by_contra hcon
  push Not at hcon
  have cl : ∀ m, m ≤ n → ‖a.esymm m‖ ≤ 1 ∧ (0 < m → ‖a.esymm m‖ < 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simp [Multiset.esymm]
      · have h1 : (m : ℝ) * ‖a.esymm m‖ < m := by
          have e : (m : ℝ) * ‖a.esymm m‖ = ‖(m : ℂ) * a.esymm m‖ := by simp
          rw [e, newton, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine lt_of_le_of_lt (norm_sum_le _ _) ?_
          have : ∑ i ∈ Finset.range m, ‖(-1) ^ i * a.esymm i * (a.map (· ^ (m - i))).sum‖ < ∑ i ∈ Finset.range m, (1 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 h0⟩ fun i hi => ?_
            have hi' := Finset.mem_range.1 hi
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_right (ih i hi' (by omega)).1 (norm_nonneg _) (hcon (m - i) (by omega) (by omega))
          simpa using this
        have h2 : ‖a.esymm m‖ < 1 := by
          have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
          nlinarith
        exact ⟨h2.le, fun _ => h2⟩
  have := (cl n le_rfl).2 hn
  rw [← hc, Multiset.esymm, Multiset.powersetCard_self] at this
  simp [hp] at this

end GeneralLinearForms.Proofs.LogarithmPowerSums

end
end

end RankinProof

noncomputable section
namespace RankinProof
open Complex Filter Finset
open scoped ComplexConjugate Topology

def phase (q : ℕ) (t : ℝ) (d : ℕ) : ℂ :=
  exp (-((t:ℂ)*I) * d * (Real.log q:ℂ))

lemma phase_norm (q : ℕ) (t : ℝ) (d : ℕ) : ‖phase q t d‖ = 1 := by
  unfold phase
  rw [norm_exp]
  generalize Real.log (q:ℝ) = y
  simp

def traceP {l : ℕ} (a : Fin l → ℂ) (k : ℕ) := ∑ i, a i ^ k

def joint {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) (c : ℂ) (k : ℕ) :=
  traceP a k + conj (traceP b k * c^k)

lemma large {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) (c : ℂ)
    (hn : 0 < n) (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ‖c‖ = 1) :
    ∃ j : ℕ, j+1 ≤ n+m ∧ 1 ≤ ‖joint a b c (j+1)‖ := by
  let A := (univ : Finset (Fin n)).val.map a
  let B := (univ : Finset (Fin m)).val.map fun i => conj (b i * c)
  have h₁ : ‖A.prod‖ = 1 := by
    change ‖∏ i, a i‖ = 1
    simp [norm_prod,ha]
  have h₂ : ‖B.prod‖ = 1 := by
    change ‖∏ i, conj (b i * c)‖ = 1
    simp [norm_prod,hb,hc]
  obtain ⟨k,hk,he,hf⟩ := GeneralLinearForms.Proofs.LogarithmPowerSums.big (A+B) (n+m)
    (by omega) (by simp [A,B]) (by rw [Multiset.prod_add,norm_mul,h₁,h₂,one_mul])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨j,he,?_⟩
  rw [Multiset.map_add,Multiset.sum_add] at hf
  unfold A B at hf
  rw [Multiset.map_map,Multiset.map_map] at hf
  unfold joint traceP
  rw [sum_mul,map_sum]
  simp only [map_mul,map_pow,←mul_pow] at hf ⊢
  simpa only [Function.comp_apply,map_pow,mul_pow,map_mul,Finset.sum] using hf

def base (q d k : ℕ) : ℝ := (q:ℝ) ^ (d*k)
lemma base_gt {q d k : ℕ} (hq : 1 < q) (hd : 0 < d) (hk : 0 < k) :
    1 < base q d k := one_lt_pow₀ (by exact_mod_cast hq) (by positivity)

def amp {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) (q : ℕ) (t : ℝ) (d k : ℕ) : ℝ :=
  ‖joint a b (phase q t d) k‖^2 / k

lemma low (q d k K : ℕ) (hq : 1 < q) (hk : 0 < k) (hle : k ≤ K) (z : ℂ) (h : 1 ≤ ‖z‖) :
    ((q:ℝ)^d)⁻¹ ≤ K * (‖z‖^2/k * base q d k ^ (-(1/(K:ℝ)))) := by
  have ha : (1:ℝ) ≤ (q:ℝ)^d := one_le_pow₀ (by exact_mod_cast hq.le)
  have hp : 0 < (K:ℝ) := by exact_mod_cast (hk.trans_le hle)
  have he : ((q:ℝ)^d)⁻¹ ≤ base q d k ^ (-(1/(K:ℝ))) := by
    rw [base,pow_mul,←Real.rpow_natCast_mul (by positivity : 0 ≤ (q:ℝ)^d),
      ←Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le ha ?_
    rw [mul_neg,neg_le_neg_iff,←mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
    exact_mod_cast hle
  rw [←mul_assoc]
  refine he.trans (le_mul_of_one_le_left (by unfold base; positivity) ?_)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<k),one_mul]
  exact le_trans (by exact_mod_cast hle : (k:ℝ) ≤ K) (le_mul_of_one_le_right hp.le (one_le_pow₀ h))

end RankinProof
end

noncomputable section
namespace RankinProof
open Complex Filter Finset
open scoped ComplexConjugate Topology

def weight (q d k : ℕ) (s : ℂ) :=
    exp (-s * (d:ℂ) * k * (Real.log q:ℂ)) / (k:ℂ)

lemma real_weight {q : ℕ} (hq : 1 < q) (d k : ℕ) (x : ℝ) :
    weight q d k x = ((base q d k ^ (-x):ℝ):ℂ)/k := by
  have h : 0 < (q:ℝ) := by positivity
  rw [weight,base,Real.rpow_def_of_pos (by positivity),Real.log_pow,Complex.ofReal_exp]
  push_cast
  congr 2
  ring

lemma twist_weight (q d k : ℕ) (x t : ℝ) :
    weight q d k (x+t*I) = phase q t d ^ k * weight q d k x := by
  rw [phase,←Complex.exp_nat_mul,weight,weight,←mul_div_assoc,←Complex.exp_add]
  congr 2
  ring

lemma norm_expand (u v c : ℂ) (hc : ‖c‖ = 1) :
    ((‖u+conj (v*c)‖^2:ℝ):ℂ) =
      (‖u‖:ℂ)^2+(‖v‖:ℂ)^2+u*v*c+conj (u*v*c) := by
  have h (z : ℂ) : (‖z‖:ℂ)^2 = z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have he : c*conj c = 1 := by rw [←h,hc];norm_num
  rw [Complex.ofReal_pow,h,h,h]
  simp only [map_add,map_mul,starRingEnd_self_apply]
  linear_combination v * conj v * he

lemma combine {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) {q : ℕ} (hq : 1 < q)
    (t x : ℝ) (d k : ℕ) :
    ((amp a b q t d k * base q d k ^ (-x) : ℝ):ℂ) =
      (‖traceP a k‖:ℂ)^2 * weight q d k x +
      (‖traceP b k‖:ℂ)^2 * weight q d k x +
      traceP a k * traceP b k * weight q d k (x+t*I) +
      conj (traceP a k * traceP b k * weight q d k (x+t*I)) := by
  rw [amp,joint,Complex.ofReal_mul,Complex.ofReal_div,
    norm_expand _ _ _ (by rw [norm_pow,phase_norm,one_pow]),
    twist_weight,real_weight hq,Complex.ofReal_natCast]
  simp only [map_mul,map_div₀,Complex.conj_ofReal,map_natCast]
  ring

lemma analyticStar {f : ℂ → ℂ} {x : ℝ} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (x:ℂ) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  have c : Tendsto (conj : ℂ → ℂ) (𝓝 (x:ℂ)) (𝓝 (x:ℂ)) := by
    simpa [ContinuousAt] using (continuous_star.continuousAt (x := (x:ℂ)))
  filter_upwards [c.eventually h] with z hz
  have h₀ := hz.conj_conj
  rw [starRingEnd_self_apply] at h₀
  exact h₀

end RankinProof
end

open RankinProof Complex Filter
open scoped ComplexConjugate Topology

theorem Conjectures.Liuxiv.RankinPositiveBoundary : (∀ (V : Type) (q : ℕ) (d : V → ℕ) (n m : ℕ)
    (a : V → Fin n → ℂ) (b : V → Fin m → ℂ)
    (A B L : ℂ → ℂ) (t : ℝ),
    1 < q → 0 < n → 0 < m → (∀ v, 0 < d v) →
    (∀ v i, ‖a v i‖ = 1) → (∀ v j, ‖b v j‖ = 1) →
    ¬ Summable (fun v => ((q : ℝ) ^ d v)⁻¹) →
    (∀ x : ℝ, 0 < x → AnalyticAt ℂ A (x : ℂ) ∧ AnalyticAt ℂ B (x : ℂ) ∧
      AnalyticAt ℂ L ((x : ℂ) + t * Complex.I)) →
    A 1 ≠ 0 → B 1 ≠ 0 →
    let α := fun p : V × ℕ => ∑ i, a p.1 i ^ (p.2 + 1)
    let β := fun p : V × ℕ => ∑ j, b p.1 j ^ (p.2 + 1)
    let w := fun (s : ℂ) (p : V × ℕ) =>
      Complex.exp (-s * (d p.1 : ℂ) * (p.2 + 1 : ℂ) * Real.log q) / (p.2 + 1 : ℂ)
    (∀ x : ℝ, 1 < x → ∃ u v z : ℂ,
      HasSum (fun p => (‖α p‖ : ℂ) ^ 2 * w x p) u ∧
      HasSum (fun p => (‖β p‖ : ℂ) ^ 2 * w x p) v ∧
      HasSum (fun p => α p * β p * w ((x : ℂ) + t * Complex.I) p) z ∧
      A x = (x - 1 : ℂ) * Complex.exp u ∧
      B x = (x - 1 : ℂ) * Complex.exp v ∧
      L ((x : ℂ) + t * Complex.I) = Complex.exp z) →
    L (1 + t * Complex.I) ≠ 0) := by
  classical
  intro V q d n m a b A B L t hq hn _ hd ha hb hdiv han _ _ α β w h
  intro hz
  let D := dslope (fun s : ℂ => L (s+t*I)) 1
  let G := fun s : ℂ => A s * B s * D s * conj (D (conj s))
  let Q := fun p : V × ℕ => base q (d p.1) (p.2+1)
  let f := fun p : V × ℕ => amp (a p.1) (b p.1) q t (d p.1) (p.2+1)
  have hg (x : ℝ) (hx : 0 < x) : AnalyticAt ℂ G x := by
    obtain ⟨h₁,h₂,h₃⟩ := han x hx
    have h₄ : AnalyticAt ℂ D x :=
      (h₃.comp (f := fun s : ℂ => s+t*I) (analyticAt_id.add analyticAt_const)).dslope 1
    exact ((h₁.mul h₂).mul h₄).mul (analyticStar h₄)
  have H (x : ℝ) (hx : 1 < x) : Summable (fun p => f p * Q p^(-x)) ∧
      G x = (Real.exp (∑' p, f p * Q p ^ (-x)) : ℝ) := by
    obtain ⟨u,v,z,hu,hv,hs,hA,hB,hL⟩ := h x hx
    have he (s : ℂ) (p : V × ℕ) : w s p = weight q (d p.1) (p.2+1) s := by
      unfold w weight
      rw [Nat.cast_add,Nat.cast_one]
    have hsum : HasSum (fun p => ((f p * Q p^(-x):ℝ):ℂ)) (u+v+z+conj z) := by
      refine (((hu.add hv).add hs).add hs.star).congr_fun ?_
      intro p
      rw [he,he]
      exact (combine (a p.1) (b p.1) hq t x (d p.1) (p.2+1))
    refine ⟨Complex.summable_ofReal.mp hsum.summable,?_⟩
    have e : (x:ℂ) ≠ 1 := by exact_mod_cast hx.ne'
    have hd' : D x = exp z / (x-1:ℂ) := by
      rw [show D = dslope (fun s : ℂ => L (s+t*I)) 1 from rfl,dslope_of_ne _ e,slope_def_field]
      rw [hz,hL,sub_zero]
    rw [Complex.ofReal_exp,Complex.ofReal_tsum,hsum.tsum_eq,exp_add,exp_add,exp_add,exp_conj]
    dsimp only [G]
    rw [Complex.conj_ofReal,hd',hA,hB,map_div₀,map_sub,Complex.conj_ofReal,map_one]
    have hne := sub_ne_zero.mpr e
    field_simp
  let K := n+m
  have hk : 0 < K := by unfold K;omega
  have hm := GeneralLinearForms.Proofs.LandauExponentialExpansion.main
    GeneralLinearForms.Proofs.LandauLemma.main (V × ℕ) Q f G 0
    (fun p => base_gt hq (hd _) (by omega)) (fun p => by unfold f amp;positivity)
    hg ((eventually_gt_atTop (1:ℝ)).mono H) (1/(K:ℝ)) (by positivity)
  choose j hj hj' using fun v => large (a v) (b v) (phase q t (d v)) hn (ha v) (hb v)
    (phase_norm q t (d v))
  have inj : Function.Injective (fun v => (v,j v)) := fun x y e => congrArg Prod.fst e
  apply hdiv
  apply Summable.of_nonneg_of_le (fun v => by positivity) _ ((hm.comp_injective inj).mul_left (K:ℝ))
  intro v
  exact low q (d v) (j v+1) K hq (by omega) (hj v) _ (hj' v)

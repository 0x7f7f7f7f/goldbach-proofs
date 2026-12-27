import Mathlib
open scoped Classical

-- Self-proved bridge between the analytic and meromorphic descriptions of
-- the order of vanishing at s = 1, via the Mathlib analytic-order and
-- meromorphic trailing-coefficient API at the platform pin.  The BSD mother
-- entrances are stated with meromorphicOrderAt and
-- meromorphicTrailingCoeffAt, while analytic-rank formulations use
-- analyticOrderAt and iterated derivatives; this lemma translates between
-- the two, including the classical leading-coefficient form
-- L^(r)(1) / r!.  Analytic continuation, Euler product identification and
-- BSD itself are not included.

theorem Conjectures.Bsd.AnalyticOrderTrailingApi : ∀ (L : ℂ → ℂ) (r : ℕ), AnalyticAt ℂ L 1 → (analyticOrderAt L 1 = r ↔ meromorphicOrderAt L 1 = r) ∧ (analyticOrderAt L 1 = ⊤ ↔ meromorphicOrderAt L 1 = ⊤) ∧ (analyticOrderAt L 1 = r → meromorphicTrailingCoeffAt L 1 = iteratedDeriv r L 1 / r.factorial ∧ iteratedDeriv r L 1 ≠ 0 ∧ ∀ i < r, iteratedDeriv i L 1 = 0) := by
  intro L r hL
  have hM : MeromorphicAt L 1 := hL.meromorphicAt
  -- Factorisation coming from the analytic order.
  have factor_of_analytic : ∀ {n : ℕ}, analyticOrderAt L 1 = n →
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
        ∀ᶠ z in nhds (1 : ℂ), L z = (z - 1) ^ n * g z := by
    intro n hn
    obtain ⟨g, hg, hg0, hfg⟩ := (hL.analyticOrderAt_eq_natCast).mp hn
    exact ⟨g, hg, hg0, hfg.mono fun z hz => by rw [hz, smul_eq_mul]⟩
  -- A factorisation determines the meromorphic order.
  have order_of_factor : ∀ {n : ℕ} {g : ℂ → ℂ}, AnalyticAt ℂ g 1 → g 1 ≠ 0 →
      (∀ᶠ z in nhds (1 : ℂ), L z = (z - 1) ^ n * g z) →
      meromorphicOrderAt L 1 = n := by
    intro n g hg hg0 hfg
    have hne : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] fun z => (z - 1) ^ (n : ℤ) • g z := by
      filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
      rw [hz, smul_eq_mul, zpow_natCast]
    have h := (meromorphicOrderAt_eq_int_iff hM).mpr ⟨g, hg, hg0, hne⟩
    simpa using h
  -- Conversely, finite meromorphic order plus analyticity gives a factorisation
  -- on a full neighbourhood, hence the analytic order.
  have analytic_of_meromorphic : meromorphicOrderAt L 1 = r →
      analyticOrderAt L 1 = r := by
    intro hr
    have htop : meromorphicOrderAt L 1 ≠ ⊤ := by rw [hr]; simp
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_ne_top_iff hM).mp htop
    rw [hr] at hfg
    have hcont : ContinuousAt (fun z => (z - 1) ^ r * g z) 1 := by fun_prop
    have hfull : L =ᶠ[nhds (1 : ℂ)] fun z => (z - 1) ^ r * g z := by
      refine (hL.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp ?_
      filter_upwards [hfg] with z hz
      rw [hz, smul_eq_mul]
      simp
    exact (hL.analyticOrderAt_eq_natCast).mpr
      ⟨g, hg, hg0, hfull.mono fun z hz => by rw [hz, smul_eq_mul]⟩
  -- Iterated derivative of a factorised analytic function.
  have hderiv : ∀ (n : ℕ) (F G : ℂ → ℂ), AnalyticAt ℂ F 1 → AnalyticAt ℂ G 1 →
      (∀ᶠ z in nhds (1 : ℂ), F z = (z - 1) ^ n * G z) →
      iteratedDeriv n F 1 = n.factorial * G 1 := by
    intro n
    induction n with
    | zero =>
      intro F G _ _ hfg
      have h1 := Filter.Eventually.self_of_nhds hfg
      simp [iteratedDeriv_zero, h1]
    | succ n ih =>
      intro F G hF hG hfg
      set G₁ : ℂ → ℂ := fun z => ((n : ℂ) + 1) * G z + (z - 1) * deriv G z with hG₁
      have hG₁a : AnalyticAt ℂ G₁ 1 := by
        rw [hG₁]
        fun_prop
      have hderiv_eq : ∀ᶠ z in nhds (1 : ℂ), deriv F z = (z - 1) ^ n * G₁ z := by
        obtain ⟨U, hUeq, hUopen, h1U⟩ := eventually_nhds_iff.mp hfg
        filter_upwards [hUopen.mem_nhds h1U, hG.eventually_analyticAt] with z hz hzG
        have hev : F =ᶠ[nhds z] fun w => (w - 1) ^ (n + 1) * G w :=
          Filter.eventually_of_mem (hUopen.mem_nhds hz) hUeq
        rw [hev.deriv_eq]
        have hd1 : DifferentiableAt ℂ (fun w => (w - 1) ^ (n + 1)) z := by fun_prop
        have hd2 : DifferentiableAt ℂ G z := hzG.differentiableAt
        rw [deriv_fun_mul hd1 hd2]
        simp only [hG₁]
        have hpow : deriv (fun w => (w - 1) ^ (n + 1)) z
            = ((n : ℂ) + 1) * (z - 1) ^ n := by
          rw [deriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun w => w - 1) z)]
          simp
        rw [hpow]
        ring
      have hstep : iteratedDeriv (n + 1) F 1 = iteratedDeriv n (deriv F) 1 := by
        rw [iteratedDeriv_succ']
      rw [hstep, ih (deriv F) G₁ hF.deriv hG₁a hderiv_eq]
      simp only [hG₁]
      rw [Nat.factorial_succ]
      push_cast
      ring
  refine ⟨⟨fun hr => by
      obtain ⟨g, hg, hg0, hfg⟩ := factor_of_analytic hr
      exact order_of_factor hg hg0 hfg, analytic_of_meromorphic⟩, ?_, ?_⟩
  · have htop_a : analyticOrderAt L 1 = ⊤ ↔ ∀ᶠ z in nhds (1 : ℂ), L z = 0 :=
      analyticOrderAt_eq_top
    have htop_m : meromorphicOrderAt L 1 = ⊤ ↔
        ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, L z = 0 :=
      meromorphicOrderAt_eq_top_iff
    rw [htop_a, htop_m]
    constructor
    · intro h
      exact h.filter_mono nhdsWithin_le_nhds
    · intro h
      have hev : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] 0 := h.mono fun z hz => by simpa using hz
      have hc : ContinuousAt (0 : ℂ → ℂ) 1 := continuousAt_const
      have hfull : L =ᶠ[nhds (1 : ℂ)] 0 :=
        (hL.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).mp hev
      exact hfull.mono fun z hz => by simpa using hz
  · intro hr
    obtain ⟨g, hg, hg0, hfg⟩ := factor_of_analytic hr
    have htrail : meromorphicTrailingCoeffAt L 1 = g 1 := by
      apply hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0
      filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
      rw [hz, smul_eq_mul, zpow_natCast]
    have hder := hderiv r L g hL hg hfg
    have hfact : (r.factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero r
    refine ⟨?_, ?_, ?_⟩
    · rw [htrail, hder]
      field_simp
    · rw [hder]
      exact mul_ne_zero hfact hg0
    · have hle : (r : ℕ∞) ≤ analyticOrderAt L 1 := hr.ge
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hL).mp hle

import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

theorem Conjectures.Bsd.ClosureHwLegalUnitCoverExact : ∀ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty, L.Legal Set.univ → L.cover = 2 * (1 + Real.exp (-L.ret.gap)) * (L.slot ((), false)).ℓ * ((L.slot ((), false)).m * (L.slot ((), false)).b) ^ 2 * (1 - Real.exp (-(L.slot ((), false)).ℓ)) ∧ L.cover ≤ 4 * (L.slot ((), false)).ℓ * (L.slot ((), false)).b ^ 2 * (L.slot ((), false)).m * L.mass := by
  have hband : ∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (c : ℝ),
      (∫ t in q.band, c * Real.exp (-t)) =
        c * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ))) := by
    intro q c
    have hderiv : ∀ t ∈ Set.uIcc q.x (q.x + q.ℓ),
        HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := by
      intro t _
      simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg]
        using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    have hint : IntervalIntegrable (fun t => Real.exp (-t)) volume q.x (q.x + q.ℓ) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _
    unfold Strip.band
    rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hmassformula : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.mass = q.m * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hfun : (∫ t in q.band, q.f t) =
        ∫ t in q.band, (q.m * Real.exp q.x) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      unfold Strip.f
      rw [show q.x - t = q.x + (-t) by ring, Real.exp_add]
      ring
    unfold Strip.mass
    rw [hfun, hband]
    have h1 : Real.exp q.x * Real.exp (-q.x) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp q.x * Real.exp (-(q.x + q.ℓ)) = Real.exp (-q.ℓ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp q.x * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * (Real.exp q.x * Real.exp (-q.x) -
            Real.exp q.x * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * (1 - Real.exp (-q.ℓ)) := by rw [h1, h2]
  have hmomentplus : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.moment (1 / 2) = q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by
    intro q
    have hfun : (∫ t in q.band, q.f t * q.bankAt t * Real.exp ((1 / 2) * t)) =
        ∫ _t in q.band, q.m * q.b * Real.exp (q.x / 2) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      have hexp : Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
          Real.exp ((1 / 2) * t) = Real.exp (q.x / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold Strip.f Strip.bankAt
      calc q.m * Real.exp (q.x - t) * (q.b * Real.exp ((t - q.x) / 2)) *
            Real.exp ((1 / 2) * t)
          = (q.m * q.b) * (Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
              Real.exp ((1 / 2) * t)) := by ring
        _ = q.m * q.b * Real.exp (q.x / 2) := by rw [hexp]
    unfold Strip.moment
    rw [hfun]
    unfold Strip.band
    rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hmomentminus : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.moment (-1 / 2) =
        q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hfun : (∫ t in q.band, q.f t * q.bankAt t * Real.exp ((-1 / 2) * t)) =
        ∫ t in q.band, (q.m * q.b * Real.exp (q.x / 2)) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      have hexp : Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
          Real.exp ((-1 / 2) * t) = Real.exp (q.x / 2) * Real.exp (-t) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold Strip.f Strip.bankAt
      calc q.m * Real.exp (q.x - t) * (q.b * Real.exp ((t - q.x) / 2)) *
            Real.exp ((-1 / 2) * t)
          = (q.m * q.b) * (Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
              Real.exp ((-1 / 2) * t)) := by ring
        _ = q.m * q.b * Real.exp (q.x / 2) * Real.exp (-t) := by
            rw [hexp]; ring
    unfold Strip.moment
    rw [hfun, hband]
    have h1 : Real.exp (q.x / 2) * Real.exp (-q.x) = Real.exp (-q.x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ)) =
        Real.exp (-q.x / 2) * Real.exp (-q.ℓ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * q.b * Real.exp (q.x / 2) *
          (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * q.b * (Real.exp (q.x / 2) * Real.exp (-q.x) -
            Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
          rw [h1, h2]; ring
  intro L hlegal
  set q := L.slot ((), false) with hqdef
  set q' := L.slot ((), true) with hq'def
  have hpair0 := hlegal.pairs ()
  have hpair : L.ret.Pair q q' := hpair0
  have hcover : L.cover =
      (q'.moment (-1 / 2) + q.moment (-1 / 2)) *
        (q'.moment (1 / 2) + q.moment (1 / 2)) := by
    unfold Layout.cover Layout.moment
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool,
      Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp only [Fintype.sum_unique]
    rfl
  have hmassL : L.mass = q'.mass + q.mass := by
    unfold Layout.mass
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp only [Fintype.sum_unique]
    rfl
  have he1 : Real.exp (-L.ret.gap / 2) * Real.exp (-(q.x - L.ret.gap) / 2) =
      Real.exp (-q.x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp (-L.ret.gap / 2) * Real.exp ((q.x - L.ret.gap) / 2) =
      Real.exp (q.x / 2) * Real.exp (-L.ret.gap) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he3 : Real.exp (-q.x / 2) * Real.exp (q.x / 2) = 1 := by
    rw [← Real.exp_add, show -q.x / 2 + q.x / 2 = (0 : ℝ) by ring,
      Real.exp_zero]
  have hminus : q'.moment (-1 / 2) + q.moment (-1 / 2) =
      2 * (q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ))) := by
    rw [hmomentminus, hmomentminus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp (-(q.x - L.ret.gap) / 2) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ))
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp (-(q.x - L.ret.gap) / 2)) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by ring
      _ = 2 * (q.m * q.b * Real.exp (-q.x / 2) *
            (1 - Real.exp (-q.ℓ))) := by rw [he1]; ring
  have hplus : q'.moment (1 / 2) + q.moment (1 / 2) =
      (1 + Real.exp (-L.ret.gap)) * (q.m * q.b * Real.exp (q.x / 2) * q.ℓ) := by
    rw [hmomentplus, hmomentplus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp ((q.x - L.ret.gap) / 2) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp ((q.x - L.ret.gap) / 2)) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by ring
      _ = (1 + Real.exp (-L.ret.gap)) *
            (q.m * q.b * Real.exp (q.x / 2) * q.ℓ) := by rw [he2]; ring
  have hcoverexact : L.cover =
      2 * (1 + Real.exp (-L.ret.gap)) * q.ℓ * (q.m * q.b) ^ 2 *
        (1 - Real.exp (-q.ℓ)) := by
    rw [hcover, hminus, hplus]
    calc 2 * (q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ))) *
          ((1 + Real.exp (-L.ret.gap)) *
            (q.m * q.b * Real.exp (q.x / 2) * q.ℓ))
        = 2 * (1 + Real.exp (-L.ret.gap)) * q.ℓ * (q.m * q.b) ^ 2 *
            (1 - Real.exp (-q.ℓ)) *
            (Real.exp (-q.x / 2) * Real.exp (q.x / 2)) := by ring
      _ = 2 * (1 + Real.exp (-L.ret.gap)) * q.ℓ * (q.m * q.b) ^ 2 *
            (1 - Real.exp (-q.ℓ)) := by rw [he3]; ring
  have hmassexact : L.mass =
      q.m * (1 - Real.exp (-q.ℓ)) * (1 + Real.exp (-L.ret.gap / 2)) := by
    rw [hmassL, hmassformula, hmassformula, hpair.ℓ, hpair.m]
    ring
  have hgap : 0 < L.ret.gap := by
    have hlogp : 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p :=
      Conjectures.Bsd.SeedTests.Window.logp_pos L.ret.p
    have hk1 : (1 : ℝ) ≤ (L.ret.k : ℝ) := by exact_mod_cast L.ret.hk
    show 0 < 2 * (L.ret.k : ℝ) * Conjectures.Bsd.SeedTests.Window.logp L.ret.p
    positivity
  have hexpgap : Real.exp (-L.ret.gap) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith only [hgap]
  have hexpgap2 : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
    (Real.exp_pos _).le
  have hfactor : (0 : ℝ) ≤ q.ℓ * (q.m * q.b) ^ 2 * (1 - Real.exp (-q.ℓ)) := by
    have h1 : Real.exp (-q.ℓ) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith only [q.pos]
    exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _)) (by linarith only [h1])
  refine ⟨hcoverexact, ?_⟩
  rw [hcoverexact, hmassexact]
  have hcoeff : 2 * (1 + Real.exp (-L.ret.gap)) ≤
      4 * (1 + Real.exp (-L.ret.gap / 2)) := by
    linarith only [hexpgap, hexpgap2]
  calc 2 * (1 + Real.exp (-L.ret.gap)) * q.ℓ * (q.m * q.b) ^ 2 *
        (1 - Real.exp (-q.ℓ))
      = (2 * (1 + Real.exp (-L.ret.gap))) *
          (q.ℓ * (q.m * q.b) ^ 2 * (1 - Real.exp (-q.ℓ))) := by ring
    _ ≤ (4 * (1 + Real.exp (-L.ret.gap / 2))) *
          (q.ℓ * (q.m * q.b) ^ 2 * (1 - Real.exp (-q.ℓ))) :=
        mul_le_mul_of_nonneg_right hcoeff hfactor
    _ = 4 * q.ℓ * q.b ^ 2 * q.m *
          (q.m * (1 - Real.exp (-q.ℓ)) *
            (1 + Real.exp (-L.ret.gap / 2))) := by ring

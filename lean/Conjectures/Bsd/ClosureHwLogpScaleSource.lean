import Mathlib
import Conjectures.Bsd.ClosureHwPrimeImageSource
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwCoverPosSource

/- Logp scale source audit.  Logp is the natural
log of the prime, at least log 2, with exponential
the prime itself.  A prime cap therefore caps
logp and every assembly factor containing it, the
slot count times eps inverts to an exponential
lower bound on the return prime, and the image
cardinal times log 2 is at most the step logp sum.
No prime cap is proved and uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwLogpScaleSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Real.log 2 ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p) = (L.ret.p.val : ℝ) ∧ Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) ∧ (∀ P : ℝ, (L.ret.p.val : ℝ) ≤ P → Conjectures.Bsd.SeedTests.Window.logp L.ret.p ≤ Real.log P) ∧ (∀ a : E, Real.log 2 ≤ Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1) ∧ (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) * Real.log 2 ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1) ∧ (∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ Real.exp (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε / 2) ≤ (L.ret.p.val : ℝ) ∧ ∀ P : ℝ, (L.ret.p.val : ℝ) ≤ P → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ 2 * Real.log P / ε) ∧ ∀ ε M P : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ M → 0 ≤ M → (L.ret.p.val : ℝ) ≤ P → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * M * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))))) := by
  intro I E _ _ S L hL
  classical
  have hlogp_ge : ∀ p : Nat.Primes,
      Real.log 2 ≤ logp p := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by
      have h := p.2.two_le
      exact_mod_cast h
    unfold logp
    exact Real.log_le_log (by norm_num) hp2
  have hexp_logp : ∀ p : Nat.Primes,
      Real.exp (logp p) = (p.val : ℝ) := by
    intro p
    unfold logp
    exact Real.exp_log (by exact_mod_cast p.property.pos)
  have hexp_half : Real.exp (logp L.ret.p / 2) ≤
      Real.sqrt (L.ret.p.val : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (Real.exp (logp L.ret.p / 2)) ^ 2 =
        (L.ret.p.val : ℝ) := by
      rw [pow_two, ← Real.exp_add]
      have heq : logp L.ret.p / 2 + logp L.ret.p / 2 =
          logp L.ret.p := by ring
      rw [heq]
      exact hexp_logp L.ret.p
    linarith only [hsq]
  have hcap : ∀ P : ℝ, (L.ret.p.val : ℝ) ≤ P →
      logp L.ret.p ≤ Real.log P := by
    intro P hP
    unfold logp
    apply Real.log_le_log _ hP
    exact_mod_cast L.ret.p.property.pos
  have himg_log2 :
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
          Real.log 2 ≤
        ∑ a, logp (L.step a).q.1 := by
    obtain ⟨-, -, -, -, -, hfloor_fn, -⟩ :=
      Conjectures.Bsd.ClosureHwPrimeImageSource L hL
    exact (hfloor_fn (Real.log 2)
      (Real.log_pos (by norm_num))
      (fun p _ => hlogp_ge p)).1
  refine ⟨hlogp_ge L.ret.p, logp_pos L.ret.p,
    hexp_logp L.ret.p, hexp_half, hcap,
    fun a => hlogp_ge (L.step a).q.1, himg_log2,
    fun ε hε hge => ?_,
    fun ε M P hε hge hslot hM hM0 hP => ?_⟩
  · obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -,
      -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
    have hcardε2 :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤
          2 * logp L.ret.p :=
      le_trans hcardε hsumℓ
    refine ⟨hcardε2, ?_, fun P hP => ?_⟩
    · have h1 : Real.exp
            (((Finset.univ : Finset (I × Bool)).card : ℝ) *
              ε / 2) ≤ Real.exp (logp L.ret.p) :=
        Real.exp_le_exp.mpr (by linarith only [hcardε2])
      rw [hexp_logp] at h1
      exact h1
    · have hlogP : logp L.ret.p ≤ Real.log P := hcap P hP
      have h2 :
          ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤
            2 * Real.log P := by linarith only [hcardε2, hlogP]
      rw [le_div_iff₀ hε]
      have heq : 2 * Real.log P / ε * ε =
          2 * Real.log P :=
        div_mul_cancel₀ _ hε.ne'
      linarith only [h2, heq]
  · obtain ⟨hRb, -, -, -⟩ :=
      (Conjectures.Bsd.ClosureHwCoverPosSource L hL).2.2.2.2
        ε M hε hge hslot hM
    refine hRb.trans ?_
    have hlogP : logp L.ret.p ≤ Real.log P := hcap P hP
    have hbase_nonneg : (0 : ℝ) ≤
        (2 * logp L.ret.p) / ε :=
      div_nonneg (mul_nonneg (by norm_num)
        (logp_pos L.ret.p).le) hε.le
    have hbase : (2 * logp L.ret.p) / ε ≤
        (2 * Real.log P) / ε := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _
        (inv_nonneg.mpr hε.le)
      linarith only [hlogP]
    have hA : ((2 * logp L.ret.p) / ε) ^ 2 ≤
        ((2 * Real.log P) / ε) ^ 2 :=
      pow_le_pow_left₀ hbase_nonneg hbase 2
    have hcoef_nonneg : (0 : ℝ) ≤
        (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) :=
      mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by norm_num))
        (mul_nonneg (Real.sqrt_nonneg 2)
          (Real.sqrt_nonneg _))
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA hM0) hcoef_nonneg
    have heq1 : ((2 * logp L.ret.p) / ε) ^ 2 * M *
          (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((2 * logp L.ret.p) / ε) ^ 2 * M) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
    have heq2 : ((2 * Real.log P) / ε) ^ 2 * M *
          (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((2 * Real.log P) / ε) ^ 2 * M) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
    linarith only [h, heq1, heq2]

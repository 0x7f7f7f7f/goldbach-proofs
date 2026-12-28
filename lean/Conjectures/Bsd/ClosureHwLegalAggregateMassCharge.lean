import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

theorem Conjectures.Bsd.ClosureHwLegalAggregateMassCharge : ∀ {I E : Type} [Fintype I] [Fintype E] (S : Set Nat.Primes) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (B K M : ℝ), L.Legal S → (∀ i, (L.slot (i, false)).b ≤ B) → (∀ i, (L.slot (i, false)).b * (L.slot (i, false)).ℓ ≤ K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) → (∀ i, (L.slot (i, false)).m ≤ M) → 0 ≤ B → 0 ≤ K → 0 ≤ M → (∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ ≤ 24 * M * B * ∑ a, (L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) ∧ (∑ a, (L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ ≤ (Fintype.card E : ℝ) * (K * L.mass)) ∧ (∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ ≤ 24 * M * B * (Fintype.card E : ℝ) * K * L.mass) := by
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
  intro I E _instI _instE S L B K M hlegal hB hK hM hBnn hKnn hMnn
  have hbpos : ∀ r : Strip, 0 < r.b := by
    intro r
    linarith only [r.bank, r.clip]
  have hone : ∀ r : Strip, (0 : ℝ) ≤ 1 - Real.exp (-r.ℓ) := by
    intro r
    have h1 : Real.exp (-r.ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [r.pos])
    linarith only [h1]
  have hlogp : 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p :=
    Conjectures.Bsd.SeedTests.Window.logp_pos L.ret.p
  have hgapdef : L.ret.gap = 2 * (L.ret.k : ℝ) *
      Conjectures.Bsd.SeedTests.Window.logp L.ret.p := rfl
  have hk1 : (1 : ℝ) ≤ (L.ret.k : ℝ) := by exact_mod_cast L.ret.hk
  have hgappos : 0 < L.ret.gap := by
    rw [hgapdef]
    positivity
  have hexple1 : Real.exp (-L.ret.gap / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hgappos])
  have hallB : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    intro j
    obtain ⟨i, ε⟩ := j
    cases ε with
    | false => exact hB i
    | true =>
        have hpair := hlegal.pairs i
        rw [hpair.b]
        exact hB i
  have hallM : ∀ j : I × Bool, (L.slot j).m ≤ M := by
    intro j
    obtain ⟨i, ε⟩ := j
    cases ε with
    | false => exact hM i
    | true =>
        have hpair := hlegal.pairs i
        rw [hpair.m]
        exact (mul_le_of_le_one_right (L.slot (i, false)).weight.le
          hexple1).trans (hM i)
  have hfnonneg : ∀ j : I × Bool, (0 : ℝ) ≤ (L.slot j).m *
      (L.slot j).b * (L.slot j).ℓ := by
    intro j
    exact mul_nonneg (mul_nonneg (L.slot j).weight.le (hbpos _).le)
      (L.slot j).pos.le
  have hmasspair : ∀ i : I, (L.slot (i, false)).mass +
      (L.slot (i, true)).mass =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((L.slot (i, false)).m *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    have hpair := hlegal.pairs i
    rw [hmassformula, hmassformula, hpair.ℓ, hpair.m]
    ring
  have hmassexact : L.mass = (1 + Real.exp (-L.ret.gap / 2)) *
      ∑ i, (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    have hsum : L.mass =
        ∑ i, ((L.slot (i, true)).mass + (L.slot (i, false)).mass) := by
      unfold Layout.mass
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpairmass := hmasspair i
    linarith only [hpairmass]
  have hsumK : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) ≤
      K * ∑ i, (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ)
        ≤ ∑ i, (L.slot (i, false)).m *
            (K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
          apply Finset.sum_le_sum
          intro i _
          have hterm := mul_le_mul_of_nonneg_left (hK i)
            (L.slot (i, false)).weight.le
          calc (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ
              = (L.slot (i, false)).m *
                ((L.slot (i, false)).b * (L.slot (i, false)).ℓ) := by ring
            _ ≤ (L.slot (i, false)).m *
                (K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := hterm
      _ = K * ∑ i, (L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  have hchargeK : (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ) ≤ K * L.mass := by
    have hfactor : (0 : ℝ) ≤ 1 + Real.exp (-L.ret.gap / 2) := by
      have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
        (Real.exp_pos _).le
      linarith only [hexpnn]
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (K * ∑ i, (L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) :=
          mul_le_mul_of_nonneg_left hsumK hfactor
      _ = K * L.mass := by rw [hmassexact]; ring
  have hsumj : (∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpair := hlegal.pairs i
    rw [Fintype.sum_bool, hpair.m, hpair.b, hpair.ℓ]
    ring
  have hsumjle : (∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ) ≤
      K * L.mass := by
    rw [hsumj]
    exact hchargeK
  have hstepcharge : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hmb : (L.slot (L.step a).high).m *
        (L.slot (L.step a).high).b ≤ M * B :=
      mul_le_mul (hallM _) (hallB _) (hbpos _).le hMnn
    have hflow := hfnonneg (L.step a).low
    calc 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).high).b *
            (L.slot (L.step a).low).ℓ
        = 24 * (((L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) *
            ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).low).ℓ)) := by ring
      _ ≤ 24 * ((M * B) * ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmb hflow) (by norm_num)
      _ = 24 * M * B * ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) := by
          ring
  have hcardcharge : (∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) ≤
      (Fintype.card E : ℝ) * (K * L.mass) := by
    calc (∑ a, (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).low).ℓ)
        ≤ ∑ _a : E, K * L.mass := by
          apply Finset.sum_le_sum
          intro a _
          exact (Finset.single_le_sum (fun j _ => hfnonneg j)
            (Finset.mem_univ (L.step a).low)).trans hsumjle
      _ = (Fintype.card E : ℝ) * (K * L.mass) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmain : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * (Fintype.card E : ℝ) * K * L.mass := by
    have hcoeff : (0 : ℝ) ≤ 24 * M * B := by
      have h1 : (0 : ℝ) ≤ M * B := mul_nonneg hMnn hBnn
      linarith only [h1]
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ :=
          hstepcharge
      _ ≤ 24 * M * B * ((Fintype.card E : ℝ) * (K * L.mass)) :=
          mul_le_mul_of_nonneg_left hcardcharge hcoeff
      _ = 24 * M * B * (Fintype.card E : ℝ) * K * L.mass := by ring
  exact ⟨hstepcharge, hcardcharge, hmain⟩

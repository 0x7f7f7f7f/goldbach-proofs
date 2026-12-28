import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

import Conjectures.Bsd.ClosureHwLegalFiniteAggregateDebitCharge
theorem Conjectures.Bsd.ClosureHwLegalMixedLengthAggregateDebitCharge : (∀ {I E : Type} [Fintype I] [Fintype E] [Nonempty I] (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color) (T : Finset Nat.Primes) {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), L.Legal S → (∀ a, (L.step a).q.1 ∈ T) → L.d.rank = true → |L.reward R χ| ≤ ∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ → 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * (∑ i, |(L.slot (i, false)).b|) * ((∑ i, |(L.slot (i, false)).b|) + (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|)) * L.mass + (1 + Real.exp (-L.ret.gap / 2)) * (24 * (∑ i, |(L.slot (i, false)).m|) * (∑ i, |(L.slot (i, false)).b|) * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ((∑ i, |(L.slot (i, false)).b|) + (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|))) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) → ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| / (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤ (∑ i, |(L.slot (i, false)).b|) + (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|)) ∧ (∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ ≤ 24 * (∑ i, |(L.slot (i, false)).m|) * (∑ i, |(L.slot (i, false)).b|) * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ((∑ i, |(L.slot (i, false)).b|) + (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|)) * L.mass) ∧ (L.cover + |L.reward R χ| ≤ L.debit G) ∧ (L.reward R χ - L.cover ≤ L.debit G) ∧ 0 ≤ L.cover) := by
  intro I E _ _ _ S θ R L χ T r G hL hT hr hR hbudget
  let B := ∑ i, |(L.slot (i, false)).b|
  let D := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
      (1 - Real.exp (-(L.slot (i, false)).ℓ))
  have hD : D ≤ B + ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| := by
    unfold D B
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    let s := L.slot (i, false)
    change |s.b * s.ℓ| / (1 - Real.exp (-s.ℓ)) ≤ |s.b| + |s.b * s.ℓ|
    have hx : 0 < s.ℓ := s.pos
    have hd : 0 < 1 - Real.exp (-s.ℓ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
    have hu : Real.exp (-s.ℓ) * (s.ℓ + 1) ≤ 1 := by
      calc
        _ ≤ Real.exp (-s.ℓ) * Real.exp s.ℓ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_le_iff₀ hd, abs_mul, abs_of_pos hx]
    calc
      _ ≤ |s.b| * ((s.ℓ+1) * (1 - Real.exp (-s.ℓ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu]) (abs_nonneg _)
      _ = _ := by ring
  have hmass : 0 ≤ L.mass := by
    unfold OAI.NumberTheory.RankCircuits.Assembly.Layout.mass
    refine Finset.sum_nonneg fun j _ => ?_
    unfold OAI.NumberTheory.RankCircuits.Assembly.Strip.mass
    exact MeasureTheory.integral_nonneg fun _ =>
      mul_nonneg (L.slot j).weight.le (Real.exp_pos _).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcard : 1 ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hsize : 0 ≤ 2 * (Fintype.card I : ℝ) - 1 := by linarith only [hcard]
  have hM : 0 ≤ ∑ i, |(L.slot (i, false)).m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 ≤ 24 * (∑ i, |(L.slot (i, false)).m|) * B *
      ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hB)
      (mul_nonneg (Nat.cast_nonneg _) hsize)
  have hA : 0 ≤ 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (Real.exp_pos _).le)) (Real.sqrt_nonneg _)) hB
  have hF : 0 ≤ 1 + Real.exp (-L.ret.gap / 2) := add_nonneg zero_le_one (Real.exp_pos _).le
  have hKD := mul_le_mul_of_nonneg_left hD hK
  have hmono := add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hA) hmass)
    (mul_le_mul_of_nonneg_left hKD hF)
  obtain ⟨hcharge, hrest⟩ :=
    Conjectures.Bsd.ClosureHwLegalFiniteAggregateDebitCharge S θ R L χ T G
      hL hT hr hR (hmono.trans hbudget)
  exact ⟨hD, hcharge.trans (mul_le_mul_of_nonneg_right hKD hmass), hrest⟩

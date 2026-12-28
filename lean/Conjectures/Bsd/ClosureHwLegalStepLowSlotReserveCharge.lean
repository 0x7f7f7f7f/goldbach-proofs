import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

theorem auxUniform139 (ξ ω φ Ξ Ω Φ τ γ gap pval mass N : ℝ)
    (hξnn139 : (0 : ℝ) ≤ ξ) (hωnn139 : (0 : ℝ) ≤ ω)
    (hφnn139 : (0 : ℝ) ≤ φ) (hτpos : (0 : ℝ) < τ)
    (hξτge139 : (1 : ℝ) ≤ ξ / τ) (hleXi139 : ξ ≤ Ξ)
    (hleOm139 : ω ≤ Ω) (hlePhi139 : φ ≤ Φ)
    (hmassnn : (0 : ℝ) ≤ mass)
    (hcoeff139 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ)) :
    2 * (1 + Real.exp (-gap)) * Real.sqrt pval * ξ *
          ((ω * ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (φ * ξ) * ξ *
          ((ξ / τ) * (2 * (ξ / τ) - 1)) *
          ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) := by
  have hXinn139 : (0 : ℝ) ≤ Ξ := le_trans hξnn139 hleXi139
  have hOmnn139 : (0 : ℝ) ≤ Ω := le_trans hωnn139 hleOm139
  have hPhinn139 : (0 : ℝ) ≤ Φ := le_trans hφnn139 hlePhi139
  have hden139 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
    linarith only [h1]
  have hquot139 : (ω * ξ) / (1 - Real.exp (-τ)) ≤
      (Ω * Ξ) / (1 - Real.exp (-τ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hleOm139 hleXi139 hξnn139 hOmnn139)
      (inv_nonneg.mpr hden139.le)
  have hquotnn139 : (0 : ℝ) ≤ (ω * ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg (mul_nonneg hωnn139 hξnn139) hden139.le
  have hξτle139 : ξ / τ ≤ Ξ / τ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hleXi139
      (inv_nonneg.mpr hτpos.le)
  have hquadnn139 : (0 : ℝ) ≤ (ξ / τ) * (2 * (ξ / τ) - 1) :=
    mul_nonneg (by linarith only [hξτge139])
      (by linarith only [hξτge139])
  have hquad139 : (ξ / τ) * (2 * (ξ / τ) - 1) ≤
      (Ξ / τ) * (2 * (Ξ / τ) - 1) :=
    mul_le_mul hξτle139 (by linarith only [hξτle139])
      (by linarith only [hξτge139])
      (by linarith only [hξτge139, hξτle139])
  have hCnn139 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-gap)) *
      Real.sqrt pval :=
    mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-gap)])) (Real.sqrt_nonneg _)
  have hfactornn139 : (0 : ℝ) ≤ 1 + Real.exp (-gap / 2) := by
    linarith only [Real.exp_pos (-gap / 2)]
  have hfirst139 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * ξ *
        ((ω * ξ) / (1 - Real.exp (-τ))) * mass ≤
      2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hleXi139 hCnn139)
        hquot139 hquotnn139 (mul_nonneg hCnn139 hXinn139))
      hmassnn
  have hpre139 : 24 * (φ * ξ) * ξ ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left
        (mul_le_mul hlePhi139 hleXi139 hξnn139 hPhinn139)
        (by norm_num))
      hleXi139 hξnn139
      (mul_nonneg (by norm_num) (mul_nonneg hPhinn139 hXinn139))
  have hprenn139 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hPhinn139 hXinn139)) hXinn139
  have hsecond139 : (1 + Real.exp (-gap / 2)) *
        (24 * (φ * ξ) * ξ * ((ξ / τ) * (2 * (ξ / τ) - 1)) *
          ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul
        (mul_le_mul hpre139 hquad139 hquadnn139 hprenn139)
        hquot139 hquotnn139
        (mul_nonneg hprenn139 (le_trans hquadnn139 hquad139)))
      hfactornn139
  linarith only [hfirst139, hsecond139, hcoeff139]

theorem auxRelative140 (Ξ Ω Φ τ γ gap pval mass N u v y z : ℝ)
    (hΞnn140 : (0 : ℝ) ≤ Ξ) (hΩnn140 : (0 : ℝ) ≤ Ω)
    (hΦnn140 : (0 : ℝ) ≤ Φ) (hτpos : (0 : ℝ) < τ)
    (hγnn140 : (0 : ℝ) ≤ γ) (hΞτge140 : (1 : ℝ) ≤ Ξ / τ)
    (hu140 : u ≤ gap) (hv140 : gap ≤ v)
    (hpvalnn140 : (0 : ℝ) ≤ pval) (hy140 : pval ≤ y)
    (hmassnn : (0 : ℝ) ≤ mass) (hz140 : mass ≤ z)
    (hN140 : (1 : ℝ) ≤ 2 - 2 / N)
    (hcoeff140 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-v / 2)) * γ) :
    2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) := by
  have hden140 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
    linarith only [h1]
  have hquotnn140 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg (mul_nonneg hΩnn140 hΞnn140) hden140.le
  have hexp140 : Real.exp (-gap) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by linarith only [hu140])
  have hexphalf140 : Real.exp (-gap / 2) ≤ Real.exp (-u / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hu140])
  have hexpv140 : Real.exp (-v / 2) ≤ Real.exp (-gap / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hv140])
  have hsqrt140 : Real.sqrt pval ≤ Real.sqrt y :=
    Real.sqrt_le_sqrt hy140
  have hAnn140 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) :=
    mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-u)])
  have hstep140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y :=
    mul_le_mul (by linarith only [hexp140]) hsqrt140
      (Real.sqrt_nonneg _) hAnn140
  have hstepXi140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ :=
    mul_le_mul_of_nonneg_right hstep140 hΞnn140
  have hstepQ140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_le_mul_of_nonneg_right hstepXi140 hquotnn140
  have hprefixnn140 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) *
      Real.sqrt y * Ξ * ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hAnn140 (Real.sqrt_nonneg _))
      hΞnn140) hquotnn140
  have hfirst140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * z :=
    mul_le_mul hstepQ140 hz140 hmassnn hprefixnn140
  have hquadnn140 : (0 : ℝ) ≤ (Ξ / τ) * (2 * (Ξ / τ) - 1) :=
    mul_nonneg (by linarith only [hΞτge140])
      (by linarith only [hΞτge140])
  have hKnn140 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ *
      ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
      ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hΦnn140 hΞnn140)) hΞnn140) hquadnn140) hquotnn140
  have hsecond140 : (1 + Real.exp (-gap / 2)) *
        (24 * (Φ * Ξ) * Ξ * ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
        ((Ω * Ξ) / (1 - Real.exp (-τ)))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hexphalf140]) hKnn140
  have hNfactor140 : (1 : ℝ) ≤ 2 - 2 / N := hN140
  have hγle140 : γ ≤ (2 - 2 / N) * γ := by
    have h1 := mul_le_mul_of_nonneg_right hNfactor140 hγnn140
    simpa only [one_mul] using h1
  have hRHS140 : (1 + Real.exp (-v / 2)) * γ ≤
      (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) :=
    le_trans
      (mul_le_mul_of_nonneg_right (by linarith only [hexpv140]) hγnn140)
      (mul_le_mul_of_nonneg_left hγle140
        (by linarith only [Real.exp_pos (-gap / 2)]))
  linarith only [hfirst140, hsecond140, hcoeff140, hRHS140]

theorem auxGear142 (Ξ Ω Φ δ g u v y z : ℝ)
    (hΞnn142 : (0 : ℝ) ≤ Ξ) (hΩnn142 : (0 : ℝ) ≤ Ω)
    (hΦnn142 : (0 : ℝ) ≤ Φ) (hδpos142 : (0 : ℝ) < δ)
    (hΞδge142 : (1 : ℝ) ≤ Ξ / δ) (hznn142 : (0 : ℝ) ≤ z)
    (hcoeff142 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-v / 2)) * g) :
    (0 : ℝ) ≤ g := by
  have hden142 : (0 : ℝ) < 1 - Real.exp (-δ) := by
    have h1 : Real.exp (-δ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hδpos142])
    linarith only [h1]
  have hquotnn142 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-δ)) :=
    div_nonneg (mul_nonneg hΩnn142 hΞnn142) hden142.le
  have hquadnn142 : (0 : ℝ) ≤ (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
    mul_nonneg (by linarith only [hΞδge142])
      (by linarith only [hΞδge142])
  have hPnn142 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-u)])) (Real.sqrt_nonneg _)) hΞnn142
  have hfirstnn142 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-δ))) * z :=
    mul_nonneg (mul_nonneg hPnn142 hquotnn142) hznn142
  have hprefixnn142 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hΦnn142 hΞnn142)) hΞnn142
  have hsecondnn142 : (0 : ℝ) ≤ (1 + Real.exp (-u / 2)) *
        (24 * (Φ * Ξ) * Ξ * ((Ξ / δ) * (2 * (Ξ / δ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-δ)))) :=
    mul_nonneg (by linarith only [Real.exp_pos (-u / 2)])
      (mul_nonneg (mul_nonneg hprefixnn142 hquadnn142) hquotnn142)
  have hprodnn142 : (0 : ℝ) ≤ (1 + Real.exp (-v / 2)) * g :=
    le_trans (by linarith only [hfirstnn142, hsecondnn142]) hcoeff142
  by_contra hg142
  push_neg at hg142
  have hneg142 : (1 + Real.exp (-v / 2)) * g < 0 :=
    mul_neg_of_pos_of_neg
      (by linarith only [Real.exp_pos (-v / 2)]) hg142
  linarith only [hprodnn142, hneg142]

theorem Conjectures.Bsd.ClosureHwLegalStepLowSlotReserveCharge : ∀ {I E : Type} [Fintype I] [Fintype E] [Nonempty I] (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color) {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), L.Legal S → L.d.rank = true → |L.reward R χ| ≤ ∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ → (¬ L.d.N = 1) → (∀ a, ∃ b, (L.step b).q.1 = (L.step a).q.1 ∧ (L.step b).low.2 = false) → (∀ a b, (L.step a).low.2 = false → (L.step b).low.2 = false → (L.step a).low.1 = (L.step b).low.1 → (L.step a).q.1 = (L.step b).q.1) → 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * (∑ i, |(L.slot (i, false)).b|) * (((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) / (1 - Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))))) * L.mass + (1 + Real.exp (-L.ret.gap / 2)) * (24 * ((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|) * (((∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) * (2 * ((∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) - 1)) * (((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) / (1 - Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)))))) ≤ (1 + Real.exp (-L.ret.gap / 2)) * G.g → ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| / (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤ (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) / (1 - Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))))) ∧ ((∑ i, |(L.slot (i, false)).m|) ≤ (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|)) ∧ ((Fintype.card I : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) ∧ ((((Finset.univ.filter (fun a => (L.step a).low.2 = false)).image (fun a => (L.step a).q.1)).card : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) ∧ (∃ f : Nat.Primes → I, Set.InjOn f ↑((Finset.univ.filter (fun a => (L.step a).low.2 = false)).image (fun a => (L.step a).q.1))) ∧ (∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ ≤ 24 * ((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|) * (((∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) * (2 * ((∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) - 1)) * ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) / (1 - Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))))) * L.mass) ∧ (L.cover + |L.reward R χ| ≤ L.debit G) ∧ (L.reward R χ - L.cover ≤ L.debit G) ∧ 0 ≤ L.cover ∧ ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) ≤ (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) ∧ (0 ≤ (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|))) ∧ (∀ i, (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)) ≤ (L.slot (i, false)).ℓ) ∧ (∀ i, (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)) ≤ |(L.slot (i, false)).b|) ∧ (∀ i, |(L.slot (i, false)).m| ≤ (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) * |(L.slot (i, false)).b|) ∧ (∃ Φ : ℝ, 0 ≤ Φ ∧ (∀ i, |(L.slot (i, false)).m| ≤ Φ * |(L.slot (i, false)).b|) ∧ 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * (∑ i, |(L.slot (i, false)).b|) * (((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) / (1 - Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))))) * L.mass + (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * (∑ i, |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|) * (((∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) * (2 * ((∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) - 1)) * (((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) / (1 - Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)))))) ≤ (1 + Real.exp (-L.ret.gap / 2)) * G.g) ∧ (∃ μ ρ β : ℝ, 0 < μ ∧ (∀ i, μ ≤ (L.slot (i, false)).ℓ) ∧ 0 ≤ ρ ∧ (∀ i, |(L.slot (i, false)).m| ≤ ρ * |(L.slot (i, false)).b|) ∧ 0 < β ∧ (∀ i, β ≤ |(L.slot (i, false)).b|) ∧ ρ ≤ (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) ∧ (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)) ≤ β ∧ (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)) ≤ μ) ∧ ((∑ i, |(L.slot (i, false)).b|) ≤ (∑ i, |(L.slot (i, false)).b|)) ∧ (∃ T : Finset Nat.Primes, (∀ a, (L.step a).q.1 ∈ T) ∧ (∀ p ∈ T, ∃ a, (L.step a).q.1 = p ∧ (L.step a).low.2 = false) ∧ ((T.card : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|))) ∧ (∃ f : Nat.Primes → I, Set.InjOn f ↑T)) ∧ (∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ i, δ ≤ |(L.slot (i, false)).b|) ∧ 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * (∑ i, |(L.slot (i, false)).b|) * (((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) / (1 - Real.exp (-δ))) * L.mass + (1 + Real.exp (-L.ret.gap / 2)) * (24 * ((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|) * (((∑ i, |(L.slot (i, false)).b|) / δ) * (2 * ((∑ i, |(L.slot (i, false)).b|) / δ) - 1)) * (((Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (L.slot (i, false)).ℓ)) * (∑ i, |(L.slot (i, false)).b|)) / (1 - Real.exp (-δ)))) ≤ (1 + Real.exp (-L.ret.gap / 2)) * G.g ∧ (∀ τ : ℝ, (∀ i, τ ≤ (L.slot (i, false)).ℓ) → (∀ i, τ ≤ |(L.slot (i, false)).b|) → τ ≤ δ)) ∧ ((1 : ℝ) ≤ 2 - 2 / L.d.N) ∧ (∀ j, 0 < (L.slot j).b) ∧ (0 ≤ G.g) := by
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
  intro I E _instI _instE _instNE S θ R L χ r G hlegal hrank hreward hNne149 hstepreal hlowinj hcoeff142
  classical
  have hbpos149 : ∀ j, 0 < (L.slot j).b := by
    intro j
    linarith only [(L.slot j).bank, (L.slot j).clip]
  have hbpos148 : ∀ i, 0 < |(L.slot (i, false)).b| :=
    fun i => abs_pos.mpr (ne_of_gt (hbpos149 (i, false)))
  have hN140 : (1 : ℝ) ≤ 2 - 2 / L.d.N := by
    by_cases h0 : L.d.N = 0
    · rw [h0]
      norm_num
    · have h2 : 2 ≤ L.d.N := by omega
      have h2R : (2 : ℝ) ≤ L.d.N := by exact_mod_cast h2
      have h1 : (2 : ℝ) / L.d.N ≤ 1 :=
        (div_le_one (by linarith only [h2R])).mpr h2R
      linarith only [h1]
  have hbound : ∀ i, Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) ≤
      (L.slot (i, false)).ℓ :=
    fun i => le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (min_le_left _ _)
  have hfloor : ∀ i, Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) ≤
      |(L.slot (i, false)).b| :=
    fun i => le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (min_le_right _ _)
  have hδpos : (0 : ℝ) < Finset.inf' Finset.univ Finset.univ_nonempty
      (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
      Finset.univ_nonempty
      (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)
    rw [hi]
    exact lt_min (L.slot (i, false)).pos (hbpos148 i)
  have hmax148 : ∀ τ : ℝ, (∀ i, τ ≤ (L.slot (i, false)).ℓ) →
      (∀ i, τ ≤ |(L.slot (i, false)).b|) →
      τ ≤ Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) :=
    fun τ h1 h2 => Finset.le_inf' Finset.univ_nonempty
      (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)
      (fun i _ => le_min (h1 i) (h2 i))
  set δ := Finset.inf' Finset.univ Finset.univ_nonempty
    (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)
    with hδdef148
  have hceil : ∀ i, (L.slot (i, false)).ℓ ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i => (L.slot (i, false)).ℓ) :=
    fun i => Finset.le_sup' (fun i => (L.slot (i, false)).ℓ)
      (Finset.mem_univ i)
  have hbankcap : (∑ i, |(L.slot (i, false)).b|) ≤
      (∑ i, |(L.slot (i, false)).b|) := le_refl _
  set Ξ := ∑ i, |(L.slot (i, false)).b| with hΞdef147
  set Ω := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i => (L.slot (i, false)).ℓ) with hΩdef147
  have i0 : I := Classical.arbitrary I
  have hΦnn : (0 : ℝ) ≤ Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|) :=
    le_trans (div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.le_sup' (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)
        (Finset.mem_univ i0))
  have hratio : ∀ i, |(L.slot (i, false)).m| ≤
      (Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) *
        |(L.slot (i, false)).b| := by
    intro i
    have hb : (0 : ℝ) < |(L.slot (i, false)).b| :=
      lt_of_lt_of_le hδpos (hfloor i)
    calc |(L.slot (i, false)).m|
        = (|(L.slot (i, false)).m| / |(L.slot (i, false)).b|) *
            |(L.slot (i, false)).b| :=
          (div_mul_cancel₀ _ (ne_of_gt hb)).symm
      _ ≤ (Finset.sup' Finset.univ Finset.univ_nonempty
            (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) *
            |(L.slot (i, false)).b| :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup'
              (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)
              (Finset.mem_univ i)) (abs_nonneg _)
  generalize Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|) = Φ
    at hΦnn hratio hcoeff142 ⊢
  have hT : ∀ a, (L.step a).q.1 ∈
      (Finset.univ.filter (fun a => (L.step a).low.2 = false)).image
        (fun a => (L.step a).q.1) := by
    intro a
    obtain ⟨b, hb1, hb2⟩ := hstepreal a
    exact Finset.mem_image.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb2⟩, hb1⟩
  have hTreal : ∀ p ∈ (Finset.univ.filter
        (fun a => (L.step a).low.2 = false)).image
        (fun a => (L.step a).q.1),
      ∃ a, (L.step a).q.1 = p ∧ (L.step a).low.2 = false := by
    intro p hp
    obtain ⟨a, ha, hap⟩ := Finset.mem_image.mp hp
    exact ⟨a, hap, (Finset.mem_filter.mp ha).2⟩
  generalize (Finset.univ.filter (fun a => (L.step a).low.2 = false)).image
      (fun a => (L.step a).q.1) = T at hT hTreal ⊢
  have hB : ∀ i, (L.slot (i, false)).b ≤ ∑ i, |(L.slot (i, false)).b| := by
    intro i
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (L.slot (j, false)).b) (Finset.mem_univ i))
  have hM : ∀ i, (L.slot (i, false)).m ≤ ∑ i, |(L.slot (i, false)).m| := by
    intro i
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (L.slot (j, false)).m) (Finset.mem_univ i))
  have hK : ∀ i, (L.slot (i, false)).b * (L.slot (i, false)).ℓ ≤
      (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    intro i
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [(L.slot (i, false)).pos])
      linarith only [h1]
    have htermnn : ∀ j : I, (0 : ℝ) ≤
        |(L.slot (j, false)).b * (L.slot (j, false)).ℓ| /
          (1 - Real.exp (-(L.slot (j, false)).ℓ)) := by
      intro j
      apply div_nonneg (abs_nonneg _)
      have h1 : Real.exp (-(L.slot (j, false)).ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [(L.slot (j, false)).pos.le])
      linarith only [h1]
    have hle : |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
        ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
      Finset.single_le_sum (fun j _ => htermnn j) (Finset.mem_univ i)
    calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
        ≤ |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| := le_abs_self _
      _ = (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          (div_mul_cancel₀ _ (ne_of_gt hden)).symm
      _ ≤ (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_right hle hden.le
  have hBnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).b| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).m| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
      (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    apply Finset.sum_nonneg
    intro i _
    apply div_nonneg (abs_nonneg _)
    have h1 : Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [(L.slot (i, false)).pos.le])
    linarith only [h1]
  set B := ∑ i, |(L.slot (i, false)).b| with hBdef
  set K := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
    (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hKdef
  set M := ∑ i, |(L.slot (i, false)).m| with hMdef
  set W := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| with hWdef
  have hKle : K ≤ B + W := by
    have hBW : (∑ i, (|(L.slot (i, false)).b| +
        |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|)) = B + W := by
      rw [hBdef, hWdef, Finset.sum_add_distrib]
    rw [hKdef, ← hBW]
    apply Finset.sum_le_sum
    intro i _
    have hb : (0 : ℝ) < (L.slot (i, false)).b := by
      linarith only [(L.slot (i, false)).bank, (L.slot (i, false)).clip]
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hℓpos])
      linarith only [h1]
    have hlog : Real.log (1 + (L.slot (i, false)).ℓ) ≤
        (L.slot (i, false)).ℓ := by
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + (L.slot (i, false)).ℓ by linarith only [hℓpos])
      linarith only [h1]
    have hexple : Real.exp (-(L.slot (i, false)).ℓ) ≤
        (1 + (L.slot (i, false)).ℓ)⁻¹ := by
      calc Real.exp (-(L.slot (i, false)).ℓ)
          ≤ Real.exp (-Real.log (1 + (L.slot (i, false)).ℓ)) :=
            Real.exp_le_exp.mpr (by linarith only [hlog])
        _ = (1 + (L.slot (i, false)).ℓ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith only [hℓpos])]
    have hexpmul : (1 + (L.slot (i, false)).ℓ) *
        Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 := by
      calc (1 + (L.slot (i, false)).ℓ) *
            Real.exp (-(L.slot (i, false)).ℓ)
          ≤ (1 + (L.slot (i, false)).ℓ) *
              (1 + (L.slot (i, false)).ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_left hexple (by linarith only [hℓpos.le])
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (by linarith only [hℓpos] :
            (0 : ℝ) < 1 + (L.slot (i, false)).ℓ))
    have hℓle : (L.slot (i, false)).ℓ ≤
        (1 + (L.slot (i, false)).ℓ) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      have hexpand : (1 + (L.slot (i, false)).ℓ) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) =
          (1 + (L.slot (i, false)).ℓ) -
            (1 + (L.slot (i, false)).ℓ) *
              Real.exp (-(L.slot (i, false)).ℓ) := by ring
      rw [hexpand]
      linarith only [hexpmul]
    have hnum : |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| ≤
        (|(L.slot (i, false)).b| +
          |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      rw [abs_mul, abs_of_pos hb, abs_of_pos hℓpos]
      calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
          ≤ (L.slot (i, false)).b *
              ((1 + (L.slot (i, false)).ℓ) *
                (1 - Real.exp (-(L.slot (i, false)).ℓ))) :=
            mul_le_mul_of_nonneg_left hℓle hb.le
        _ = ((L.slot (i, false)).b +
              (L.slot (i, false)).b * (L.slot (i, false)).ℓ) *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by ring
    exact (div_le_iff₀ hden).mpr hnum
  have hcardIpos : 1 ≤ Fintype.card I := Fintype.card_pos
  have hDnn : (0 : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) := by
    apply mul_nonneg (by exact_mod_cast Nat.zero_le T.card)
    have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hcardIpos
    linarith only [h1]
  have hlowne : ∀ a, (L.step a).low ≠ (L.step a).high :=
    fun a => (hlegal.route a a rfl).1
  have hqeq : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
      (L.step a).low = (L.step b).low → (L.step a).q = (L.step b).q :=
    fun a b hp hl => (hlegal.route a b hp).2 (Or.inl hl)
  have hstepinj : ∀ x y : OAI.NumberTheory.RankCircuits.Assembly.Step (I × Bool),
      x.q = y.q → x.low = y.low → x.high = y.high → x = y := by
    intro x y h1 h2 h3
    cases x with
    | mk qx lx hx =>
      cases y with
      | mk qy ly hy =>
        obtain rfl : qx = qy := h1
        obtain rfl : lx = ly := h2
        obtain rfl : hx = hy := h3
        rfl
  have herasecard : ∀ j : I × Bool,
      ((Finset.univ.erase j).card : ℝ) = 2 * (Fintype.card I : ℝ) - 1 := by
    intro j
    have herase : (Finset.univ.erase j).card = 2 * Fintype.card I - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool]
      omega
    rw [herase, Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card I)]
    push_cast
    ring
  have hmult : ∀ j : I × Bool, ∀ s : Finset E,
      (∀ a ∈ s, (L.step a).low = j) →
      (s.card : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) := by
    intro j s hs
    have hhighne : ∀ a : E, (L.step a).low = j → (L.step a).high ≠ j := by
      intro a ha hhigh
      exact hlowne a (by rw [ha, hhigh])
    have hle : s.card ≤ (T ×ˢ Finset.univ.erase j).card := by
      apply Finset.card_le_card_of_injOn
        (f := fun a => ((L.step a).q.1, (L.step a).high))
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨hT a, hhighne a (hs a ha)⟩
      · intro a ha b hb hab
        have hab' : ((L.step a).q.1, (L.step a).high) =
            ((L.step b).q.1, (L.step b).high) := hab
        have hprime : (L.step a).q.1 = (L.step b).q.1 :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.1) hab'
        have hhigh : (L.step a).high = (L.step b).high :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.2) hab'
        have hlow : (L.step a).low = (L.step b).low := by
          rw [hs a ha, hs b hb]
        exact hlegal.injective (hstepinj _ _ (hqeq a b hprime hlow) hlow hhigh)
    have hleR : (s.card : ℝ) ≤ ((T ×ˢ Finset.univ.erase j).card : ℝ) := by
      exact_mod_cast hle
    rwa [Finset.card_product, Nat.cast_mul, herasecard j] at hleR
  have hbpos : ∀ r : Strip, 0 < r.b := by
    intro r
    linarith only [r.bank, r.clip]
  have hone : ∀ r : Strip, (0 : ℝ) ≤ 1 - Real.exp (-r.ℓ) := by
    intro r
    have h1 : Real.exp (-r.ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [r.pos])
    linarith only [h1]
  have hminus : ∀ i : I, (L.slot (i, true)).moment (-1 / 2) +
      (L.slot (i, false)).moment (-1 / 2) =
      2 * ((L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    have he1 : Real.exp (-L.ret.gap / 2) * Real.exp (-(q.x - L.ret.gap) / 2) =
        Real.exp (-q.x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmomentminus, hmomentminus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp (-(q.x - L.ret.gap) / 2) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ))
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp (-(q.x - L.ret.gap) / 2)) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by ring
      _ = 2 * (q.m * q.b * Real.exp (-q.x / 2) *
            (1 - Real.exp (-q.ℓ))) := by rw [he1]; ring
  have hplus : ∀ i : I, (L.slot (i, true)).moment (1 / 2) +
      (L.slot (i, false)).moment (1 / 2) =
      (1 + Real.exp (-L.ret.gap)) * ((L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2)) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    have he2 : Real.exp (-L.ret.gap / 2) * Real.exp ((q.x - L.ret.gap) / 2) =
        Real.exp (q.x / 2) * Real.exp (-L.ret.gap) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hmomentplus, hmomentplus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp ((q.x - L.ret.gap) / 2) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp ((q.x - L.ret.gap) / 2)) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by ring
      _ = (1 + Real.exp (-L.ret.gap)) *
            (q.m * q.b * q.ℓ * Real.exp (q.x / 2)) := by rw [he2]; ring
  have hmasspair : ∀ i : I, (L.slot (i, false)).mass + (L.slot (i, true)).mass =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    rw [hmassformula, hmassformula, hpair.ℓ, hpair.m]
    ring
  have hmomemtsum : ∀ a : ℝ, L.moment a =
      ∑ i, ((L.slot (i, true)).moment a + (L.slot (i, false)).moment a) := by
    intro a
    unfold Layout.moment
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
  have hU : L.moment (-1 / 2) = 2 * ∑ i, (L.slot (i, false)).m *
      (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
      Real.exp (-(L.slot (i, false)).x / 2) := by
    rw [hmomemtsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hminus i]
    ring
  have hV : L.moment (1 / 2) = (1 + Real.exp (-L.ret.gap)) *
      ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2) := by
    rw [hmomemtsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hplus i]
  have hcoverexact : L.cover = 2 * (1 + Real.exp (-L.ret.gap)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by
    unfold Layout.cover
    rw [hU, hV]
    ring
  have hmassexact : L.mass = (1 + Real.exp (-L.ret.gap / 2)) *
      ∑ i, (L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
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
  have hppos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    exact_mod_cast L.ret.p.property.pos
  have hexpsqrt : Real.exp
      (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) =
      Real.sqrt (L.ret.p.val : ℝ) := by
    have hlogp : Conjectures.Bsd.SeedTests.Window.logp L.ret.p =
        Real.log (L.ret.p.val : ℝ) := rfl
    rw [hlogp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hppos]
    congr 1
    ring
  have hAnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).m *
      (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    intro i
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
      (hbpos _).le) (hone _)
  have hBnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).m *
      (L.slot (i, false)).b * (L.slot (i, false)).ℓ := by
    intro i
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
      (hbpos _).le) (L.slot (i, false)).pos.le
  have hterm : ∀ i j : I, ((L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      ((L.slot (j, false)).m * (L.slot (j, false)).b *
        (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        (((L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        ((L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ)) := by
    intro i j
    have hspan := hlegal.span j i
    have hℓj := (L.slot (j, false)).pos
    have hexple : Real.exp (((L.slot (j, false)).x -
        (L.slot (i, false)).x) / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) := by
      have h1 : Real.exp (((L.slot (j, false)).x -
          (L.slot (i, false)).x) / 2) ≤
          Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hspan, hℓj])
      rwa [hexpsqrt] at h1
    have hexp : Real.exp (-(L.slot (i, false)).x / 2) *
        Real.exp ((L.slot (j, false)).x / 2) =
        Real.exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hAB : (0 : ℝ) ≤ ((L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        ((L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ) :=
      mul_nonneg (hAnonneg i) (hBnonneg j)
    calc ((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2))
        = (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          (Real.exp (-(L.slot (i, false)).x / 2) *
            Real.exp ((L.slot (j, false)).x / 2)) := by ring
      _ = (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          Real.exp (((L.slot (j, false)).x -
            (L.slot (i, false)).x) / 2) := by rw [hexp]
      _ ≤ (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          Real.sqrt (L.ret.p.val : ℝ) :=
          mul_le_mul_of_nonneg_left hexple hAB
      _ = Real.sqrt (L.ret.p.val : ℝ) *
          (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) := by ring
  have hcross : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ)) := by
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2))
        = ∑ i, ∑ j, ((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
            ((L.slot (j, false)).m * (L.slot (j, false)).b *
              (L.slot (j, false)).ℓ *
              Real.exp ((L.slot (j, false)).x / 2)) :=
          Finset.sum_mul_sum _ _ _ _
      _ ≤ ∑ i, ∑ j, Real.sqrt (L.ret.p.val : ℝ) *
            (((L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            ((L.slot (j, false)).m * (L.slot (j, false)).b *
              (L.slot (j, false)).ℓ)) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hterm i j
      _ = Real.sqrt (L.ret.p.val : ℝ) *
            ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  have hAle : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤
      ∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := by
    apply Finset.sum_le_sum
    intro i _
    have hm1e : (0 : ℝ) ≤ (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
      mul_nonneg (L.slot (i, false)).weight.le (hone _)
    have hfactor : (L.slot (i, false)).m *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
        (1 + Real.exp (-L.ret.gap / 2)) *
          ((L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
      have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
        (Real.exp_pos _).le
      nlinarith only [hm1e, hexpnn]
    calc (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))
        = (L.slot (i, false)).b * ((L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by ring
      _ ≤ (L.slot (i, false)).b * ((1 + Real.exp (-L.ret.gap / 2)) *
            ((L.slot (i, false)).m *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)))) :=
          mul_le_mul_of_nonneg_left hfactor (hbpos _).le
      _ = (L.slot (i, false)).b *
            ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := by
          rw [hmasspair i]
  have hBsum : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
      (L.slot (i, false)).b * (L.slot (i, false)).ℓ :=
    Finset.sum_nonneg fun i _ => hBnonneg i
  have hstep : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        ((∑ i, (L.slot (i, false)).b *
          ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ)) :=
    hcross.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAle hBsum) (Real.sqrt_nonneg _))
  have hcoeff : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) := by
    have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap) := (Real.exp_pos _).le
    linarith only [hexpnn]
  have hcoverbound : L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) *
      (∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) := by
    calc L.cover = (2 * (1 + Real.exp (-L.ret.gap))) *
          ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ *
            Real.exp ((L.slot (i, false)).x / 2))) := by
          rw [hcoverexact]; ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap))) *
          (Real.sqrt (L.ret.p.val : ℝ) *
            ((∑ i, (L.slot (i, false)).b *
              ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ))) :=
          mul_le_mul_of_nonneg_left hstep hcoeff
      _ = 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            (∑ i, (L.slot (i, false)).b *
              ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ) := by ring

  have hpairnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).mass +
      (L.slot (i, true)).mass := by
    intro i
    rw [hmasspair i]
    apply mul_nonneg _ (mul_nonneg (L.slot (i, false)).weight.le (hone _))
    have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
      (Real.exp_pos _).le
    linarith only [hexpnn]
  have hmasssum : L.mass = ∑ i, ((L.slot (i, false)).mass +
      (L.slot (i, true)).mass) := by
    rw [hmassexact, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hmasspair i]
  have hchargeB : (∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) ≤
      B * L.mass := by
    calc (∑ i, (L.slot (i, false)).b *
            ((L.slot (i, false)).mass + (L.slot (i, true)).mass))
        ≤ ∑ i, B * ((L.slot (i, false)).mass +
            (L.slot (i, true)).mass) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hB i) (hpairnonneg i)
      _ = B * L.mass := by rw [← Finset.mul_sum, ← hmasssum]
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
      ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass) := by
    classical
    calc (∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)
        = ∑ j, ∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
            (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).low).ℓ :=
          (Finset.sum_fiberwise_of_maps_to
            (g := fun a => (L.step a).low)
            (fun a _ => Finset.mem_univ ((L.step a).low))
            (fun a => (L.slot (L.step a).low).m *
              (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)).symm
      _ ≤ ∑ j, ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
          apply Finset.sum_le_sum
          intro j _
          have hinner : (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j),
              (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                (L.slot (L.step a).low).ℓ) =
              ((Finset.univ.filter (fun a => (L.step a).low = j)).card : ℝ) *
                ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
            calc (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
                  (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                    (L.slot (L.step a).low).ℓ)
                = ∑ _a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
                    (L.slot j).m * (L.slot j).b * (L.slot j).ℓ :=
                  Finset.sum_congr rfl fun a ha => by
                    rw [(Finset.mem_filter.mp ha).2]
              _ = (Finset.univ.filter
                    (fun a => (L.step a).low = j)).card •
                    ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) :=
                  Finset.sum_const _
              _ = ((Finset.univ.filter
                    (fun a => (L.step a).low = j)).card : ℝ) *
                    ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
                  rw [nsmul_eq_mul]
          rw [hinner]
          exact mul_le_mul_of_nonneg_right
            (hmult j _ (fun a ha => (Finset.mem_filter.mp ha).2))
            (hfnonneg j)
      _ = ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ := by
          rw [Finset.mul_sum]
      _ ≤ ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass) :=
          mul_le_mul_of_nonneg_left hsumjle hDnn
  have haggcharge : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := by
    have hcoeffnn : (0 : ℝ) ≤ 24 * M * B := by
      have h1 : (0 : ℝ) ≤ M * B := mul_nonneg hMnn hBnn
      linarith only [h1]
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ :=
          hstepcharge
      _ ≤ 24 * M * B * (((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass)) :=
          mul_le_mul_of_nonneg_left hcardcharge hcoeffnn
      _ = 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := by ring

  have hCnonneg : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) :=
    mul_nonneg hcoeff (Real.sqrt_nonneg _)
  have hcoverB : L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) :=
    hcoverbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hchargeB hCnonneg) hBsum)
  have hmassnn : (0 : ℝ) ≤ L.mass := by
    rw [hmasssum]
    exact Finset.sum_nonneg fun i _ => hpairnonneg i
  have hfactorpos : (0 : ℝ) < 1 + Real.exp (-L.ret.gap / 2) := by
    have hexppos : (0 : ℝ) < Real.exp (-L.ret.gap / 2) := Real.exp_pos _
    linarith only [hexppos]
  have hdenμ : (0 : ℝ) < 1 - Real.exp (-δ) := by
    have h1 : Real.exp (-δ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
    linarith only [h1]
  have hKle2 : K ≤ W / (1 - Real.exp (-δ)) := by
    rw [hKdef, hWdef, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hℓpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-δ) ≤
        1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) ≤ Real.exp (-δ) :=
        Real.exp_le_exp.mpr (by linarith only [hbound i])
      linarith only [h1]
    rw [div_le_iff₀ hden]
    calc |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|
        = (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-δ))) * (1 - Real.exp (-δ)) :=
          (div_mul_cancel₀ _ (ne_of_gt hdenμ)).symm
      _ ≤ (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-δ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_left hdenle
            (div_nonneg (abs_nonneg _) hdenμ.le)
  have haggcharge2M : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMnn)
        hBnn) hDnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := haggcharge
      _ = (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass) * K := by ring
      _ ≤ (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass) * (W / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have hWnn : (0 : ℝ) ≤ W := by
    rw [hWdef]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKboundnn : (0 : ℝ) ≤ W / (1 - Real.exp (-δ)) :=
    div_nonneg hWnn hdenμ.le
  have hMle : M ≤ Φ * B := by
    rw [hMdef, hBdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact hratio i
  have hcardle : (Fintype.card I : ℝ) ≤ B / δ := by
    rw [le_div_iff₀ hδpos]
    calc (Fintype.card I : ℝ) * δ = ∑ i : I, δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ B := by
          rw [hBdef]
          exact Finset.sum_le_sum fun i _ => hfloor i
  have hDle : (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) ≤
      (T.card : ℝ) * (2 * (B / δ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hcardle])
      (by exact_mod_cast Nat.zero_le T.card)
  have hinj : ∃ f : Nat.Primes → I, Set.InjOn f ↑T := by
    refine ⟨fun p => if h : ∃ a, (L.step a).q.1 = p ∧
        (L.step a).low.2 = false then
        (L.step (Classical.choose h)).low.1
      else Classical.choice inferInstance, ?_⟩
    intro p hp q hq hpq
    have hpa := hTreal p (Finset.mem_coe.mp hp)
    have hqb := hTreal q (Finset.mem_coe.mp hq)
    simp only [] at hpq
    rw [dif_pos hpa, dif_pos hqb] at hpq
    have ha := Classical.choose_spec hpa
    have hb := Classical.choose_spec hqb
    have hprime := hlowinj _ _ ha.2 hb.2 hpq
    rw [ha.1, hb.1] at hprime
    exact hprime
  have hinjkeep := hinj
  obtain ⟨f, hf⟩ := hinj
  have hTcardle : T.card ≤ Fintype.card I := by
    have h := Finset.card_le_card_of_injOn f (fun a _ => Finset.mem_univ (f a)) hf
    rwa [Finset.card_univ] at h
  have hTle : (T.card : ℝ) ≤ B / δ :=
    le_trans (by exact_mod_cast hTcardle) hcardle
  have hBβnn : (0 : ℝ) ≤ B / δ := div_nonneg hBnn hδpos.le
  have hDle2 : (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) ≤
      (B / δ) * (2 * (B / δ) - 1) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hcardIpos
    exact mul_le_mul hTle (by linarith only [hcardle]) (by linarith only [h1]) hBβnn
  have haggcharge2D : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBnn) hDnn) hKboundnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := haggcharge2M
      _ = (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass) * M := by ring
      _ ≤ (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass) * (Φ * B) :=
          mul_le_mul_of_nonneg_left hMle hfactornn
      _ = 24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have haggcharge2 : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hΦnn hBnn)) hBnn) hKboundnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := haggcharge2D
      _ = (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))) * L.mass) *
          ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by ring
      _ ≤ (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))) * L.mass) *
          ((B / δ) * (2 * (B / δ) - 1)) :=
          mul_le_mul_of_nonneg_left hDle2 hfactornn
      _ = 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have hterm1 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass ≤
      2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
        (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * L.mass :=
      mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn
    calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
          B * K * L.mass
        = (2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) * K := by ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) * (W / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = 2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have hterm2 : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hMnn) hBnn) hDnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) * (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        = ((1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)))) * K := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)))) * (W / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by ring
  have hterm2rho : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hBnn) hDnn) hKboundnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := hterm2
      _ = ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))))) * M := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))))) * (Φ * B) :=
          mul_le_mul_of_nonneg_left hMle hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by ring
  have hterm2floor : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ)))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg hΦnn hBnn)) hBnn) hKboundnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := hterm2rho
      _ = ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))))) *
          ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))))) *
          ((B / δ) * (2 * (B / δ) - 1)) :=
          mul_le_mul_of_nonneg_left hDle2 hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ)))) := by ring
  have hgnn142 : (0 : ℝ) ≤ G.g := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn142 : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hΞnn142 : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hΞnn142 : (0 : ℝ) ≤ Ξ := le_trans hΞnn142 (le_refl Ξ)
    have hΞnn142 : (0 : ℝ) ≤ Ξ := le_trans hΞnn142 (le_refl Ξ)
    have hΩnn142 : (0 : ℝ) ≤ Ω := le_trans (le_trans hΩnn142 (le_refl Ω)) (le_refl Ω)
    have hΦnn142 : (0 : ℝ) ≤ Φ :=
      le_trans (le_trans (le_trans hΦnn (le_refl Φ)) (le_refl Φ)) (le_refl Φ)
    have hBβge142 : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB142 : δ ≤ B := by
      have h1 : (1 : ℝ) * δ ≤ B := (le_div_iff₀ hδpos).mp hBβge142
      linarith only [h1]
    have hδΞ142 : δ ≤ Ξ :=
      le_trans (le_trans (le_trans (le_refl δ) hβleB142) hbankcap)
        (le_trans (le_refl Ξ) (le_refl Ξ))
    have hΞδge142 : (1 : ℝ) ≤ Ξ / δ := by
      have h1 : (1 : ℝ) * δ ≤ Ξ := by linarith only [hδΞ142]
      exact (le_div_iff₀ hδpos).mpr h1
    exact auxGear142 Ξ Ω Φ δ G.g L.ret.gap L.ret.gap
      (L.ret.p.val : ℝ) L.mass hΞnn142 hΩnn142 hΦnn142
      hδpos hΞδge142 hmassnn hcoeff142
  have hcoeff139 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn140 : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hΞnn140 : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hΞnn140 : (0 : ℝ) ≤ Ξ := le_trans hΞnn140 (le_refl Ξ)
    have hΞnn140 : (0 : ℝ) ≤ Ξ := le_trans hΞnn140 (le_refl Ξ)
    have hΩnn140 : (0 : ℝ) ≤ Ω := le_trans (le_trans hΩnn140 (le_refl Ω)) (le_refl Ω)
    have hΦnn140 : (0 : ℝ) ≤ Φ :=
      le_trans (le_trans (le_trans hΦnn (le_refl Φ)) (le_refl Φ)) (le_refl Φ)
    have hBβge140 : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB140 : δ ≤ B := by
      have h1 : (1 : ℝ) * δ ≤ B := (le_div_iff₀ hδpos).mp hBβge140
      linarith only [h1]
    have hδΞ140 : δ ≤ Ξ :=
      le_trans (le_refl δ) (le_trans (le_trans (le_trans (le_refl δ) hβleB140)
        hbankcap) (le_trans (le_refl Ξ) (le_refl Ξ)))
    have hΞδge140 : (1 : ℝ) ≤ Ξ / δ := by
      have h1 : (1 : ℝ) * δ ≤ Ξ := by linarith only [hδΞ140]
      exact (le_div_iff₀ hδpos).mpr h1
    have hpvalnn140 : (0 : ℝ) ≤ (L.ret.p.val : ℝ) := by positivity
    exact auxRelative140 Ξ Ω Φ δ G.g L.ret.gap (L.ret.p.val : ℝ)
      L.mass L.d.N L.ret.gap L.ret.gap (L.ret.p.val : ℝ) L.mass
      hΞnn140 hΩnn140 hΦnn140 hδpos hgnn142
      hΞδge140 (le_refl _) (le_refl _) hpvalnn140 (le_refl _)
      hmassnn (le_refl _) hN140 hcoeff142
  have hcoeffdelta138 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn139 : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hΞnn139 : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hΞnn139 : (0 : ℝ) ≤ Ξ := le_trans hΞnn139 (le_refl Ξ)
    have hΩnn139 : (0 : ℝ) ≤ Ω := le_trans hΩnn139 (le_refl Ω)
    have hΦnn139 : (0 : ℝ) ≤ Φ := le_trans (le_trans hΦnn (le_refl Φ)) (le_refl Φ)
    have hBβge139 : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB139 : δ ≤ B := by
      have h1 : (1 : ℝ) * δ ≤ B := (le_div_iff₀ hδpos).mp hBβge139
      linarith only [h1]
    have hδΞ139 : δ ≤ Ξ :=
      le_trans (le_refl δ) (le_trans (le_trans (le_trans (le_refl δ) hβleB139)
        hbankcap) (le_refl Ξ))
    have hΞδge139 : (1 : ℝ) ≤ Ξ / δ := by
      have h1 : (1 : ℝ) * δ ≤ Ξ := by linarith only [hδΞ139]
      exact (le_div_iff₀ hδpos).mpr h1
    exact auxUniform139 Ξ Ω Φ Ξ Ω Φ δ G.g L.ret.gap
      (L.ret.p.val : ℝ) L.mass L.d.N hΞnn139 hΩnn139 hΦnn139
      hδpos hΞδge139 (le_refl Ξ) (le_refl Ω) (le_refl Φ) hmassnn hcoeff139
  have hcoeffgamma137 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn138 : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hΞnn138 : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hΞnn138 : (0 : ℝ) ≤ Ξ := le_trans hΞnn138 (le_refl Ξ)
    have hΩnn138 : (0 : ℝ) ≤ Ω := le_trans hΩnn138 (le_refl Ω)
    have hΦnn138 : (0 : ℝ) ≤ Φ := le_trans (le_trans hΦnn (le_refl Φ)) (le_refl Φ)
    have hdenδ138 : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hdenle138 : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) ≤ Real.exp (-δ) :=
        Real.exp_le_exp.mpr (by linarith only [(le_refl δ)])
      linarith only [h1]
    have hquot138 : (Ω * Ξ) / (1 - Real.exp (-δ)) ≤
        (Ω * Ξ) / (1 - Real.exp (-δ)) := le_refl _
    have hquotnn138 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hΩnn138 hΞnn138)
        (hdenδ138.trans_le hdenle138).le
    have hΞδδ138 : Ξ / δ ≤ Ξ / δ := le_refl _
    have hBβge138 : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB138 : δ ≤ B := by
      have h1 : (1 : ℝ) * δ ≤ B := (le_div_iff₀ hδpos).mp hBβge138
      linarith only [h1]
    have hδΞ138 : δ ≤ Ξ :=
      le_trans (le_trans (le_trans (le_refl δ) hβleB138) hbankcap) (le_refl Ξ)
    have hΞδge138 : (1 : ℝ) ≤ Ξ / δ := by
      have h1 : (1 : ℝ) * δ ≤ Ξ := by linarith only [hδΞ138]
      exact (le_div_iff₀ hδpos).mpr h1
    have hquadnn138 : (0 : ℝ) ≤ (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_nonneg (by linarith only [hΞδge138])
        (by linarith only [hΞδge138])
    have hquad138 : (Ξ / δ) * (2 * (Ξ / δ) - 1) ≤
        (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_le_mul hΞδδ138 (by linarith only [hΞδδ138])
        (by linarith only [hΞδge138])
        (by linarith only [hΞδge138, hΞδδ138])
    have hCΞnn138 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ :=
      mul_nonneg hCnonneg hΞnn138
    have hfirst138 : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquot138 hCΞnn138) hmassnn
    have hpre138 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
      mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hΦnn138 hΞnn138)) hΞnn138
    have hsecond138 : (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * Ξ) * Ξ * ((Ξ / δ) * (2 * (Ξ / δ) - 1)) *
            ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) *
            ((Ω * Ξ) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hquad138 hpre138)
          hquot138 hquotnn138
          (mul_nonneg hpre138 (le_trans hquadnn138 hquad138)))
        hfactorpos.le
    linarith only [hfirst138, hsecond138, hcoeffdelta138]
  have hNnn : (0 : ℝ) ≤ 2 - 2 / (L.d.N : ℝ) := by
    by_cases hN0 : L.d.N = 0
    · rw [hN0]
      norm_num
    · have hN1 : (1 : ℝ) ≤ (L.d.N : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN0
      have h2N : 2 / (L.d.N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [hN1])]
        linarith only [hN1]
      linarith only [h2N]
  have hcoeffceil136 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) :=
    le_trans hcoeffgamma137
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_refl G.g) hNnn) hfactorpos.le)
  have hcoefffloor : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ Φ := le_trans hΦnn (le_refl Φ)
    have hΞnn : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hΞnn : (0 : ℝ) ≤ Ξ := le_trans hΞnn (le_refl Ξ)
    have hΩnn : (0 : ℝ) ≤ Ω := le_trans hΩnn (le_refl Ω)
    have hΦnn : (0 : ℝ) ≤ Φ := le_trans hPnn (le_refl Φ)
    have hdenδ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hBβge : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB : δ ≤ B := by
      have h1 : (1 : ℝ) * δ ≤ B := (le_div_iff₀ hδpos).mp hBβge
      linarith only [h1]
    have hδΞ : δ ≤ Ξ := le_trans (le_trans (le_refl δ) hβleB) hbankcap
    have hΞδge : (1 : ℝ) ≤ Ξ / δ := by
      have h1 : (1 : ℝ) * δ ≤ Ξ := by linarith only [hδΞ]
      exact (le_div_iff₀ hδpos).mpr h1
    have hΞδ : Ξ / δ ≤ Ξ / δ := le_refl _
    have hquadΞnn : (0 : ℝ) ≤ (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_nonneg (by linarith only [hΞδge]) (by linarith only [hΞδge])
    have hquadΞnn : (0 : ℝ) ≤ (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_nonneg (by linarith only [hΞδge, hΞδ])
        (by linarith only [hΞδge, hΞδ])
    have hquad : (Ξ / δ) * (2 * (Ξ / δ) - 1) ≤
        (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_le_mul hΞδ (by linarith only [hΞδ])
        (by linarith only [hΞδge]) (by linarith only [hΞδge, hΞδ])
    have hquot : (Ω * Ξ) / (1 - Real.exp (-δ)) ≤
        (Ω * Ξ) / (1 - Real.exp (-δ)) := le_refl _
    have hquotΞnn : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hΩnn hΞnn) hdenδ.le
    have hCΞnn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ :=
      mul_nonneg hCnonneg hΞnn
    have hfirst136 : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (le_refl Ξ) hCnonneg)
          hquot hquotΞnn hCΞnn) hmassnn
    have hPΞ : Φ * Ξ ≤ Φ * Ξ := mul_le_mul (le_refl Φ) (le_refl Ξ) hΞnn hΦnn
    have hpreΦnn : (0 : ℝ) ≤ 24 * (Φ * Ξ) :=
      mul_nonneg (by norm_num) (mul_nonneg hΦnn hΞnn)
    have hpre : 24 * (Φ * Ξ) * Ξ ≤ 24 * (Φ * Ξ) * Ξ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPΞ (by norm_num))
        (le_refl Ξ) hΞnn hpreΦnn
    have hpreΞnn : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
      mul_nonneg hpreΦnn hΞnn
    have hsecond136 : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul
          (mul_le_mul hpre hquad hquadΞnn hpreΞnn)
          hquot hquotΞnn (mul_nonneg hpreΞnn hquadΞnn))
        hfactorpos.le
    linarith only [hfirst136, hsecond136, hcoeffceil136]
  have hcoeffcap : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ Φ := le_trans hΦnn (le_refl Φ)
    have hΞnn : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hdenδ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hdenμ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) ≤ Real.exp (-δ) :=
        Real.exp_le_exp.mpr (by linarith only [(le_refl δ)])
      linarith only [h1]
    have hquotδ : (Ω * Ξ) / (1 - Real.exp (-δ)) ≤
        (Ω * Ξ) / (1 - Real.exp (-δ)) := le_refl _
    have hquotμnn : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hΩnn hΞnn) hdenμ.le
    have hBβge : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hΞβge : (1 : ℝ) ≤ Ξ / δ := by
      have h1 : B / δ ≤ Ξ / δ := le_refl _
      linarith only [hBβge, h1]
    have hΞδ : Ξ / δ ≤ Ξ / δ := le_refl _
    have hquadβnn : (0 : ℝ) ≤ (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_nonneg (by linarith only [hΞβge]) (by linarith only [hΞβge])
    have hquadδ : (Ξ / δ) * (2 * (Ξ / δ) - 1) ≤
        (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_le_mul hΞδ (by linarith only [hΞδ])
        (by linarith only [hΞβge]) (by linarith only [hΞβge, hΞδ])
    have hpreΞnn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ :=
      mul_nonneg hCnonneg hΞnn
    have hfirstδ : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquotδ hpreΞnn) hmassnn
    have hpre24nn : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
      mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hPnn hΞnn)) hΞnn
    have hquadδnn : (0 : ℝ) ≤ (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      le_trans hquadβnn hquadδ
    have hsecondδ : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hquadδ hpre24nn)
          hquotδ hquotμnn (mul_nonneg hpre24nn hquadδnn))
        hfactorpos.le
    linarith only [hfirstδ, hsecondδ, hcoefffloor]
  have hcoeffctrl : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * ((Ω * B) / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
        ((B / δ) * (2 * (B / δ) - 1)) * ((Ω * B) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ Φ := le_trans hΦnn (le_refl Φ)
    have hΞnn : (0 : ℝ) ≤ Ξ := le_trans hBnn hbankcap
    have hdenμ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hquotΞ : (Ω * B) / (1 - Real.exp (-δ)) ≤
        (Ω * Ξ) / (1 - Real.exp (-δ)) := le_refl _
    have hquotBnn : (0 : ℝ) ≤ (Ω * B) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hΩnn hBnn) hdenμ.le
    have hBβge : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hΞβ : B / δ ≤ Ξ / δ := le_refl _
    have hquadBnn : (0 : ℝ) ≤ (B / δ) * (2 * (B / δ) - 1) :=
      mul_nonneg (by linarith only [hBβge]) (by linarith only [hBβge])
    have hquadΞ : (B / δ) * (2 * (B / δ) - 1) ≤
        (Ξ / δ) * (2 * (Ξ / δ) - 1) :=
      mul_le_mul hΞβ (by linarith only [hΞβ])
        (by linarith only [hBβge]) (by linarith only [hBβge, hΞβ])
    have hfirstΞ : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Ω * B) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass := by
      calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            B * ((Ω * B) / (1 - Real.exp (-δ))) * L.mass
          = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Ω * B) / (1 - Real.exp (-δ))) := by ring
        _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * Ξ * L.mass) *
              ((Ω * Ξ) / (1 - Real.exp (-δ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbankcap hCnonneg) hmassnn)
              hquotΞ hquotBnn
              (mul_nonneg (mul_nonneg hCnonneg hΞnn) hmassnn)
        _ = 2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * Ξ *
              ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass := by ring
    have hstep1 : 24 * (Φ * B) ≤ 24 * (Φ * Ξ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbankcap hPnn) (by norm_num)
    have hstep2 : 24 * (Φ * B) * B ≤ 24 * (Φ * Ξ) * Ξ :=
      mul_le_mul hstep1 hbankcap hBnn
        (mul_nonneg (by norm_num) (mul_nonneg hPnn hΞnn))
    have hstep3 : 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) ≤
        24 * (Φ * Ξ) * Ξ * ((Ξ / δ) * (2 * (Ξ / δ) - 1)) :=
      mul_le_mul hstep2 hquadΞ hquadBnn
        (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg hPnn hΞnn)) hΞnn)
    have hstep4 : 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) *
          ((Ω * B) / (1 - Real.exp (-δ))) ≤
        24 * (Φ * Ξ) * Ξ * ((Ξ / δ) * (2 * (Ξ / δ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) :=
      mul_le_mul hstep3 hquotΞ hquotBnn
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg hPnn hΞnn)) hΞnn)
          (mul_nonneg (by linarith only [hBβge, hΞβ])
            (by linarith only [hBβge, hΞβ])))
    have hsecondΞ : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
          ((B / δ) * (2 * (B / δ) - 1)) * ((Ω * B) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left hstep4 hfactorpos.le
    linarith only [hfirstΞ, hsecondΞ, hcoeffcap]
  have hcoeffceil : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * ((Ω * B) / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
        ((B / δ) * (2 * (B / δ) - 1)) * ((Ω * B) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΩnn : (0 : ℝ) ≤ Ω :=
      le_trans hδpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ Φ := le_trans hΦnn (le_refl Φ)
    have hdenμ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) ≤ Real.exp (-δ) :=
        Real.exp_le_exp.mpr (by linarith only [(le_refl δ)])
      linarith only [h1]
    have hquotμ : (Ω * B) / (1 - Real.exp (-δ)) ≤
        (Ω * B) / (1 - Real.exp (-δ)) := le_refl _
    have hquotμnn : (0 : ℝ) ≤ (Ω * B) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hΩnn hBnn) hdenμ.le
    have hBβge : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hquadnn : (0 : ℝ) ≤ (B / δ) * (2 * (B / δ) - 1) :=
      mul_nonneg (by linarith only [hBβge]) (by linarith only [hBβge])
    have hfirstμ : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Ω * B) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Ω * B) / (1 - Real.exp (-δ))) * L.mass := by
      calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            B * ((Ω * B) / (1 - Real.exp (-δ))) * L.mass
          = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Ω * B) / (1 - Real.exp (-δ))) := by ring
        _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Ω * B) / (1 - Real.exp (-δ))) :=
            mul_le_mul_of_nonneg_left hquotμ
              (mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn)
        _ = 2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B *
              ((Ω * B) / (1 - Real.exp (-δ))) * L.mass := by ring
    have hstep1 : 24 * (Φ * B) ≤ 24 * (Φ * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_refl Φ) hBnn) (by norm_num)
    have hstep2 : 24 * (Φ * B) * B ≤ 24 * (Φ * B) * B :=
      mul_le_mul_of_nonneg_right hstep1 hBnn
    have hstep3 : 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) ≤
        24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) :=
      mul_le_mul_of_nonneg_right hstep2 hquadnn
    have hstep4 : 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) *
          ((Ω * B) / (1 - Real.exp (-δ))) ≤
        24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) *
          ((Ω * B) / (1 - Real.exp (-δ))) :=
      mul_le_mul hstep3 hquotμ hquotμnn
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg hPnn hBnn)) hBnn) hquadnn)
    have hsecondμ : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
          ((B / δ) * (2 * (B / δ) - 1)) * ((Ω * B) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
          ((B / δ) * (2 * (B / δ) - 1)) * ((Ω * B) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left hstep4 hfactorpos.le
    linarith only [hfirstμ, hsecondμ, hcoeffctrl]
  have hWceil : W ≤ Ω * B := by
    rw [hWdef, hBdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hbpos : (0 : ℝ) < (L.slot (i, false)).b := by
      linarith only [(L.slot (i, false)).bank, (L.slot (i, false)).clip]
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    rw [abs_mul, abs_of_pos hbpos, abs_of_pos hℓpos]
    calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
        ≤ (L.slot (i, false)).b * Ω :=
          mul_le_mul_of_nonneg_left (hceil i) hbpos.le
      _ = Ω * (L.slot (i, false)).b := by ring
  have hquotle : W / (1 - Real.exp (-δ)) ≤
      (Ω * B) / (1 - Real.exp (-δ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hWceil (inv_nonneg.mpr hdenμ.le)
  have hcoeffcond : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
        ((B / δ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    have hBβge : (1 : ℝ) ≤ B / δ :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hquadnn : (0 : ℝ) ≤ (B / δ) * (2 * (B / δ) - 1) :=
      mul_nonneg (by linarith only [hBβge]) (by linarith only [hBβge])
    have hfirst : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Ω * B) / (1 - Real.exp (-δ))) * L.mass := by
      calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            B * (W / (1 - Real.exp (-δ))) * L.mass
          = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              (W / (1 - Real.exp (-δ))) := by ring
        _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Ω * B) / (1 - Real.exp (-δ))) :=
            mul_le_mul_of_nonneg_left hquotle
              (mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn)
        _ = 2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B *
              ((Ω * B) / (1 - Real.exp (-δ))) * L.mass := by ring
    have hsecond : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
          ((B / δ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * B) * B *
          ((B / δ) * (2 * (B / δ) - 1)) * ((Ω * B) / (1 - Real.exp (-δ)))) := by
      apply mul_le_mul_of_nonneg_left _ hfactorpos.le
      calc 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) *
            (W / (1 - Real.exp (-δ)))
          = (24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1))) *
              (W / (1 - Real.exp (-δ))) := by ring
        _ ≤ (24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1))) *
              ((Ω * B) / (1 - Real.exp (-δ))) :=
            mul_le_mul_of_nonneg_left hquotle
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg hΦnn hBnn)) hBnn) hquadnn)
        _ = 24 * (Φ * B) * B * ((B / δ) * (2 * (B / δ) - 1)) *
              ((Ω * B) / (1 - Real.exp (-δ))) := by ring
    linarith only [hfirst, hsecond, hcoeffceil]
  have hcoeffcondK : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    linarith only [hterm1, hterm2floor, hcoeffcond]
  have hcovercharge : (1 + Real.exp (-L.ret.gap / 2)) * L.cover ≤
      2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
        B * K * L.mass * L.mass := by
    calc (1 + Real.exp (-L.ret.gap / 2)) * L.cover
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
            (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass) *
              (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_left hcoverB hfactorpos.le
      _ = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass)) *
            ((1 + Real.exp (-L.ret.gap / 2)) *
              (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ)) := by ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass)) *
            (K * L.mass) :=
          mul_le_mul_of_nonneg_left hchargeK
            (mul_nonneg hCnonneg (mul_nonneg hBnn hmassnn))
      _ = 2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass := by
          ring
  have hrewardcharge : (1 + Real.exp (-L.ret.gap / 2)) *
        |L.reward R χ| ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) :=
    mul_le_mul_of_nonneg_left hreward hfactorpos.le
  have hdebit : L.debit G = (2 - 2 / L.d.N) * G.g * L.mass := by
    unfold Layout.debit
    rw [hrank]
    simp

  have hnumeric : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((2 - 2 / L.d.N) * G.g * L.mass) := by
    have hcoeffmass := mul_le_mul_of_nonneg_right hcoeffcondK hmassnn
    have haggfactor : (1 + Real.exp (-L.ret.gap / 2)) *
          (∑ a, 24 * (L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
        (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass) :=
      mul_le_mul_of_nonneg_left haggcharge hfactorpos.le
    have heq1 : (2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass +
        (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)) * L.mass =
        2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass +
        (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass) := by ring
    have heq2 : ((1 + Real.exp (-L.ret.gap / 2)) *
          ((2 - 2 / L.d.N) * G.g)) * L.mass =
        (1 + Real.exp (-L.ret.gap / 2)) *
          ((2 - 2 / L.d.N) * G.g * L.mass) := by ring
    rw [heq1, heq2] at hcoeffmass
    linarith only [hcoeffmass, haggfactor]

  have hmain : L.cover + |L.reward R χ| ≤ L.debit G := by
    apply le_of_mul_le_mul_left _ hfactorpos
    calc (1 + Real.exp (-L.ret.gap / 2)) *
            (L.cover + |L.reward R χ|)
        = (1 + Real.exp (-L.ret.gap / 2)) * L.cover +
            (1 + Real.exp (-L.ret.gap / 2)) * |L.reward R χ| := by rw [mul_add]
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass) +
            (1 + Real.exp (-L.ret.gap / 2)) *
              (∑ a, 24 * (L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
                (L.slot (L.step a).high).b *
                (L.slot (L.step a).low).ℓ) :=
          by linarith only [hcovercharge, hrewardcharge]
      _ ≤ (1 + Real.exp (-L.ret.gap / 2)) *
            ((2 - 2 / L.d.N) * G.g * L.mass) := hnumeric
      _ = (1 + Real.exp (-L.ret.gap / 2)) * L.debit G := by rw [hdebit]
  have hcovernn : (0 : ℝ) ≤ L.cover := by
    rw [hcoverexact]
    have hUnn : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hAnonneg i) (Real.exp_pos _).le
    have hVnn : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hBnonneg i) (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg hcoeff hUnn) hVnn
  refine ⟨hKle2, hMle, hcardle, hTle, hinjkeep, haggcharge2, hmain, ?_, hcovernn, hWceil, hΦnn, hbound, hfloor, hratio, ⟨Φ, hΦnn, hratio, hcoeff142⟩, ⟨δ, Φ, δ, hδpos, hbound, hΦnn, hratio, hδpos, hfloor, le_refl Φ, le_refl δ, le_refl δ⟩, hbankcap, ⟨T, hT, hTreal, hTle, hinjkeep⟩, ⟨δ, hδpos, hbound, hfloor, hcoeff142, hmax148⟩, hN140, hbpos149, hgnn142⟩
  have hre : L.reward R χ ≤ |L.reward R χ| := le_abs_self _
  linarith only [hre, hcovernn, hmain]

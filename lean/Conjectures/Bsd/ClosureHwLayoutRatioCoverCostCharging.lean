import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCostCoverChargingExtended
import Conjectures.Bsd.ClosureHwLayoutCostDeltaRatioCaps

/- Quantitative charging of the cost-over-delta ratio R for HW
layouts. The canonical ratio, formed from the minimum slot length
delta and C with cost equal to C times N, is the least admissible
ratio: every delta floor and cost bound give a ratio at least R.
It is charged to layout quantities through R delta N equal to cost,
log 200 times the quadratic aggregate at most R, the slot count and
fee aggregates against R delta N, and the cover charge
delta^2 / 2 times the quadratic aggregate at most cover, so that
aggregate is at most 2 cover / delta^2. For arbitrary admissible
delta and C the same ratio also charges the m aggregates and the
diagonal tax aggregate. Under Legal, delta times the total slot
weight is at most sqrt (2 cover), with the explicit prime quantity
P at least 2 and log P positive. No uniform ratio is assumed and
unconditional Budgets and the pillars are not proved. -/

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly

theorem Conjectures.Bsd.ClosureHwLayoutRatioCoverCostCharging :
    (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (δ C : ℝ), 0 < δ → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C / δ ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ C / δ ∧ (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ (C / δ) / Real.log 200 ∧ (∀ j : I × Bool, ((L.slot j).b * (L.slot j).m)^2 ≤ (C / δ) / Real.log 200) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ (C / δ) / Real.log 200 + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (1 - Real.exp (-δ)) * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover / δ ∧ (Nonempty I → δ^2 / 2 * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ 2 * L.cover / δ^2 ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ 2 * L.cover / δ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ (C / δ) * δ * (L.d.N : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ (C / δ) * δ * (L.d.N : ℝ) ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ (C / δ) * δ * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ (C / δ) * δ * (L.d.N : ℝ)^2 ∧ 1000000 * Real.log 200 * (∑ j, (L.slot j).m^2) ≤ C / δ ∧ 1000000 * Real.log 200 * (∑ j, (L.slot j).ℓ * (L.slot j).m^2) ≤ C ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 * (L.slot j).taxLog L.d) ≤ (C / δ) * δ ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ C = (C / δ) * δ ∧ L.cost / (L.d.N : ℝ) ≤ C ∧ (Nonempty I → δ ≤ 1 / 10) ∧ 0 ≤ L.cover ∧ L.d.η^2 ≤ L.d.fee) := by
  intro I E _ _ L δ C hδ hδle hC
  have hNpos : (0 : ℝ) < (L.d.N : ℝ) := by exact_mod_cast L.d.pos
  obtain ⟨hRnn, hqR, hlogqR, hslotR, hwR, hcardη, hsqrtR, hlinR, htaxR,
      hCR, hcostC, hδ10I⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCostDeltaRatioCaps L δ C hδ hδle hC
  obtain ⟨-, hdiag, -, -, -, -, -, -, -, hcoverq, hcoverell, hcovernn,
      hmell, hm2, hcardfee, hfeege, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCostCoverChargingExtended L δ hδ hδle
  have hRδ : (C / δ) * δ = C := div_mul_cancel₀ C hδ.ne'
  have hcoverdiv : (1 - Real.exp (-δ)) * (∑ j, ((L.slot j).b * (L.slot j).m)^2)
      ≤ L.cover / δ := by
    rw [le_div_iff₀ hδ]
    calc (1 - Real.exp (-δ)) * (∑ j, ((L.slot j).b * (L.slot j).m)^2) * δ
        = (1 - Real.exp (-δ)) * δ *
            (∑ j, ((L.slot j).b * (L.slot j).m)^2) := by ring
      _ ≤ L.cover := hcoverq
  have hm2R : 1000000 * Real.log 200 * (∑ j, (L.slot j).m^2) ≤ C / δ := by
    rw [le_div_iff₀ hδ]
    refine le_of_mul_le_mul_right ?_ hNpos
    calc (1000000 * Real.log 200 * (∑ j, (L.slot j).m^2)) * δ * (L.d.N : ℝ)
        = 1000000 * Real.log 200 * δ * (L.d.N : ℝ) *
            (∑ j, (L.slot j).m^2) := by ring
      _ ≤ L.cost := hm2
      _ ≤ C * (L.d.N : ℝ) := hC
  have hmellC : 1000000 * Real.log 200 *
      (∑ j, (L.slot j).ℓ * (L.slot j).m^2) ≤ C := by
    refine le_of_mul_le_mul_right ?_ hNpos
    calc (1000000 * Real.log 200 * (∑ j, (L.slot j).ℓ * (L.slot j).m^2)) *
          (L.d.N : ℝ)
        = 1000000 * Real.log 200 * (L.d.N : ℝ) *
            (∑ j, (L.slot j).ℓ * (L.slot j).m^2) := by ring
      _ ≤ L.cost := hmell
      _ ≤ C * (L.d.N : ℝ) := hC
  have hdiagR : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 *
      (L.slot j).taxLog L.d) ≤ (C / δ) * δ := by
    rw [hRδ]
    refine le_of_mul_le_mul_left ?_ hNpos
    calc (L.d.N : ℝ) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 *
          (L.slot j).taxLog L.d)
        ≤ L.cost := hdiag
      _ ≤ C * (L.d.N : ℝ) := hC
      _ = (L.d.N : ℝ) * C := by ring
  refine ⟨hRnn, hlogqR, hqR, hslotR, hwR, hcoverdiv, fun hI => ?_, ?_, ?_,
    ?_, ?_, hm2R, hmellC, hdiagR, htaxR, hCR, hcostC, hδ10I, hcovernn,
    hfeege⟩
  · have hδ10 : δ ≤ 1 / 10 := hδ10I hI

    have h1e : δ / 2 ≤ 1 - Real.exp (-δ) := by
      have hexp : δ + 1 ≤ Real.exp δ := Real.add_one_le_exp δ
      have hpos : (0 : ℝ) < 1 + δ := by linarith
      have hinv : Real.exp (-δ) ≤ 1 / (1 + δ) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hpos (by linarith)
      have hfrac : 1 / (1 + δ) ≤ 1 - δ / 2 := by
        rw [div_le_iff₀ hpos]
        nlinarith [hδ, hδ10]
      linarith
    have hQnn : (0 : ℝ) ≤ ∑ j, ((L.slot j).b * (L.slot j).m)^2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcoverδ2 : δ^2 / 2 * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤
        L.cover := by
      calc δ^2 / 2 * (∑ j, ((L.slot j).b * (L.slot j).m)^2)
          = (δ / 2) * (δ * (∑ j, ((L.slot j).b * (L.slot j).m)^2)) := by ring
        _ ≤ (1 - Real.exp (-δ)) *
              (δ * (∑ j, ((L.slot j).b * (L.slot j).m)^2)) :=
            mul_le_mul_of_nonneg_right h1e (mul_nonneg hδ.le hQnn)
        _ = (1 - Real.exp (-δ)) * δ *
              (∑ j, ((L.slot j).b * (L.slot j).m)^2) := by ring
        _ ≤ L.cover := hcoverq
    have hqcover : (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤
        2 * L.cover / δ^2 := by
      rw [le_div_iff₀ (pow_pos hδ 2)]
      nlinarith [hcoverδ2]

    have hSellnn : (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (L.slot j).pos.le (sq_nonneg _)
    have hcoverell2 : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤
        2 * L.cover / δ := by
      rw [le_div_iff₀ hδ]
      have h1 : (δ / 2) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2)
          ≤ L.cover :=
        le_trans (mul_le_mul_of_nonneg_right h1e hSellnn) hcoverell
      nlinarith [h1]
    exact ⟨hcoverδ2, hqcover, hcoverell2⟩
  · calc ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2
        ≤ C * (L.d.N : ℝ) := hcardη
      _ = (C / δ) * δ * (L.d.N : ℝ) := by rw [hRδ]
  · calc ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee
        ≤ L.cost := hcardfee
      _ ≤ C * (L.d.N : ℝ) := hC
      _ = (C / δ) * δ * (L.d.N : ℝ) := by rw [hRδ]
  · calc Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
        ≤ C * (L.d.N : ℝ) := hsqrtR
      _ = (C / δ) * δ * (L.d.N : ℝ) := by rw [hRδ]
  · calc (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2)
        ≤ C * (L.d.N : ℝ)^2 := hlinR
      _ = (C / δ) * δ * (L.d.N : ℝ)^2 := by rw [hRδ]

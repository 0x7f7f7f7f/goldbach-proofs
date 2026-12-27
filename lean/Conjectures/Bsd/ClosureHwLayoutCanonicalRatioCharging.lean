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

theorem Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging :
    (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∃ δ C R : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (Nonempty I → ∃ j : I × Bool, δ = (L.slot j).ℓ) ∧ L.cost = C * (L.d.N : ℝ) ∧ 0 ≤ C ∧ R = C / δ ∧ R * δ = C ∧ R * δ * (L.d.N : ℝ) = L.cost ∧ 0 ≤ R ∧ (Nonempty I → 0 < R) ∧ 10 * C ≤ R ∧ C ≤ R / 10 ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ R ∧ (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ R / Real.log 200 ∧ (∀ j : I × Bool, ((L.slot j).b * (L.slot j).m)^2 ≤ R / Real.log 200) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ R / Real.log 200 + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ R * δ * (L.d.N : ℝ) ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ R * δ * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ R * δ * (L.d.N : ℝ)^2 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ (1 - Real.exp (-δ)) * δ * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ δ^2 / 2 * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ 2 * L.cover / δ^2 ∧ 0 ≤ L.cover ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ R * δ * (L.d.N : ℝ) ∧ L.d.η^2 ≤ L.d.fee ∧ (∀ δ' C' : ℝ, 0 < δ' → (∀ j : I × Bool, δ' ≤ (L.slot j).ℓ) → L.cost ≤ C' * (L.d.N : ℝ) → R ≤ C' / δ')) := by
  intro I E _ _ L

  obtain ⟨δ, hδ, hδ10, hδle, hattain⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧
        (Nonempty I → ∃ j : I × Bool, δ = (L.slot j).ℓ) := by
    by_cases hI : Nonempty I
    · obtain ⟨i⟩ := hI
      obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ
        (fun j : I × Bool => (L.slot j).ℓ) ⟨(i, false), Finset.mem_univ _⟩
      exact ⟨(L.slot j0).ℓ, (L.slot j0).pos, (L.slot j0).short,
        fun j => hj0 j (Finset.mem_univ j), fun _ => ⟨j0, rfl⟩⟩
    · exact ⟨1 / 10, by norm_num, le_refl _,
        fun j => absurd ⟨j.1⟩ hI, fun h => absurd h hI⟩
  have hNpos : (0 : ℝ) < (L.d.N : ℝ) := by exact_mod_cast L.d.pos
  set C : ℝ := L.cost / (L.d.N : ℝ) with hCdef
  set R : ℝ := C / δ with hRdef
  have hcostC : L.cost = C * (L.d.N : ℝ) := by
    rw [hCdef]; exact (div_mul_cancel₀ _ hNpos.ne').symm
  have hCle : L.cost ≤ C * (L.d.N : ℝ) := le_of_eq hcostC
  obtain ⟨hRnn, hqR, hlogqR, hslotR, hwR, hcardη, hsqrtR, hlinR, htaxR,
      hCR, -, -⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCostDeltaRatioCaps L δ C hδ hδle hCle
  obtain ⟨hcostnn, -, -, -, -, -, -, -, -, hcoverq, hcoverell, hcovernn,
      -, -, hcardfee, hfeege, -, hcostpos, -⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCostCoverChargingExtended L δ hδ hδle
  have hCnn : 0 ≤ C := div_nonneg hcostnn hNpos.le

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

  have hRδ : R * δ = C := div_mul_cancel₀ C hδ.ne'
  have hRδN : R * δ * (L.d.N : ℝ) = L.cost := by rw [hRδ]; exact hcostC.symm
  refine ⟨δ, C, R, hδ, hδ10, hδle, hattain, hcostC, hCnn, rfl, hRδ, hRδN,
    hRnn, fun hI => ?_, ?_, ?_, hlogqR, hqR, hslotR, hwR, ?_, ?_, ?_,
    htaxR, hcoverq, hcoverδ2, hqcover, hcovernn, ?_, hfeege, ?_⟩
  · exact div_pos (div_pos (hcostpos hI) hNpos) hδ
  · have h := mul_le_mul_of_nonneg_left hδ10 hRnn
    rw [hRδ] at h; linarith
  · have h := mul_le_mul_of_nonneg_left hδ10 hRnn
    rw [hRδ] at h; linarith
  · calc ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2
        ≤ C * (L.d.N : ℝ) := hcardη
      _ = R * δ * (L.d.N : ℝ) := by rw [hRδ]
  · calc Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
        ≤ C * (L.d.N : ℝ) := hsqrtR
      _ = R * δ * (L.d.N : ℝ) := by rw [hRδ]
  · calc (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2)
        ≤ C * (L.d.N : ℝ)^2 := hlinR
      _ = R * δ * (L.d.N : ℝ)^2 := by rw [hRδ]
  · calc ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee
        ≤ L.cost := hcardfee
      _ = R * δ * (L.d.N : ℝ) := hRδN.symm
  · intro δ' C' hδ' hδ'le hC'
    by_cases hI : Nonempty I
    · obtain ⟨j0, hj0⟩ := hattain hI
      have hδ'δ : δ' ≤ δ := by rw [hj0]; exact hδ'le j0
      have hCC' : C ≤ C' := by
        have h : C * (L.d.N : ℝ) ≤ C' * (L.d.N : ℝ) := by
          rw [← hcostC]; exact hC'
        exact le_of_mul_le_mul_right h hNpos
      show C / δ ≤ C' / δ'
      rw [div_le_div_iff₀ hδ hδ']
      exact mul_le_mul hCC' hδ'δ hδ'.le (le_trans hCnn hCC')
    · have hcost0 : L.cost = 0 := by
        have h1 : L.cost = ∑ j, ((L.d.N : ℝ) * (L.slot j).diag L.d +
            (L.slot j).lin L.d + L.d.fee) := rfl
        rw [h1]
        apply Finset.sum_eq_zero
        intro j _
        exact absurd ⟨j.1⟩ hI
      have hR0 : R = 0 := by
        rw [hRdef, hCdef, hcost0]
        simp
      rw [hR0]
      apply div_nonneg _ hδ'.le
      have h : (0 : ℝ) ≤ C' * (L.d.N : ℝ) := by rw [← hcost0]; exact hC'
      have h2 : (0 : ℝ) * (L.d.N : ℝ) ≤ C' * (L.d.N : ℝ) := by
        simpa using h
      exact le_of_mul_le_mul_right h2 hNpos

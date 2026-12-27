import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps

theorem Conjectures.Bsd.ClosureHwLayoutCostDeltaRatioCaps : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (δ C : ℝ), 0 < δ → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C / δ ∧ (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ (C / δ) / Real.log 200 ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ C / δ ∧ (∀ j : I × Bool, ((L.slot j).b * (L.slot j).m)^2 ≤ (C / δ) / Real.log 200) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ (C / δ) / Real.log 200 + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ C * (L.d.N : ℝ) ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ C * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ C * (L.d.N : ℝ)^2 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ C = (C / δ) * δ ∧ L.cost / (L.d.N : ℝ) ≤ C ∧ (Nonempty I → δ ≤ 1 / 10))) := by
  intro I E _ _ L δ C hd h hc
  obtain ⟨ha,hb,hc1,hc2,hc3,hc4,ht,h0⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps L δ C hd h hc
  have hn : 0 < (L.d.N : ℝ) := zero_lt_one.trans_le L.d.casts
  have hl : 0 < Real.log 200 := Real.log_pos (by norm_num)
  have he : C / (Real.log 200 * δ) = C / δ / Real.log 200 := by
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rw [he] at ha hb hc1
  refine ⟨div_nonneg h0 hd.le,ha,?_,hb,hc1,(le_div_iff₀ (pow_pos L.d.jitter 2)).mp hc2,
    hc3,hc4,ht,(div_mul_cancel₀ _ hd.ne').symm,(div_le_iff₀ hn).mpr hc,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hl).mp ha
  · rintro ⟨i⟩
    exact (h (i,false)).trans (L.slot (i,false)).short

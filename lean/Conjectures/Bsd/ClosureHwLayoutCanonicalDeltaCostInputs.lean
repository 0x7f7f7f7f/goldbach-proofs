import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCostCoverChargingExtended
import Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps


theorem Conjectures.Bsd.ClosureHwLayoutCanonicalDeltaCostInputs : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (Nonempty I → ∃ j : I × Bool, δ = (L.slot j).ℓ) ∧ L.cost = C * (L.d.N : ℝ) ∧ 0 ≤ C ∧ (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ C / (Real.log 200 * δ) ∧ (∀ j : I × Bool, ((L.slot j).b * (L.slot j).m)^2 ≤ C / (Real.log 200 * δ)) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ C / (Real.log 200 * δ) + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ C * (L.d.N : ℝ) / L.d.η^2 ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ C * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ C * (L.d.N : ℝ)^2 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ (1 - Real.exp (-δ)) * δ * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ (1 - Real.exp (-δ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ 0 ≤ L.cover ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ L.d.η^2 ≤ L.d.fee)) := by
  classical
  intro I E _ _ L
  have ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧ (∀ j, δ ≤ (L.slot j).ℓ) ∧
      (Nonempty I → ∃ j, δ = (L.slot j).ℓ) := by
    by_cases h : Nonempty I
    · obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (I × Bool))
        (fun j => (L.slot j).ℓ) ⟨(Classical.choice h, true), Finset.mem_univ _⟩
      exact ⟨_, (L.slot j).pos, (L.slot j).short, fun i => hj i (Finset.mem_univ _),
        fun _ => ⟨j,rfl⟩⟩
    · exact ⟨1/10, by norm_num, le_rfl, fun i => (h ⟨i.1⟩).elim, fun hi => (h hi).elim⟩
  obtain ⟨δ,hδ,hu,hj,he⟩ := ex
  let C := L.cost / L.d.N
  have hN : 0 < (L.d.N : ℝ) := lt_of_lt_of_le zero_lt_one L.d.casts
  have hc : L.cost = C * L.d.N := (div_mul_cancel₀ L.cost hN.ne').symm
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps L δ C hδ hj hc.le
  obtain ⟨_,_,_,_,_,_,_,_,_,i,j,k,_,_,l,m,_⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCostCoverChargingExtended L δ hδ hj
  exact ⟨δ,C,hδ,hu,hj,he,hc,h,a,b,c,d,e,f,g,i,j,k,l,m⟩

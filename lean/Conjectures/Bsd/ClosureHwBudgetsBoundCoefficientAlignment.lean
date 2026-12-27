import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLegalRatioBudgetsAssembly
import Conjectures.Bsd.ClosureHwBudgetsNecessaryK


set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ClosureHwBudgetsBoundCoefficientAlignment : ((∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℝ), OAI.NumberTheory.RankCircuits.Assembly.Budgets S θ χ r → ∀ G : OAI.NumberTheory.RankCircuits.Assembly.Gear r, ∃ (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (K : ℝ), 1 ≤ K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R χ K ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (L.d.rank = true → χ = Conjectures.Bsd.SeedTests.Window.clear) → Nonempty I → ∃ δ C Rr P Kb : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ L.cost = C * (L.d.N : ℝ) ∧ Rr = C / δ ∧ Rr * δ * (L.d.N : ℝ) = L.cost ∧ 0 < Rr ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ 2 ≤ P ∧ 0 < Real.log P ∧ Kb = Real.sqrt (Rr / Real.log 200) ∧ 0 ≤ Kb ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ Kb) ∧ 0 < L.cover ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ Rr ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) / Real.sqrt L.cover ≤ Real.sqrt 2 * Kb ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ ∧ L.Bound G R χ K ∧ L.Bound G R Conjectures.Bsd.SeedTests.Window.clear K ∧ (∀ K' : ℝ, K ≤ K' → L.Bound G R χ K') ∧ L.reward R χ - L.cover - G.charge * (1 + 30 / (L.d.N : ℝ)) + L.debit G ≤ K * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ∧ ∃ Kbig : ℝ, K ≤ Kbig ∧ Kb ≤ Kbig ∧ L.Bound G R χ Kbig)) := by
  intro S θ χ r h G
  obtain ⟨R,K,hK,hc,ht,hall⟩ := Conjectures.Bsd.ClosureHwBudgetsNecessaryK S θ χ r h G
  refine ⟨R,K,hK,hc,ht,?_⟩
  intro I E _ _ L hL hχ hI
  obtain ⟨hb,hbc,hn,_,_,_,hm⟩ := hall L hL hχ
  obtain ⟨δ,C,U,P,B,h0,h1,_,_,h4,_,h6,_,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
    _,_,_,h21,_,_,_,_,h26,_⟩ := Conjectures.Bsd.ClosureHwLegalRatioBudgetsAssembly L hL hI
  exact ⟨δ,C,U,P,B,h0,h1,h4,h6,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h21,h26,
    hb,hbc,hm,hn,max K B,le_max_left _ _,le_max_right _ _,hm _ (le_max_left _ _)⟩

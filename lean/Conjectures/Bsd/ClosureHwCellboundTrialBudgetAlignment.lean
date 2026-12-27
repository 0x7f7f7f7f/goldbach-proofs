import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwCellMonoApi
import Conjectures.Bsd.ClosureHwLegalBudgetShapeRatioCover


set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ClosureHwCellboundTrialBudgetAlignment : ((∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (spin : Bool) (Ppal : Conjectures.Bsd.SeedTests.Window.Palette) (X U Dd c ζ : ℝ), Conjectures.Bsd.SeedTests.Window.CellBound S θ χ spin Ppal X U Dd c ζ → ∀ U' D' c' : ℝ, U' ≤ U → Dd ≤ D' → c' ≤ c → Conjectures.Bsd.SeedTests.Window.CellBound S θ χ spin Ppal X U' D' c' ζ ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Nonempty I → ∃ δ C Rr P Kb cc : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ L.cost = C * (L.d.N : ℝ) ∧ Rr = C / δ ∧ Rr * δ * (L.d.N : ℝ) = L.cost ∧ 0 < Rr ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ 2 ≤ P ∧ 0 < Real.log P ∧ cc = δ * (Rr * (Real.log (200 * (L.d.N : ℝ)) / Real.log 200) + Real.log 200 * (2 * L.cover) / (2 * Real.log P)^2) ∧ 0 ≤ cc ∧ Rr ≤ cc / δ ∧ Kb = Real.sqrt (Rr / Real.log 200) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ Kb) ∧ 0 < L.cover ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * Real.sqrt (cc / (δ * Real.log 200)) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ cc / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ Real.sqrt (cc / (δ * Real.log (200 * (L.d.N : ℝ)))) ∧ (L.slot j).m ≤ Real.sqrt (cc / (δ * Real.log (200 * (L.d.N : ℝ)))) / 1000))) := by
  intro S θ χ spin p X U D c ζ h U' D' c' hu hd hc
  refine ⟨Conjectures.Bsd.ClosureHwCellMonoApi.1 S θ χ spin p X U U' D D' c c' ζ hu hd hc h, ?_⟩
  intro I E _ _ L hL hI
  obtain ⟨δ,C,R,P,K,b,h0,h1,_,_,h4,_,h6,_,h8,h9,h10,h11,h12,h13,h14,h15,h16,_,h18,h19,
    _,_,_,_,h24,h25,h26,_,h28⟩ := Conjectures.Bsd.ClosureHwLegalBudgetShapeRatioCover L hL hI
  exact ⟨δ,C,R,P,K,b,h0,h1,h4,h6,h8,h9,h10,h11,h12,h13,h14,h15,h16,h18,h19,h24,h25,h26,h28⟩

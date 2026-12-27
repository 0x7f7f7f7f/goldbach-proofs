import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwBudgetsSourceApi
import Conjectures.Bsd.ClosureHwBudgetsNecessaryK
import Conjectures.Bsd.ClosureHwLegalProviderRatioCoverPackage


set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ClosureHwProviderPillarBudgetAlignment : ((∀ (e : Conjectures.Bsd.SeedEc.Env) (T : Set Nat.Primes), (e.bad : Set Nat.Primes)ᶜ ⊆ T → OAI.NumberTheory.RankCircuits.Assembly.Budgets T e.θ e.flip (e.r : ℝ) → ((∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0) ∧ (e.Untwisted → ∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r) ∧ ∀ (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T' : Set Nat.Primes, T'ᶜ.Finite → ∃ S ⊆ T', Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r) ∧ ∀ G : OAI.NumberTheory.RankCircuits.Assembly.Gear (e.r : ℝ), ∃ (R : Conjectures.Bsd.SeedTests.Window.Tracks T e.θ) (K : ℝ), 1 ≤ K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R e.flip K ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal T → (L.d.rank = true → e.flip = Conjectures.Bsd.SeedTests.Window.clear) → Nonempty I → ∃ δ C Rr P Kb : ℝ, 0 < δ ∧ L.cost = C * (L.d.N : ℝ) ∧ Rr = C / δ ∧ Rr * δ * (L.d.N : ℝ) = L.cost ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ 2 ≤ P ∧ Kb = Real.sqrt (Rr / Real.log 200) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ Kb) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ a : E, ((L.step a).q.1.val : ℝ) ≤ P) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ P / 2 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * Kb) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ C ∧ 1000000 * Real.log 200 * (∑ j, (L.slot j).m^2) ≤ Rr ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ Rr * δ * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / δ ∧ L.Bound G R e.flip K ∧ L.Bound G R Conjectures.Bsd.SeedTests.Window.clear K ∧ (∀ K' : ℝ, K ≤ K' → L.Bound G R e.flip K'))) := by
  intro e T ht h
  refine ⟨Conjectures.Bsd.ClosureHwBudgetsSourceApi.2.2.1 e T ht h, ?_⟩
  intro G
  obtain ⟨R,K,hK,hc,hf,hall⟩ := Conjectures.Bsd.ClosureHwBudgetsNecessaryK T e.θ e.flip (e.r : ℝ) h G
  refine ⟨R,K,hK,hc,hf,?_⟩
  intro I E _ _ L hL hχ hI
  obtain ⟨hb,hbc,_,_,_,_,hm⟩ := hall L hL hχ
  obtain ⟨δ,C,U,P,B,h0,_,_,_,h4,_,h6,_,h8,_,h10,h11,_,h13,_,h15,_,h17,h18,_,h20,h21,_,h23,h24,_,_,h27,_,_,_,h31,_,_,_,h35,_⟩ :=
    Conjectures.Bsd.ClosureHwLegalProviderRatioCoverPackage L hL hI
  exact ⟨δ,C,U,P,B,h0,h4,h6,h8,h10,h11,h13,h15,h17,h18,h20,h21,h23,h24,h27,h31,h35,hb,hbc,hm⟩

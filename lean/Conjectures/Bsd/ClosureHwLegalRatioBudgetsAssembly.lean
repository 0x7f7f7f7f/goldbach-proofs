import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging
import Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly
import Conjectures.Bsd.ClosureHwEpsCoverRatio

theorem Conjectures.Bsd.ClosureHwLegalRatioBudgetsAssembly : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Nonempty I → ∃ δ C R P K : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ L.cost = C * (L.d.N : ℝ) ∧ 0 ≤ C ∧ R = C / δ ∧ R * δ = C ∧ R * δ * (L.d.N : ℝ) = L.cost ∧ 0 < R ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ 2 ≤ P ∧ 0 < Real.log P ∧ K = Real.sqrt (R / Real.log 200) ∧ 0 ≤ K ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ 0 < L.cover ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ R ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 2 * L.cover / δ^2 ∧ δ * (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / δ ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K^2 ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ ∧ δ * (∑ j, (L.slot j).b * (L.slot j).m)^2 ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ∧ (∀ t : ℝ, 0 < t → (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / δ) * Real.sqrt (2 * L.cover))) + Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2)) / t) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ L.cost / (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)^2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ∧ δ * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2))) := by
  intro I E _ _ S L hL hI
  obtain ⟨δ,C,R,hd,hs,h,_,hc,hc0,he,hm,hn,_,hp,_,_,hr,_,hb,_,_,_,_,_,_,_,hq,_⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging L
  let P : ℝ := (L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2
  have hP : 2 ≤ P := le_add_of_nonneg_left (by positivity)
  let K := Real.sqrt (R / Real.log 200)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hj (j : I × Bool) : (L.slot j).b * (L.slot j).m ≤ K :=
    Real.le_sqrt_of_sq_le (hb j)
  have hf (i : I) := h (i,false)
  have hw := (Conjectures.Bsd.ClosureHwEpsCoverRatio L hL δ hd hf).1
  have hv : 0 < L.cover := by
    have hpos : 0 < ∑ j, (L.slot j).b * (L.slot j).m := by
      apply Finset.sum_pos
      · exact fun j _ => mul_pos (zero_lt_one.trans_le (L.slot j).bank_one) (L.slot j).weight
      · exact ⟨(Classical.choice hI,false),Finset.mem_univ _⟩
    have ht := Real.sqrt_pos.mp ((mul_pos hd hpos).trans_le hw)
    linarith only [ht]
  refine ⟨δ,C,R,P,K,hd,hs,h,hf,hc,hc0,he,hm,hn,hp hI,rfl,hP,Real.log_pos (by linarith only [hP]),
    rfl,hk,hj,hv,hr,hq,hw,?_,Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly L hL K δ hk hj hd hf hv⟩
  rw [mul_comm] at hw
  exact (le_div_iff₀ hd).mpr hw

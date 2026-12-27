import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureHwBlemishExactCostCover


open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwWeightStepSplitReward : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color) (T : Finset Conjectures.Bsd.SeedTests.Window.PPIdx), T ⊆ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset → (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset \ T, Conjectures.Bsd.SeedTests.Window.weight q) ∧ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) ∧ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset \ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) ∧ L.reward R χ ≤ ((∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset \ T, Conjectures.Bsd.SeedTests.Window.weight q)) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost ∧ L.reward R χ ≤ 4 * ((∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset \ T, Conjectures.Bsd.SeedTests.Window.weight q)) * L.cost) := by
  intro S θ
  obtain ⟨R,hR,hr⟩ := Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.1 S θ
  refine ⟨R,hR,?_⟩
  intro I E _ _ L hL χ T hT
  let U := (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset
  have he : (∑ q ∈ U, weight q) = (∑ q ∈ T, weight q) + ∑ q ∈ U \ T, weight q := by
    rw [add_comm, Finset.sum_sdiff hT]
  have hn (A : Finset PPIdx) : 0 ≤ ∑ q ∈ A, weight q :=
    Finset.sum_nonneg fun q _ => (weight_pos q).le
  have hb := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2 L).2.1
  have ha := hr L hL χ
  refine ⟨he,?_,?_,?_,hb,?_⟩
  · rw [he]
    exact le_add_of_nonneg_right (hn _)
  · rw [he]
    exact le_add_of_nonneg_left (hn _)
  · rw [← he]
    exact ha
  · rw [← he]
    refine ha.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb
      (by norm_num : (0:ℝ) ≤ 16)) (hn U)).trans ?_)
    exact le_of_eq (by ring)

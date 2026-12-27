import Mathlib
import Conjectures.TriangleLogSaving.Pf06Wide.Part38
import Conjectures.TriangleLogSaving.Pf06Wide.Part33

open GoldbachResearchWide.PF06 GoldbachResearchWide.PF06.Strata GoldbachResearchWide.PF06.Balance
open Real Filter Finset
open scoped Classical
noncomputable section

private theorem middle_eq (X : ℕ) : ⌊3 * (X:ℝ) / 2⌋₊ = Broad.middle X := by
  unfold Broad.middle Broad.span
  congr 1
  ring

theorem Conjectures.TriangleLogSaving.Pf06Wide : (by
  classical
  exact
    ∀ a ε : ℝ, 0 < a → 0 < ε →
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let L := Real.log X
    let P := (Finset.Ioc X (2*X)).filter Nat.Prime
    let n := P.card
    let m := ⌊(n:ℝ) / L⌋₊
    let A := P.powersetCard m
    let K := fun t : ℝ => ⌊(Real.log n + t * Real.log L) / Real.log 2⌋₊
    let mid := ⌊3 * (X:ℝ) / 2⌋₊
    let count := fun (R : Finset ℕ) (z : ℕ) => ((R.filter fun q => q ≤ z).card : ℝ)
    let u := Nat.nth Nat.Prime
    let bit := fun q j : ℕ => if jacobiSym (u j : ℤ) q = -1 then (1:ℕ) else 0
    let read := fun (R V : Finset ℕ) => ∑ q ∈ R,
      if (∑ j ∈ V, bit q j) % 2 = 0 then (1:ℤ) else -1
    let agree := fun (R S : Finset ℕ) (k : ℕ) =>
      ∀ V ∈ (Finset.range k).powerset, read R V = read S V
    1 ≤ m ∧
      (∀ k : ℕ, k ≤ K (-1-a) →
        ∃ R ∈ A, ∃ S ∈ A, agree R S k ∧ |count R mid - count S mid| = m) ∧
      (∀ k : ℕ, 7 * L^2 ≤ 100 * (k:ℝ) * Real.log L →
        ∀ R ∈ A, ∀ S ∈ A, agree R S k →
          ∀ z ∈ Finset.Icc X (2*X), |count R z - count S z| < ε * m)) := by
  intro a ε ha he
  have hk : exp (-2)/2 < 7/100 := by
    have v := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 9
    norm_num [sum_range_succ,Nat.factorial] at v
    rw [exp_neg,div_lt_iff₀ (by norm_num : (0:ℝ) < 2),inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Broad.fixed_lower ha).and (Strata.optimal_upper hk he))
  refine ⟨max 16 M,le_max_left _ _,fun X hX => ?_⟩
  obtain ⟨l,h,u⟩ := hM X ((le_max_right _ _).trans hX)
  refine ⟨h,?_,?_⟩
  · intro k p
    rw [middle_eq]
    exact (l k p).2.2.2
  · intro k p
    apply u k
    change 7 * (log X)^2 ≤ 100 * (k:ℝ) * log (log X) at p
    linarith

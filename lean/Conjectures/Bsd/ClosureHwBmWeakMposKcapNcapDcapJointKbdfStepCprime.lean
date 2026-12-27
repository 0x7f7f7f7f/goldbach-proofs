import Mathlib
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwEllSeparationSource
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwCTaxlogSource
import Conjectures.Bsd.ClosureHwKElimAssembly

/- Weak bm m positive floor denominator derived uniform delta k cap derived uniform eta floor joint N cap and denominator cap triple uniform tax cap and tax cap, joint P cap tax cap and joint K B cap delta floor uniform assembly coefficient step cover, P cap conjunct trimmed as implied by the joint conjunct C prime. With zero slots allowed the positive minimum gives mu covering exactly the positive slots; every slot m positive gives a derived nu and the substitute b cap root over nu including zero slots, for any cap K0 on k, any denominator D at least one bounded by a cap D0 such that every slot ell is a natural multiple of the inverse of D, any cap N0 on N and any cap P0 at least P, the derived eta0 as the inverse of twice K0 lies below eta and the derived delta as the inverse of D is positive, below every ell, and distinct ell values are delta separated giving the distinct length count, where eta0 depends only on K0 and delta only on D, step cover gives finiteness and the explicit prime cap, taxLog is at most the log of twice N over eta0 delta and also at most the uniform cap log of four K0 N0 over delta and at most the triple uniform cap log of four K0 N0 D0 which depends only on K0, N0 and D0 with no dependence on the real N, D or delta and is nonnegative, moreover the inverse of D0 is at most delta and the distinct length count is at most D0 over ten plus one, and the former tax cap enters the explicit C prime. For any cap P0 at least P, log P is at most log P0 with log P0 nonnegative, the assembly coefficient twice log P over delta is at most twice log P0 over delta, the slot count and the bm sum and the C prime bound all hold with P replaced by P0 in that coefficient, so those bounds depend on P only through the shared cap P0. For any tax cap T0 at least the tax log cap, T0 is nonnegative, the bracket is monotone in the tax cap, and the C prime bound holds with the bracket at T0 under both the P and the P0 coefficients, so those bounds depend on the tax cap only through the shared cap T0. For any positive floor delta0 at most delta, the assembly coefficients at P and at P0 are at most those with delta replaced by delta0, the C prime bound holds with the P0 coefficient at delta0, and the slot count is at most the P coefficient at delta0, so those bounds depend on delta only through the shared floor delta0. Jointly for any cap P1 at least P and any tax cap T1 at least the tax log cap, log P is at most log P1, the slot count and the bm sum hold with the P1 coefficient, and the C prime bound holds with the P1 coefficient and the bracket at T1, so those bounds depend on P and on the tax cap only through the shared caps P1 and T1. The P cap conjunct is omitted as implied by this joint conjunct at P1 equal to P0. Jointly, for any caps K1 at least K and B1 at least B and any positive floor delta0 at most delta, the C prime bound holds with the P0 coefficient at delta0 and the bracket at K1 and B1 at once, so that bound depends on K, B and delta jointly only through the shared caps K1, B1 and floor delta0, apart from delta inside the bracket logarithm. Assembly is in step count form. Nu depends on the layout and no k cap, denominator quantization, N cap, denominator cap, P cap, tax cap, delta floor, step cover or uniform bounds in real layouts is proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwBmWeakMposKcapNcapDcapJointKbdfStepCprime :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 ≤ (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, 0 < (L.slot j).m) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m = 0 ∨ μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∃ ν : ℝ, 0 < ν ∧ (∀ j : I × Bool, ν ≤ (L.slot j).m) ∧ ∀ K0 : ℝ, ∀ D D0 : ℕ, ∀ N0 P0 : ℝ, 0 < K0 → (k : ℝ) ≤ K0 → 1 ≤ D → D ≤ D0 → (L.d.N : ℝ) ≤ N0 → P ≤ P0 → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * (1 / (D : ℝ))) → ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ L.d.η ∧ η0 = 1 / (2 * K0) ∧ ∃ δ : ℝ, 0 < δ ∧ δ = 1 / (D : ℝ) ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (η0 * δ))) ∧ 0 ≤ Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * N0 / δ)) ∧ 0 ≤ Real.log (4 * K0 * N0 / δ) ∧ 1 / (D0 : ℝ) ≤ δ ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ (D0 : ℝ) / 10 + 1 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * N0 * (D0 : ℝ))) ∧ 0 ≤ Real.log (4 * K0 * N0 * (D0 : ℝ)) ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∀ j : I × Bool, (L.slot j).b ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / ν) ∧ (∀ T0 : ℝ, Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T0 → 0 ≤ T0 ∧ (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∀ P1 T1:ℝ, P ≤ P1 → Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T1 → Real.log P ≤ Real.log P1 ∧ 0 ≤ Real.log P1 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P1) / δ ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P1) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P1) / δ) * (K ^ 2 * T1 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∀ K1 B1 δ0:ℝ, K ≤ K1 → B ≤ B1 → 0 < δ0 → δ0 ≤ δ → (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ0) * (K1 ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K1 * (B1 / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ)) := by
  intro I E _ _ S L hL hnn hcover hslot hmpos
  classical
  obtain ⟨P, hP2, hPeq, hretP, hcapP, hS, hncard,
    hstepfun⟩ :=
    Conjectures.Bsd.ClosureHwPStepCoverAssembly L hL
      hcover
  obtain ⟨ksep, -, -, hsep_fun⟩ :=
    Conjectures.Bsd.ClosureHwEllSeparationSource L hL
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨-, -, -, hcfun⟩ :=
    Conjectures.Bsd.ClosureHwCTaxlogSource L hL
  obtain ⟨-, -, -, -, hkfun⟩ :=
    Conjectures.Bsd.ClosureHwKElimAssembly L hL
  obtain ⟨j0, hj0⟩ := hslot
  set A : Finset ℝ :=
    (Finset.univ.filter
      (fun j : I × Bool =>
        0 < (L.slot j).b * (L.slot j).m)).image
      (fun j : I × Bool => (L.slot j).b * (L.slot j).m)
    with hAdef
  have hAne : A.Nonempty := by
    refine ⟨(L.slot j0).b * (L.slot j0).m, ?_⟩
    rw [hAdef]
    exact Finset.mem_image.mpr ⟨j0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩,
      rfl⟩
  set μ : ℝ := A.min' hAne with hμdef
  have hμmem : μ ∈ A := Finset.min'_mem A hAne
  have hμ : 0 < μ := by
    rw [hAdef] at hμmem
    obtain ⟨j1, hj1, hj1eq⟩ := Finset.mem_image.mp hμmem
    have hj1pos : 0 < (L.slot j1).b * (L.slot j1).m :=
      (Finset.mem_filter.mp hj1).2
    rw [← hj1eq]
    exact hj1pos
  have hweak : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m = 0 ∨
        μ ≤ (L.slot j).b * (L.slot j).m := by
    intro j
    by_cases h : 0 < (L.slot j).b * (L.slot j).m
    · refine Or.inr ?_
      rw [hμdef]
      apply Finset.min'_le
      rw [hAdef]
      exact Finset.mem_image.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩,
        rfl⟩
    · exact Or.inl (le_antisymm (le_of_not_gt h) (hnn j))
  set Am : Finset ℝ :=
    Finset.univ.image
      (fun j : I × Bool => (L.slot j).m)
    with hAmdef
  have hAmne : Am.Nonempty := by
    refine ⟨(L.slot j0).m, ?_⟩
    rw [hAmdef]
    exact Finset.mem_image.mpr ⟨j0,
      Finset.mem_univ j0, rfl⟩
  set ν : ℝ := Am.min' hAmne with hνdef
  have hνmem : ν ∈ Am := Finset.min'_mem Am hAmne
  have hν : 0 < ν := by
    rw [hAmdef] at hνmem
    obtain ⟨j1, -, hj1eq⟩ := Finset.mem_image.mp hνmem
    rw [← hj1eq]
    exact hmpos j1
  have hmfloor : ∀ j : I × Bool, ν ≤ (L.slot j).m := by
    intro j
    rw [hνdef]
    apply Finset.min'_le
    rw [hAmdef]
    exact Finset.mem_image.mpr ⟨j,
      Finset.mem_univ j, rfl⟩
  refine ⟨μ, hμ, hweak, P, hP2, hPeq, hretP, hcapP,
    hS, hncard, k, hk5, hketa, ν, hν, hmfloor,
    fun K0 D D0 N0 P0 hK0pos hkK0in hD hDcap hNcap hPcap hgrid => ?_⟩
  set δ : ℝ := 1 / (D : ℝ) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos one_pos
      (by exact_mod_cast lt_of_lt_of_le zero_lt_one hD)
  have hgrid' : ∀ j : I × Bool,
      ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * δ :=
    fun j => hgrid j
  have hall : ∀ j : I × Bool, δ ≤ (L.slot j).ℓ := by
    intro j
    obtain ⟨n, hn⟩ := hgrid' j
    have hℓ := (L.slot j).pos
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn
        simp at hn
        rw [hn] at hℓ
        exact absurd hℓ (lt_irrefl 0)
      · exact h
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn1
    rw [hn]
    have h := mul_le_mul_of_nonneg_right hn1r hδ.le
    simpa using h
  have hfalse : ∀ i : I, δ ≤ (L.slot (i, false)).ℓ :=
    fun i => hall (i, false)
  have hsep : ∀ j1 j2 : I × Bool,
      (L.slot j1).ℓ ≠ (L.slot j2).ℓ →
      δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ| := by
    intro j1 j2 hne
    obtain ⟨n1, hn1⟩ := hgrid' j1
    obtain ⟨n2, hn2⟩ := hgrid' j2
    have hnn : n1 ≠ n2 := by
      intro h
      apply hne
      rw [hn1, hn2, h]
    have h1 : (1 : ℝ) ≤ |(n1 : ℝ) - (n2 : ℝ)| := by
      have hz : (1 : ℤ) ≤ |(n1 : ℤ) - (n2 : ℤ)| := by
        exact Int.one_le_abs (sub_ne_zero.mpr
          (by exact_mod_cast hnn))
      exact_mod_cast hz
    rw [hn1, hn2]
    have hdiff : (n1 : ℝ) * δ - (n2 : ℝ) * δ =
        ((n1 : ℝ) - (n2 : ℝ)) * δ := by ring
    rw [hdiff, abs_mul, abs_of_pos hδ]
    exact le_mul_of_one_le_left hδ.le h1
  set η0 : ℝ := 1 / (2 * K0) with hη0def
  have hη0 : 0 < η0 := by
    rw [hη0def]
    exact div_pos one_pos (mul_pos (by norm_num) hK0pos)
  have hkK0 : (k : ℝ) ≤ K0 := hkK0in
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have hηfloor : η0 ≤ L.d.η := by
    rw [hketa, hη0def, one_div]
    exact inv_anti₀ (mul_pos (by norm_num) hk_pos)
      (by linarith only [hkK0in])
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have htaxb : ∀ j : I × Bool,
      0 ≤ (L.slot j).taxLog L.d ∧
      (L.slot j).taxLog L.d ≤
        Real.log (4 * K0 * (L.d.N : ℝ) / δ) := by
    intro j
    constructor
    · have h200 : (0 : ℝ) < Real.log 200 :=
        Real.log_pos (by norm_num)
      linarith only [(htax j).1, h200]
    · rw [(htax j).2]
      apply Real.log_le_log _ _
      · exact div_pos (by positivity) (L.slot j).pos
      · rw [div_le_div_iff₀ (L.slot j).pos hδ]
        have hK0_pos : (0 : ℝ) < K0 :=
          lt_of_lt_of_le hk_pos hkK0
        have h1 : (k : ℝ) * δ ≤ K0 * (L.slot j).ℓ :=
          mul_le_mul hkK0 (hall j) hδ.le hK0_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1
          (show (0 : ℝ) ≤ 4 * (L.d.N : ℝ) by positivity)
        have h3 : 4 * (k : ℝ) * (L.d.N : ℝ) * δ =
            (4 * (L.d.N : ℝ)) * ((k : ℝ) * δ) := by ring
        have h4 : 4 * K0 * (L.d.N : ℝ) * (L.slot j).ℓ =
            (4 * (L.d.N : ℝ)) * (K0 * (L.slot j).ℓ) := by
          ring
        rw [h3, h4]
        exact h2
  have hT0 : (0 : ℝ) ≤
      Real.log (4 * K0 * (L.d.N : ℝ) / δ) := by
    have h200 : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    linarith only [(htax j0).1, (htaxb j0).2, h200]
  have heqT : Real.log (4 * K0 * (L.d.N : ℝ) / δ) =
      Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) := by
    congr 1
    rw [hη0def]
    field_simp [hK0pos.ne', hδ.ne']
    ring
  have hmono :
      Real.log (4 * K0 * (L.d.N : ℝ) / δ) ≤
        Real.log (4 * K0 * N0 / δ) := by
    apply Real.log_le_log
    · exact div_pos
        (mul_pos (mul_pos (by norm_num) hK0pos) hN_pos)
        hδ
    · rw [div_le_div_iff₀ hδ hδ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNcap
          (mul_pos (by norm_num) hK0pos).le) hδ.le
  have hncap : ∀ j : I × Bool,
      (L.slot j).taxLog L.d ≤
        Real.log (4 * K0 * N0 / δ) :=
    fun j => le_trans (htaxb j).2 hmono
  have hncap0 : (0 : ℝ) ≤
      Real.log (4 * K0 * N0 / δ) :=
    le_trans hT0 hmono
  rw [heqT] at htaxb hT0
  set K : ℝ := ∑ j, |(L.slot j).b * (L.slot j).m|
    with hKdef
  set B : ℝ := ∑ j, |(L.slot j).b| with hBdef
  have hKnn : (0 : ℝ) ≤ K :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hBnn : (0 : ℝ) ≤ B :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hcapK : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m ≤ K := by
    intro j
    rw [hKdef]
    exact le_trans (le_abs_self _)
      (Finset.single_le_sum
        (f := fun j : I × Bool =>
          |(L.slot j).b * (L.slot j).m|)
        (fun j _ => abs_nonneg _)
        (Finset.mem_univ j))
  have hcapB : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    intro j
    rw [hBdef]
    exact le_trans (le_abs_self _)
      (Finset.single_le_sum
        (f := fun j : I × Bool => |(L.slot j).b|)
        (fun j _ => abs_nonneg _)
        (Finset.mem_univ j))
  obtain ⟨hC0, -, hcost, hCbound, -, -, -,
    -⟩ := hcfun δ K B _ P hδ hKnn hBnn hT0 hfalse
    ⟨j0, hj0⟩ hS hretP hcapK hcapB htaxb
  obtain ⟨-, -, -, htypes, -, -, -⟩ :=
    hsep_fun δ _ P hδ hsep hall hfalse ⟨j0, hj0⟩ hS hretP
      hcost
  obtain ⟨-, hcaps, -, -, -, -, -⟩ :=
    hkfun δ _ P hδ hall hfalse ⟨j0, hj0⟩ hS hretP hcost
  obtain ⟨hRb, hW, hQ, hcard, hcarde⟩ :=
    hstepfun δ _ hδ hC0 hall hfalse ⟨j0, hj0⟩ hcost
  have hbcap : ∀ j : I × Bool, (L.slot j).b ≤
      (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / ν := by
    intro j
    have hmν := hmfloor j
    have hmpos : (0 : ℝ) < (L.slot j).m :=
      lt_of_lt_of_le hν hmν
    have hbnn : (0 : ℝ) ≤ (L.slot j).b :=
      nonneg_of_mul_nonneg_left (hnn j) hmpos
    rw [le_div_iff₀ hν]
    calc (L.slot j).b * ν ≤
          (L.slot j).b * (L.slot j).m :=
        mul_le_mul_of_nonneg_left hmν hbnn
      _ ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) := (hcaps j).1
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hD
  have hD0pos : (0 : ℝ) < (D0 : ℝ) :=
    lt_of_lt_of_le hDpos (by exact_mod_cast hDcap)
  have hδge : 1 / (D0 : ℝ) ≤ δ := by
    rw [hδdef, div_le_div_iff₀ hD0pos hDpos]
    have hcast : (D : ℝ) ≤ (D0 : ℝ) := by
      exact_mod_cast hDcap
    simpa using hcast
  have htypesD :
      ((Finset.univ.image
        (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤
        (D0 : ℝ) / 10 + 1 := by
    refine le_trans htypes ?_
    have hDD : (1 : ℝ) ≤ (D0 : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hDpos]
      have hcast : (D : ℝ) ≤ (D0 : ℝ) := by
        exact_mod_cast hDcap
      simpa using hcast
    have hkey : 1 / (10 * δ) ≤ (D0 : ℝ) / 10 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hδ)
        (by norm_num)]
      have heq : (D0 : ℝ) * (10 * δ) =
          10 * ((D0 : ℝ) / (D : ℝ)) := by
        rw [hδdef, one_div, div_eq_mul_inv]
        ring
      rw [heq]
      linarith only [hDD]
    linarith only [hkey]
  have hN0pos : (0 : ℝ) < N0 :=
    lt_of_lt_of_le hN_pos hNcap
  have hjointmono :
      Real.log (4 * K0 * N0 / δ) ≤
        Real.log (4 * K0 * N0 * (D0 : ℝ)) := by
    apply Real.log_le_log
    · exact div_pos
        (mul_pos (mul_pos (by norm_num) hK0pos) hN0pos)
        hδ
    · have heq : 4 * K0 * N0 / δ =
          4 * K0 * N0 * (D : ℝ) := by
        rw [hδdef, div_eq_mul_inv, one_div, inv_inv]
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast hDcap)
        (mul_pos (mul_pos (by norm_num) hK0pos)
          hN0pos).le
  have hjoint : ∀ j : I × Bool,
      (L.slot j).taxLog L.d ≤
        Real.log (4 * K0 * N0 * (D0 : ℝ)) :=
    fun j => le_trans (hncap j) hjointmono
  have hjoint0 : (0 : ℝ) ≤
      Real.log (4 * K0 * N0 * (D0 : ℝ)) :=
    le_trans hncap0 hjointmono
  have hlogP : Real.log P ≤ Real.log P0 :=
    Real.log_le_log (by linarith only [hP2]) hPcap
  have hlogP0 : (0 : ℝ) ≤ Real.log P0 :=
    le_trans (Real.log_nonneg (by linarith only [hP2])) hlogP
  have hcoef : (2 * Real.log P) / δ ≤ (2 * Real.log P0) / δ := by
    rw [div_le_div_iff₀ hδ hδ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogP (by norm_num)) hδ.le
  have hcardP0 : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P0) / δ :=
    le_trans hcard hcoef
  have hWP0 : (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P0) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) :=
    le_trans hW (mul_le_mul_of_nonneg_right hcoef
      (Real.sqrt_nonneg _))
  have hbracket : (0 : ℝ) ≤ (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
    have hb1 : (0 : ℝ) ≤ K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 :=
      div_nonneg (mul_nonneg (pow_nonneg hKnn 2) hT0) (by norm_num)
    have hb2 : (0 : ℝ) ≤
        (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) := by
      apply div_nonneg _ (mul_nonneg (by norm_num) hN_pos.le)
      apply mul_nonneg hKnn
      have hb21 : (0 : ℝ) ≤ B / (L.d.N : ℝ) :=
        div_nonneg hBnn hN_pos.le
      linarith only [hb21]
    have hb3 : (0 : ℝ) ≤ 1 / (L.d.N : ℝ) :=
      div_nonneg (by norm_num) hN_pos.le
    linarith only [hb1, hb2, hb3]
  have hCboundP0 : (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤
      ((2 * Real.log P0) / δ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) :=
    le_trans hCbound (mul_le_mul_of_nonneg_right hcoef hbracket)
  have htcap : ∀ T0 : ℝ, Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T0 →
      0 ≤ T0 ∧ (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧
      (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧
      (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧
      (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
    intro T0 hTcap
    have hterm : K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 ≤ K ^ 2 * T0 / 10 := by
      have hmul := mul_le_mul_of_nonneg_left hTcap (pow_nonneg hKnn 2)
      linarith only [hmul]
    have hbmono : (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
      linarith only [hterm]
    have hcoefnn : (0 : ℝ) ≤ (2 * Real.log P) / δ :=
      div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith only [hP2]))) hδ.le
    have hcoef0nn : (0 : ℝ) ≤ (2 * Real.log P0) / δ :=
      div_nonneg (mul_nonneg (by norm_num) hlogP0) hδ.le
    exact ⟨le_trans hT0 hTcap, hbmono,
      mul_le_mul_of_nonneg_left hbmono (Nat.cast_nonneg _),
      le_trans hCbound (mul_le_mul_of_nonneg_left hbmono hcoefnn),
      le_trans hCboundP0 (mul_le_mul_of_nonneg_left hbmono hcoef0nn)⟩
  have hdfloor : ∀ δ0 : ℝ, 0 < δ0 → δ0 ≤ δ →
      (2 * Real.log P) / δ ≤ (2 * Real.log P) / δ0 ∧
      (2 * Real.log P0) / δ ≤ (2 * Real.log P0) / δ0 ∧
      (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ0) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ0 := by
    intro δ0 hδ0 hδ0le
    have hcoefP : (2 * Real.log P) / δ ≤ (2 * Real.log P) / δ0 := by
      rw [div_le_div_iff₀ hδ hδ0]
      exact mul_le_mul_of_nonneg_left hδ0le
        (mul_nonneg (by norm_num)
          (Real.log_nonneg (by linarith only [hP2])))
    have hcoefP0 : (2 * Real.log P0) / δ ≤
        (2 * Real.log P0) / δ0 := by
      rw [div_le_div_iff₀ hδ hδ0]
      exact mul_le_mul_of_nonneg_left hδ0le
        (mul_nonneg (by norm_num) hlogP0)
    exact ⟨hcoefP, hcoefP0,
      le_trans hCboundP0
        (mul_le_mul_of_nonneg_right hcoefP0 hbracket),
      le_trans hcard hcoefP⟩
  have hptcap : ∀ P1 T1 : ℝ, P ≤ P1 → Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T1 →
      Real.log P ≤ Real.log P1 ∧ 0 ≤ Real.log P1 ∧
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P1) / δ ∧
      (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P1) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧
      (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P1) / δ) * (K ^ 2 * T1 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
    intro P1 T1 hPcap1 hTcap1
    have hlogP1 : Real.log P ≤ Real.log P1 :=
      Real.log_le_log (by linarith only [hP2]) hPcap1
    have hlogP1nn : (0 : ℝ) ≤ Real.log P1 :=
      le_trans (Real.log_nonneg (by linarith only [hP2])) hlogP1
    have hcoef1 : (2 * Real.log P) / δ ≤ (2 * Real.log P1) / δ := by
      rw [div_le_div_iff₀ hδ hδ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogP1 (by norm_num)) hδ.le
    have hterm1 : K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 ≤ K ^ 2 * T1 / 10 := by
      have hmul1 := mul_le_mul_of_nonneg_left hTcap1 (pow_nonneg hKnn 2)
      linarith only [hmul1]
    have hbmono1 : (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K ^ 2 * T1 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
      linarith only [hterm1]
    have hcoefnn1 : (0 : ℝ) ≤ (2 * Real.log P) / δ :=
      div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith only [hP2]))) hδ.le
    exact ⟨hlogP1, hlogP1nn, le_trans hcard hcoef1,
      le_trans hW (mul_le_mul_of_nonneg_right hcoef1
        (Real.sqrt_nonneg _)),
      le_trans hCbound (mul_le_mul hcoef1 hbmono1 hbracket
        (le_trans hcoefnn1 hcoef1))⟩
  have hkbdfloor : ∀ K1 B1 δ0 : ℝ, K ≤ K1 → B ≤ B1 →
      0 < δ0 → δ0 ≤ δ →
      (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ0) * (K1 ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K1 * (B1 / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
    intro K1 B1 δ0 hKcap1 hBcap1 hδ0 hδ0le
    have hK1nn : (0 : ℝ) ≤ K1 := le_trans hKnn hKcap1
    have htermK : K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 ≤
        K1 ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 := by
      have hpow : K ^ 2 ≤ K1 ^ 2 :=
        pow_le_pow_left₀ hKnn hKcap1 2
      have hmul := mul_le_mul_of_nonneg_right hpow hT0
      linarith only [hmul]
    have hBN : B / (L.d.N : ℝ) ≤ B1 / (L.d.N : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hN_pos]
      exact mul_le_mul_of_nonneg_right hBcap1 hN_pos.le
    have hB2nn : (0 : ℝ) ≤ B / (L.d.N : ℝ) + 2 := by
      have hb21 : (0 : ℝ) ≤ B / (L.d.N : ℝ) :=
        div_nonneg hBnn hN_pos.le
      linarith only [hb21]
    have htermKB : (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) ≤
        (K1 * (B1 / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) := by
      have h10N : (0 : ℝ) < 10 * (L.d.N : ℝ) :=
        mul_pos (by norm_num) hN_pos
      rw [div_le_div_iff₀ h10N h10N]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hKcap1 (by linarith only [hBN]) hB2nn hK1nn)
        h10N.le
    have hbmonoKB : (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K1 ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K1 * (B1 / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) := by
      linarith only [htermK, htermKB]
    have hcoef0 : (2 * Real.log P0) / δ ≤
        (2 * Real.log P0) / δ0 := by
      rw [div_le_div_iff₀ hδ hδ0]
      exact mul_le_mul_of_nonneg_left hδ0le
        (mul_nonneg (by norm_num) hlogP0)
    have hcoef0nn : (0 : ℝ) ≤ (2 * Real.log P0) / δ0 :=
      div_nonneg (mul_nonneg (by norm_num) hlogP0) hδ0.le
    exact le_trans hCboundP0
      (mul_le_mul hcoef0 hbmonoKB hbracket hcoef0nn)
  exact ⟨η0, hη0, hηfloor, hη0def, δ, hδ, hδdef,
    hall, hfalse, htaxb, hT0, htypes, hncap, hncap0, hδge, htypesD, hjoint, hjoint0, K, B,
    hKnn, hBnn, hcapK, hcapB, hC0, hcost, hCbound,
    hcaps, hbcap, htcap, hptcap, hkbdfloor, hRb, hW, hQ, hcard, hcarde⟩

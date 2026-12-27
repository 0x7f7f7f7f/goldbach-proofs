import Conjectures.Bsd.ClosureHwBmFullBposMposMuGridsepEtafloorStepCprime
import Mathlib
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwEllSeparationSource
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwCTaxlogSource
import Conjectures.Bsd.ClosureHwKElimAssembly

theorem Conjectures.Bsd.ClosureHwBmFullBposmposKcapNcapDcapJointMuStepCprime : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 ≤ (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, 0 < (L.slot j).b) → (∀ j : I × Bool, 0 < (L.slot j).m) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∃ β ν : ℝ, 0 < β ∧ (∀ j : I × Bool, β ≤ (L.slot j).b) ∧ 0 < ν ∧ (∀ j : I × Bool, ν ≤ (L.slot j).m) ∧ μ = β * ν ∧ ∀ K0 : ℝ, ∀ D D0 : ℕ, ∀ N0 P0 : ℝ, 0 < K0 → (k : ℝ) ≤ K0 → 1 ≤ D → D ≤ D0 → (L.d.N : ℝ) ≤ N0 → P ≤ P0 → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * (1 / (D : ℝ))) → ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ L.d.η ∧ η0 = 1 / (2 * K0) ∧ ∃ δ : ℝ, 0 < δ ∧ δ = 1 / (D : ℝ) ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (η0 * δ))) ∧ 0 ≤ Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * N0 / δ)) ∧ 0 ≤ Real.log (4 * K0 * N0 / δ) ∧ 1 / (D0 : ℝ) ≤ δ ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ (D0 : ℝ) / 10 + 1 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * N0 * (D0 : ℝ))) ∧ 0 ≤ Real.log (4 * K0 * N0 * (D0 : ℝ)) ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∀ j : I × Bool, (L.slot j).b ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / ν) ∧ (∀ T0 : ℝ, Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T0 → 0 ≤ T0 ∧ (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∀ P1 T1:ℝ, P ≤ P1 → Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T1 → Real.log P ≤ Real.log P1 ∧ 0 ≤ Real.log P1 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P1) / δ ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P1) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P1) / δ) * (K ^ 2 * T1 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∀ μ0:ℝ, 0 < μ0 → μ0 ≤ μ → (∀ j:I×Bool, μ0 ≤ (L.slot j).b * (L.slot j).m) ∧ μ0 ≤ K ∧ μ0 ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ)))))) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ))) := by
  intro I E fi fe S L hL hbm hS hex hb hm
  obtain ⟨μ, hμ, hu, P, hp, hpdef, hr, hs, finite, slots, k, hk, hη, β, ν, hβ, hb', hν, hm', heq, bounds⟩ :=
    Conjectures.Bsd.ClosureHwBmFullBposMposMuGridsepEtafloorStepCprime L hL hbm hS hex hb hm
  refine ⟨μ, hμ, hu, P, hp, hpdef, hr, hs, finite, slots, k, hk, hη, β, ν, hβ, hb', hν, hm', heq, ?_⟩
  intro K₀ D D₀ N₀ P₀ hK hkK hD hDD hN hP hgrid
  have kd : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hpD : (0 : ℝ) < D := by exact_mod_cast hD
  have hδ : 0 < 1 / (D : ℝ) := one_div_pos.mpr hpD
  have hη₀ : 0 < 1 / (2 * K₀) := by positivity
  have hle : 1 / (2 * K₀) ≤ L.d.η := by
    rw [hη, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨hall, hfalse, ht, hlog, hcount, tail⟩ := bounds _ _ hδ hη₀ hle hgrid
  have hNpos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN0 : 0 < N₀ := hNpos.trans_le hN
  have hcost : Real.log (2 * (L.d.N : ℝ) / (1 / (2 * K₀) * (1 / (D : ℝ)))) ≤
      Real.log (4 * K₀ * N₀ / (1 / (D : ℝ))) := by
    apply Real.log_le_log (by positivity)
    rw [show 2 * (L.d.N : ℝ) / (1 / (2 * K₀) * (1 / (D : ℝ))) =
        4 * K₀ * (L.d.N : ℝ) / (1 / (D : ℝ)) by field_simp; ring]
    gcongr
  have hcost' : Real.log (4 * K₀ * N₀ / (1 / (D : ℝ))) ≤
      Real.log (4 * K₀ * N₀ * (D₀ : ℝ)) := by
    apply Real.log_le_log (by positivity)
    rw [one_div, div_inv_eq_mul]
    gcongr
  refine ⟨_, hη₀, hle, rfl, _, hδ, rfl, hall, hfalse, ht, hlog, hcount,
    fun j => (ht j).2.trans hcost, hlog.trans hcost,
    one_div_le_one_div_of_le hpD (by exact_mod_cast hDD), ?_,
    fun j => (ht j).2.trans (hcost.trans hcost'), hlog.trans (hcost.trans hcost'), ?_⟩
  rw [show 1 / (10 * (1 / (D : ℝ))) = (D : ℝ) / 10 by field_simp] at hcount
  exact hcount.trans (by gcongr) 
  obtain ⟨K, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, edge, mass, sq, card, step⟩ := tail
  have lp : Real.log P ≤ Real.log P₀ := Real.log_le_log (by linarith) hP
  have coef : 2 * Real.log P / (1 / (D : ℝ)) ≤ 2 * Real.log P₀ / (1 / (D : ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lp (by norm_num)) hδ.le
  refine ⟨K, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    ?_, ?_, ?_, edge, mass, sq, card, step⟩
  · intro T₀ hT
    have ht₀ := hlog.trans hT
    have hp₁ : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hp])
    have hp₂ := hp₁.trans lp
    refine ⟨ht₀, ?_, ?_, h₇.trans ?_, h₇.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr
    · exact mul_le_mul coef (by gcongr) (by positivity) (by positivity)
  · intro P₁ T₁ hP₁ hT₁
    have lp₁ : Real.log P ≤ Real.log P₁ := Real.log_le_log (by linarith only [hp]) hP₁
    have h₀ : 0 ≤ Real.log P₁ := Real.log_nonneg (by linarith only [hp, hP₁])
    have cm : 2 * Real.log P / (1 / (D : ℝ)) ≤ 2 * Real.log P₁ / (1 / (D : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lp₁ (by norm_num)) hδ.le
    refine ⟨lp₁, h₀, card.trans cm, mass.trans ?_, h₇.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right cm (Real.sqrt_nonneg _)
    · exact mul_le_mul cm (by gcongr) (by positivity) (by positivity)
  · intro μ₀ _ hμ₀
    obtain ⟨j, _⟩ := hex
    have hj := hμ₀.trans (hu j)
    exact ⟨fun i => hμ₀.trans (hu i), hj.trans (h₃ j), hj.trans (h₈ j).1⟩

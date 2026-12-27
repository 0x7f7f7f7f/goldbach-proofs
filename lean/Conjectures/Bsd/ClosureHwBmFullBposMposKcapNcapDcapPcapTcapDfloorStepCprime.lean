import Mathlib
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwEllSeparationSource
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwCTaxlogSource
import Conjectures.Bsd.ClosureHwKElimAssembly

namespace HwPack

variable {J : Type*}

theorem lower [Fintype J] (w : J) (f : J → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, t ≤ f j := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f ⟨w, Finset.mem_univ _⟩
  exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ _)⟩

/-- The second factor has a positive lower bound, so it can be divided out. -/
theorem firstCap {b m ν U : ℝ} (hn : 0 ≤ b * m) (hν : 0 < ν)
    (hm : ν ≤ m) (hu : b * m ≤ U) : b ≤ U / ν := by
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left hn (hν.trans_le hm)
  exact (le_div_iff₀ hν).mpr ((mul_le_mul_of_nonneg_left hm hb).trans hu)

theorem upper [Fintype J] (w : J) (f : J → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ j, f j ≤ t := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image f ⟨w, Finset.mem_univ _⟩
  exact ⟨max 0 (f i), le_max_left _ _,
    fun j => (hi j (Finset.mem_univ _)).trans (le_max_right _ _)⟩

/-- Use the product of the individual lower bounds, even when the minimizers differ. -/
theorem productLower {b m : J → ℝ} {β ν : ℝ}
    (hβ : 0 < β) (hb : ∀ j, β ≤ b j) (hν : 0 < ν) (hm : ∀ j, ν ≤ m j) :
    0 < β * ν ∧ ∀ j, β * ν ≤ b j * m j :=
  ⟨mul_pos hβ hν, fun j => mul_le_mul (hb j) (hm j) hν.le (hβ.le.trans (hb j))⟩

/-- A grid with positive spacing automatically separates distinct lengths. -/
theorem grid {δ : ℝ} (hδ : 0 < δ) (ℓ : J → ℝ) (hp : ∀ j, 0 < ℓ j)
    (hg : ∀ j, ∃ n : ℕ, ℓ j = (n : ℝ) * δ) :
    (∀ j, δ ≤ ℓ j) ∧ ∀ i j, ℓ i ≠ ℓ j → δ ≤ |ℓ i - ℓ j| := by
  have gap {u v : ℕ} (h : u < v) : δ ≤ (v : ℝ) * δ - (u : ℝ) * δ := by
    have hs : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_sub_iff_add_le.mpr (by
      simpa only [add_mul, one_mul, add_comm] using mul_le_mul_of_nonneg_right hs hδ.le)
  constructor
  · intro i
    obtain ⟨n, hn⟩ := hg i
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
      simpa [hn, h] using hp i
    simpa [hn] using gap hn0
  · intro i j hij
    obtain ⟨u, hu⟩ := hg i
    obtain ⟨v, hv⟩ := hg j
    rw [hu, hv] at hij ⊢
    rcases lt_trichotomy u v with huv | huv | huv
    · rw [abs_sub_comm]
      exact (gap huv).trans (le_abs_self _)
    · exact (hij (by rw [huv])).elim
    · exact (gap huv).trans (le_abs_self _)

theorem etaFloor {k : ℕ} {η K₀ : ℝ} (hk : 5 ≤ k)
    (hη : η = (2 * (k : ℝ))⁻¹) (hK : (k : ℝ) ≤ K₀) :
    0 < 1 / (2 * K₀) ∧ 1 / (2 * K₀) ≤ η := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hK' := hk'.trans_le hK
  rw [hη, one_div]
  exact ⟨by positivity, inv_anti₀ (by positivity) (by gcongr)⟩

/-- Simultaneously enlarge the numerator and lower the denominator of the tax. -/
theorem tax {k N : ℕ} {δ A : ℝ} {ℓ τ : J → ℝ} (w : J)
    (hk : 5 ≤ k) (hN : 1 ≤ N) (hδ : 0 < δ) (hl : ∀ j, δ ≤ ℓ j)
    (ht : ∀ j, Real.log 200 ≤ τ j ∧ τ j = Real.log (4 * (k : ℝ) * (N : ℝ) / ℓ j))
    (hA : 4 * (k : ℝ) * (N : ℝ) ≤ A) :
    (∀ j, 0 ≤ τ j ∧ τ j ≤ Real.log (A / δ)) ∧ 0 ≤ Real.log (A / δ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht' (j : J) : 0 ≤ τ j ∧ τ j ≤ Real.log (A / δ) := by
    refine ⟨(Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200)).trans (ht j).1, ?_⟩
    rw [(ht j).2]
    have hl' := hδ.trans_le (hl j)
    exact Real.log_le_log (by positivity)
      (div_le_div₀ (le_trans (by positivity) hA) hA hδ (hl j))
  exact ⟨ht', (ht' w).1.trans (ht' w).2⟩

/-- A lower bound on η gives the same tax estimate without displaying k. -/
theorem taxEta {k N : ℕ} {δ η η₀ : ℝ} {ℓ τ : J → ℝ} (w : J)
    (hk : 5 ≤ k) (hN : 1 ≤ N) (hδ : 0 < δ) (hl : ∀ j, δ ≤ ℓ j)
    (ht : ∀ j, Real.log 200 ≤ τ j ∧ τ j = Real.log (4 * (k : ℝ) * (N : ℝ) / ℓ j))
    (hη : η = (2 * (k : ℝ))⁻¹) (h₀ : 0 < η₀) (hle : η₀ ≤ η) :
    (∀ j, 0 ≤ τ j ∧ τ j ≤ Real.log (2 * (N : ℝ) / (η₀ * δ))) ∧
      0 ≤ Real.log (2 * (N : ℝ) / (η₀ * δ)) := by
  rw [div_mul_eq_div_div]
  apply tax w hk hN hδ hl ht
  rw [le_div_iff₀ h₀]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  calc
    _ ≤ 4 * (k : ℝ) * (N : ℝ) * (2 * (k : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left (hle.trans_eq hη) (by positivity)
    _ = _ := by field_simp; ring

end HwPack

theorem Conjectures.Bsd.ClosureHwBmFullBposMposKcapNcapDcapPcapTcapDfloorStepCprime : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 ≤ (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, 0 < (L.slot j).b) → (∀ j : I × Bool, 0 < (L.slot j).m) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∃ β ν : ℝ, 0 < β ∧ (∀ j : I × Bool, β ≤ (L.slot j).b) ∧ 0 < ν ∧ (∀ j : I × Bool, ν ≤ (L.slot j).m) ∧ μ = β * ν ∧ ∀ K0 : ℝ, ∀ D D0 : ℕ, ∀ N0 P0 : ℝ, 0 < K0 → (k : ℝ) ≤ K0 → 1 ≤ D → D ≤ D0 → (L.d.N : ℝ) ≤ N0 → P ≤ P0 → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * (1 / (D : ℝ))) → ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ L.d.η ∧ η0 = 1 / (2 * K0) ∧ ∃ δ : ℝ, 0 < δ ∧ δ = 1 / (D : ℝ) ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (η0 * δ))) ∧ 0 ≤ Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * N0 / δ)) ∧ 0 ≤ Real.log (4 * K0 * N0 / δ) ∧ 1 / (D0 : ℝ) ≤ δ ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ (D0 : ℝ) / 10 + 1 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * N0 * (D0 : ℝ))) ∧ 0 ≤ Real.log (4 * K0 * N0 * (D0 : ℝ)) ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∀ j : I × Bool, (L.slot j).b ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / ν) ∧ Real.log P ≤ Real.log P0 ∧ 0 ≤ Real.log P0 ∧ (2 * Real.log P) / δ ≤ (2 * Real.log P0) / δ ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P0) / δ ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P0) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ T0 : ℝ, Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) ≤ T0 → 0 ≤ T0 ∧ (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤ (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ) * (K ^ 2 * T0 / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∀ δ0:ℝ, 0 < δ0 → δ0 ≤ δ → (2 * Real.log P) / δ ≤ (2 * Real.log P) / δ0 ∧ (2 * Real.log P0) / δ ≤ (2 * Real.log P0) / δ0 ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P0) / δ0) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ0) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (η0 * δ)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ))) := by
  intro I E _ _ S L legal hbm cover somePos bPos mPos
  let w := somePos.choose
  obtain ⟨β, hβ, hb⟩ := HwPack.lower w (fun j => (L.slot j).b) bPos
  obtain ⟨ν, hν, hm⟩ := HwPack.lower w (fun j => (L.slot j).m) mPos
  obtain ⟨hμ, hprod⟩ := HwPack.productLower hβ hb hν hm
  obtain ⟨P, hP, hPeq, hret, hS, hfin, hsize, step⟩ :=
    Conjectures.Bsd.ClosureHwPStepCoverAssembly L legal cover
  obtain ⟨k, hk, hη, tax, _⟩ := Conjectures.Bsd.ClosureHwEtaTaxlogCost L legal
  refine ⟨β * ν, hμ, hprod, P, hP, hPeq, hret, hS, hfin, hsize, k, hk, hη,
    β, ν, hβ, hb, hν, hm, rfl, ?_⟩
  intro K₀ D D₀ N₀ P₀ hK₀ hk₀ hD hD₀ hN₀ hP₀ hgrid
  let δ : ℝ := 1 / (D : ℝ)
  let η₀ : ℝ := 1 / (2 * K₀)
  let T := Real.log (2 * (L.d.N : ℝ) / (η₀ * δ))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hℓ, hsep⟩ := HwPack.grid hδ (fun j => (L.slot j).ℓ) (fun j => (L.slot j).pos) hgrid
  have hf := fun i : I => hℓ (i, false)
  obtain ⟨he, hle⟩ := HwPack.etaFloor hk hη hk₀
  obtain ⟨ht, hT⟩ := HwPack.taxEta w hk L.d.pos hδ hℓ tax hη he hle
  obtain ⟨ht', hT'⟩ := HwPack.tax w hk L.d.pos hδ hℓ tax
    (show 4 * (k : ℝ) * (L.d.N : ℝ) ≤ 4 * K₀ * N₀ by gcongr)
  obtain ⟨K, hK, hprodK⟩ := HwPack.upper w (fun j => (L.slot j).b * (L.slot j).m)
  obtain ⟨B, hB, hbB⟩ := HwPack.upper w (fun j => (L.slot j).b)
  obtain ⟨_, _, _, price⟩ := Conjectures.Bsd.ClosureHwCTaxlogSource L legal
  obtain ⟨hC, _, hcost, hprice, _⟩ :=
    price δ K B T P hδ hK hB hT hf somePos hfin hret hprodK hbB ht
  obtain ⟨_, _, _, sep⟩ := Conjectures.Bsd.ClosureHwEllSeparationSource L legal
  obtain ⟨_, _, _, hcard, _, hslot, _⟩ := sep δ _ P hδ hsep hℓ hf somePos hfin hret hcost
  have tail := step δ _ hδ hC hℓ hf somePos hcost
  have hd : (0:ℝ) < D := by positivity
  have hde : 1 / (D₀:ℝ) ≤ δ := one_div_le_one_div_of_le hd (by exact_mod_cast hD₀)
  have hcard' := hcard.trans (show 1 / (10 * δ) + 1 ≤ (D₀ : ℝ) / 10 + 1 from by
    rw [show 1 / (10 * δ) = (D : ℝ) / 10 by unfold δ; field_simp]
    gcongr)
  have hm₀ : (0 : ℝ) < L.d.N := by exact_mod_cast L.d.pos
  have hn₀ : 0 < N₀ := hm₀.trans_le hN₀
  have hmon : Real.log (4 * K₀ * N₀ / δ) ≤ Real.log (4 * K₀ * N₀ * D₀) := by
    apply Real.log_le_log (by positivity)
    rw [show 4 * K₀ * N₀ / δ = 4 * K₀ * N₀ * D by unfold δ; field_simp]
    gcongr
  have hlog := Real.log_le_log (by linarith : 0 < P) hP₀
  have hlog₀ := Real.log_nonneg (show 1 ≤ P₀ by linarith)
  have hratio : (2 * Real.log P) / δ ≤ (2 * Real.log P₀) / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hδ.le
  obtain ⟨_, _, _, hprice₀, _⟩ :=
    price δ K B T P₀ hδ hK hB hT hf somePos hfin (hret.trans hP₀) hprodK hbB ht
  obtain ⟨_, _, _, _, _, _, _, hsum₀, _, hnslots, _⟩ :=
    sep δ _ P₀ hδ hsep hℓ hf somePos hfin (hret.trans hP₀) hcost
  refine ⟨η₀, he, hle, rfl, δ, hδ, rfl, hℓ, hf, ht, hT, hcard, (fun j => (ht' j).2), hT', hde, hcard', (fun j => (ht' j).2.trans hmon), hT'.trans hmon,
    K, B, hK, hB, hprodK, hbB, hC, hcost, hprice, hslot, ?_, hlog, hlog₀, hratio, hnslots, hsum₀, hprice₀, ?_, ?_, tail⟩
  exact fun j => HwPack.firstCap (hbm j) hν (hm j) (hslot j).1
  intro T₀ hT₀
  have up : K^2 * T / 10 + K * (B / (L.d.N : ℝ) + 2) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ) ≤
      K^2 * T₀ / 10 + K * (B / (L.d.N : ℝ) + 2) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ) := by
    gcongr
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  exact ⟨hT.trans hT₀, up, mul_le_mul_of_nonneg_left up (by positivity),
    hprice.trans (mul_le_mul_of_nonneg_left up (by positivity)),
    hprice₀.trans (mul_le_mul_of_nonneg_left up (by positivity))⟩
  intro δ₀ hδ₀ hδ₀'
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have u : 2 * Real.log P / δ ≤ 2 * Real.log P / δ₀ := by gcongr
  have v : 2 * Real.log P₀ / δ ≤ 2 * Real.log P₀ / δ₀ := by gcongr
  obtain ⟨_, _, _, _, _, _, _, _, _, hs, _⟩ :=
    sep δ _ P hδ hsep hℓ hf somePos hfin hret hcost
  exact ⟨u, v, hprice₀.trans (mul_le_mul_of_nonneg_right v (by positivity)), hs.trans u⟩

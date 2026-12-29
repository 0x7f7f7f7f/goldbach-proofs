import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Analysis
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Boost
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Bounds
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegreeTwo
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EEvery
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EProduct
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Reduction
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.WittBound

/-! Jihao Liu, Global Langlands functoriality over function fields,
    liuxiv:2612.0205v1, Theorem 37.1(2), pp. 2022–2025.
    The previously checked AdjointCyclicCartanGrowth modules of @blhqqqqq
    (Apache 2.0, Goldbach Proofs commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885)
    supply the root model, basis and transition matrix data. The private
    parallel proofs of Theorems 36.14 and 37.4 supplied the homogeneous
    tensor computations. Here we use an arbitrary integral weight, the
    infinitesimal symmetry of the fixed tensors, and a bound at every degree. -/
noncomputable section
open scoped Classical
open ACG Filter Topology
namespace ABEG
open Passage

theorem positive_dimension (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (H : GroupSet K)
    (hr : ∀ P : Submodule K (V8 K), Stable H P → ∃ U, Stable H U ∧ IsCompl P U)
    (ht : ∃ m : ℕ, 0 < m ∧ ∀ a ∈ H, a.2 ^ m = 1)
    (hinf : H.Infinite) :
    let b := residue (fixed H)
    limsup (fun n : ℕ => (b n : ℝ) ^ (n : ℝ)⁻¹) atTop = R ∧
      ∀ c : ℝ, 1 < c → c < R →
        ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ c^n ≤ (b k : ℝ) := by
  obtain ⟨f,hf⟩ := exists_model K
  obtain ⟨δ,S,hS,hb⟩ := reduce_fixed hf H hr hinf ht
  let b := residue (fixed H)
  let l := fun s n => character δ hf n s
  have hl := Representation.layer_estimate δ hS b hb
  refine ⟨?_,every δ countQ b l (witt δ hf) count_upper (mass_nonneg δ)
    hl (witt_estimate δ hf) (witt_conv δ hf)⟩
  refine final_growth R (width δ) R_ge (width_pos δ) countQ b
    (mass δ) l (witt δ hf) count_upper (residue_upper hf _) (mass_nonneg δ)
    (boosted δ) ?_ (witt_estimate δ hf) (witt_conv δ hf)
  intro s n
  refine (hl s n).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)

theorem target (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (H : GroupSet K) (g : ℕ) (hg : 1 < g)
    (hr : ∀ P : Submodule K (V8 K), Stable H P → ∃ U, Stable H U ∧ IsCompl P U)
    (ht : ∃ m : ℕ, 0 < m ∧ ∀ a ∈ H, a.2 ^ m = 1) :
    let b := residue (fixed H)
    let p := prodCoef (multiplicity H g)
    let r := rate (h K (X8 K))
    Real.sqrt (7562 / 58) ≤ r ∧
    (d H 1 ≤ 16 → 0 < b 2) ∧
    ((∀ a ∈ H, a.2 ^ 2 = 1) → d H 0 ≤ 8 → d H 1 ≤ 16 ∧ 0 < b 2) ∧
    (H.Infinite →
      limsup (fun n : ℕ => (b n : ℝ) ^ (n : ℝ)⁻¹) atTop = r ∧
      (0 < b 2 →
        Tendsto (fun n : ℕ => p n ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧
        ∀ (t : ℤ → ℕ) (s : ℕ → ℤ → ℕ),
          (∀ (n : ℕ) (i : ℤ), 30 * (2 * g - 2) < n →
            (t i : ℝ) * p n ≤ (s n i : ℝ)) →
          ∀ i : ℤ, 0 < t i → ∀ a : ℝ, a < r →
            ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a < (s n i : ℝ) ^ (n : ℝ)⁻¹)) := by
  rw [R_eq K]
  obtain ⟨h2,hq⟩ := degree_two K H hr ht
  refine ⟨le_trans ?_ R_ge,h2,hq,fun hinf => ?_⟩
  · rw [Real.sqrt_le_iff]
    norm_num
  obtain ⟨hlim,hev⟩ := positive_dimension K H hr ht hinf
  refine ⟨hlim,fun hp => ?_⟩
  have hP := product_limit (residue (fixed H)) (multiplicity H g) g
    (residue_one _) hp (multiplicity_bounds H g hg) (residue_growth_bound _) hev
  exact ⟨hP,rank_transfer _ (prodCoef_nonneg _) hP g⟩

end ABEG

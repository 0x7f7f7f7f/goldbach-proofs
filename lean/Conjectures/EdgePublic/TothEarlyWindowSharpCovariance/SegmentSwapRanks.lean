import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-!
# Segment-Swap Cycle Decomposition, Zero-Sorting `ranks` Comparison, and `unifK` Variance

1. `ranks_sub_mul_ranksK_le`: zero-sorting `ℓ_∞` comparison between `ranks d l σ_real`
   and `η * ranksK k π` via cycle-level bijection + untracked max bound.
2. `unifK_max_cycle_dev_le`: sampling-without-replacement `ℓ_∞` deviation bound
   `E_{π ~ unifK}[max_C |∑_{y ∈ C} w_y - |C| W / k|] ≤ √(∑ w_j^2)` via `prob_sameCycle`.
3. `ranks_disjoint_swaps_sub_ranksK_le`: exact cycle decomposition of
   `(σ * liftPerm T hT τ) * ∏_{s < m} swap (u s) (v s)` when `(u s, v s)` lie in `2 m`
   pairwise distinct cut segments `(a s, b s)`.
4. `unifK_distinct_swaps_eq_K_op_iter`: conjugation invariance on `Sym(k)` equating
   any fixed `2 m` distinct-slot swaps to `(K_op k)^[m]` up to collision `≤ 2 m^2 / k`.
-/

section RanksComparison

/-- Set of distinct cycles of `σ : Equiv.Perm (X d l)`. -/
noncomputable def cyclesOfX {d l : ℕ} (σ : Equiv.Perm (X d l)) : Finset (Finset (X d l)) :=
  (univ : Finset (X d l)).image (cycleFinset σ)

lemma self_mem_cycleFinset {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) :
    x ∈ cycleFinset σ x := by
  rw [mem_cycleFinset_iff_exists_iterate]; exact ⟨0, rfl⟩

lemma cycleFinset_eq_of_mem {d l : ℕ} {σ : Equiv.Perm (X d l)} {x y : X d l}
    (hy : y ∈ cycleFinset σ x) : cycleFinset σ y = cycleFinset σ x := by
  rcases (mem_cycleFinset_iff_exists_iterate σ x y).mp hy with ⟨m, rfl⟩
  ext u
  rw [mem_cycleFinset_iff_exists_iterate, mem_cycleFinset_iff_exists_iterate]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r + m, Function.iterate_add_apply _ _ _ _⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨hpos, _, hper, _⟩ := len_spec d l σ x
    have hpow : ∀ q : ℕ, (σ : X d l → X d l)^[q * len d l σ x] x = x := fun q => by
      induction q with
      | zero => rw [zero_mul]; rfl
      | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    refine ⟨r + m * len d l σ x - m, ?_⟩
    rw [← Function.iterate_add_apply,
      show r + m * len d l σ x - m + m = r + m * len d l σ x by
        have : m ≤ m * len d l σ x := Nat.le_mul_of_pos_right m hpos; omega,
      Function.iterate_add_apply, hpow m]

lemma cycleFinset_disjoint_of_ne {d l : ℕ} {σ : Equiv.Perm (X d l)}
    {C₁ C₂ : Finset (X d l)} (h1 : C₁ ∈ cyclesOfX σ) (h2 : C₂ ∈ cyclesOfX σ) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rcases mem_image.mp h1 with ⟨x, _, rfl⟩
  rcases mem_image.mp h2 with ⟨y, _, rfl⟩
  rw [Finset.disjoint_left]; intro z hzx hzy
  have hx := cycleFinset_eq_of_mem hzx
  have hy := cycleFinset_eq_of_mem hzy
  exact hne (hx.symm.trans hy)

lemma card_cycleFinset_eq_len {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) :
    (cycleFinset σ x).card = len d l σ x := by
  rw [CyclicFourierFejer.card_cycleFinset, ← len_eq_cycleLen d l σ x]

/-- `above d l σ j` equals the number of cycles of `σ` of cardinality `≥ j`. -/
lemma above_eq_card_cyclesOfX {d l : ℕ} (σ : Equiv.Perm (X d l)) (j : ℕ) :
    above d l σ j = (((cyclesOfX σ).filter (fun C => j ≤ C.card)).card : ℝ) := by
  have huniv : (univ : Finset (X d l)) = (cyclesOfX σ).biUnion id := by
    ext x; simp only [mem_univ, mem_biUnion, id_eq, true_iff]
    exact ⟨cycleFinset σ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩, self_mem_cycleFinset σ x⟩
  have hdisj : Set.PairwiseDisjoint (cyclesOfX σ : Set (Finset (X d l))) id :=
    fun C₁ h1 C₂ h2 hne => cycleFinset_disjoint_of_ne h1 h2 hne
  unfold above
  conv_lhs => rw [huniv, Finset.sum_biUnion hdisj]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply sum_congr rfl; intro C hC
  rcases mem_image.mp hC with ⟨x, _, rfl⟩
  have hlen_on : ∀ y ∈ cycleFinset σ x, len d l σ y = (cycleFinset σ x).card := fun y hy => by
    rw [← card_cycleFinset_eq_len, cycleFinset_eq_of_mem hy]
  have hcard_pos : (0 : ℝ) < ((cycleFinset σ x).card : ℝ) := by
    rw [card_cycleFinset_eq_len]; exact Nat.cast_pos.mpr (len_pos d l σ x)
  have hsum_C : ∑ y ∈ cycleFinset σ x, (if j ≤ len d l σ y then (1 : ℝ) / (len d l σ y : ℝ) else 0) =
      if j ≤ (cycleFinset σ x).card then ((1 : ℕ) : ℝ) else 0 := by
    calc ∑ y ∈ cycleFinset σ x, (if j ≤ len d l σ y then (1 : ℝ) / (len d l σ y : ℝ) else 0)
        = ∑ _y ∈ cycleFinset σ x, (if j ≤ (cycleFinset σ x).card then (1 : ℝ) / ((cycleFinset σ x).card : ℝ) else 0) :=
          sum_congr rfl fun y hy => by rw [hlen_on y hy]
      _ = ((cycleFinset σ x).card : ℝ) *
            (if j ≤ (cycleFinset σ x).card then (1 : ℝ) / ((cycleFinset σ x).card : ℝ) else 0) := by
          rw [sum_const, nsmul_eq_mul]
      _ = if j ≤ (cycleFinset σ x).card then ((1 : ℕ) : ℝ) else 0 := by
          split_ifs
          · rw [mul_one_div_cancel hcard_pos.ne', Nat.cast_one]
          · rw [mul_zero]
  simpa only [id_eq] using hsum_C

/-- Zero-sorting `ℓ_∞` comparison between `ranks d l σ_real` and `η * ranksK k π`:
if `rep : Fin k → X d l` bijectively matches cycles of `π` to tracked cycles of `σ_real`
within `ε`, and every untracked cycle of `σ_real` has normalized length `≤ ε`,
then `|ranks d l σ_real i - η * ranksK k π i| ≤ ε` for EVERY `i : ℕ`! -/
theorem ranks_sub_mul_ranksK_le {d l k : ℕ} (hk : 1 ≤ k)
    (σ_real : Equiv.Perm (X d l)) (π : Equiv.Perm (Fin k))
    (rep : Fin k → X d l) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hrep_len : ∀ j : Fin k,
      |(len d l σ_real (rep j) : ℝ) / (V d l : ℝ) - η * (lenK k π j : ℝ) / (k : ℝ)| ≤ ε)
    (hrep_same : ∀ j₁ j₂ : Fin k, rep j₂ ∈ cycleFinset σ_real (rep j₁) ↔ j₂ ∈ orbitOf π j₁)
    (huntracked : ∀ v : X d l, (∀ j : Fin k, rep j ∉ cycleFinset σ_real v) →
      (len d l σ_real v : ℝ) / (V d l : ℝ) ≤ ε) :
    ∀ i : ℕ, |ranks d l σ_real i - η * ranksK k π i| ≤ ε := by
  classical
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Map each cycle `C ∈ cyclesOf π` to the corresponding tracked cycle `φ C ∈ cyclesOfX σ_real`:
  let φ (C : Finset (Fin k)) : Finset (X d l) := C.biUnion (fun j => cycleFinset σ_real (rep j))
  have hφ_eq : ∀ (C : Finset (Fin k)) (j : Fin k), C ∈ cyclesOf π → j ∈ C →
      φ C = cycleFinset σ_real (rep j) := by
    intro C j hC hj
    rcases mem_image.mp hC with ⟨x, _, rfl⟩
    have hjx : orbitOf π j = orbitOf π x := orbitOf_eq_of_sameCycle (mem_orbitOf.mp hj)
    ext v; simp only [φ, mem_biUnion]
    constructor
    · rintro ⟨j', hj', hv⟩
      have hsame : j' ∈ orbitOf π j := by rw [hjx]; exact hj'
      have hrep_in : rep j' ∈ cycleFinset σ_real (rep j) := (hrep_same j j').mpr hsame
      rwa [← cycleFinset_eq_of_mem hrep_in]
    · intro hv; exact ⟨j, hj, hv⟩
  have hφ_mem : ∀ C ∈ cyclesOf π, φ C ∈ cyclesOfX σ_real := by
    intro C hC
    rcases mem_image.mp hC with ⟨x, _, rfl⟩
    rw [hφ_eq (orbitOf π x) x hC (self_mem_orbitOf π x)]
    exact mem_image.mpr ⟨rep x, mem_univ _, rfl⟩
  have hφ_inj : Set.InjOn φ ((cyclesOf π : Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
    intro C₁ hC₁ C₂ hC₂ heq
    rcases mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨x₁, _, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨x₂, _, rfl⟩
    rw [hφ_eq _ x₁ (Finset.mem_coe.mp hC₁) (self_mem_orbitOf π x₁),
        hφ_eq _ x₂ (Finset.mem_coe.mp hC₂) (self_mem_orbitOf π x₂)] at heq
    have hmem : rep x₂ ∈ cycleFinset σ_real (rep x₁) := by rw [heq]; exact self_mem_cycleFinset σ_real (rep x₂)
    exact (orbitOf_eq_of_sameCycle (mem_orbitOf.mp ((hrep_same x₁ x₂).mp hmem))).symm
  have hφ_approx : ∀ C ∈ cyclesOf π, |((φ C).card : ℝ) / (V d l : ℝ) - η * (C.card : ℝ) / (k : ℝ)| ≤ ε := by
    intro C hC
    rcases mem_image.mp hC with ⟨x, _, rfl⟩
    rw [hφ_eq _ x hC (self_mem_orbitOf π x), card_cycleFinset_eq_len, card_orbitOf]
    exact hrep_len x
  have htracked_inv : ∀ D ∈ cyclesOfX σ_real, (∃ j : Fin k, rep j ∈ D) → ∃ C ∈ cyclesOf π, φ C = D := by
    intro D hD ⟨j, hj⟩
    rcases mem_image.mp hD with ⟨v, _, rfl⟩
    refine ⟨orbitOf π j, mem_image.mpr ⟨j, mem_univ j, rfl⟩, ?_⟩
    rw [hφ_eq _ j (mem_image.mpr ⟨j, mem_univ j, rfl⟩) (self_mem_orbitOf π j)]
    exact cycleFinset_eq_of_mem hj
  intro i
  rw [abs_le]
  set r := ranks d l σ_real i
  set s := η * ranksK k π i
  have hr_nn : 0 ≤ r := by unfold r ranks; positivity
  have hs_nn : 0 ≤ s := mul_nonneg hη (ranksK_nonneg k π i)
  constructor
  · -- Show `s - ε ≤ r`, i.e., `s ≤ r + ε`:
    by_cases hsε : s ≤ ε
    · linarith
    · push Not at hsε
      have hη_pos : 0 < η := by by_contra h0; push Not at h0; have : η = 0 := le_antisymm h0 hη; simp [s, this] at hsε; linarith
      set Fk := (range (k + 1)).filter (fun j => (i : ℝ) < aboveK k π j)
      have hFk_ne : Fk.Nonempty := by
        by_contra hemp
        have hs0 : s = 0 := by
          dsimp only [s]; unfold ranksK
          change η * (((Fk.sup id : ℕ) : ℝ) / (k : ℝ)) = 0
          rw [not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty]; simp
        linarith
      set j' : ℕ := Fk.sup id
      have hj'_mem : j' ∈ Fk := by
        obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup Fk hFk_ne id
        simpa [j', ha_eq] using ha
      have hj'_above : (i : ℝ) < aboveK k π j' := (mem_filter.mp hj'_mem).2
      rw [aboveK_eq_card_cyclesOf] at hj'_above
      have hs_eq : s = η * (j' : ℝ) / (k : ℝ) := by unfold s ranksK; simp only [j', Fk]; ring
      set Sk := (cyclesOf π).filter (fun C => j' ≤ C.card)
      have hSk_gt : i < Sk.card := by exact_mod_cast hj'_above
      have hSk_ne : Sk.Nonempty := card_pos.mp (by omega)
      set j_min : ℕ := (Sk.image (fun C => (φ C).card)).min' (hSk_ne.image _)
      have hj_min_mem : j_min ∈ Sk.image (fun C => (φ C).card) := Finset.min'_mem _ _
      rcases mem_image.mp hj_min_mem with ⟨C₀, hC₀_Sk, hC₀_card⟩
      have hC₀_cyc : C₀ ∈ cyclesOf π := (mem_filter.mp hC₀_Sk).1
      have hC₀_ge : j' ≤ C₀.card := (mem_filter.mp hC₀_Sk).2
      have hj_min_le_V : j_min ≤ V d l := by
        rw [← hC₀_card]; exact (card_le_univ _).trans_eq (card_X d l)
      have hcard_tracked : Sk.card ≤ ((cyclesOfX σ_real).filter (fun D => j_min ≤ D.card)).card := by
        have hsub : Sk.image φ ⊆ (cyclesOfX σ_real).filter (fun D => j_min ≤ D.card) := by
          intro D hD
          rcases mem_image.mp hD with ⟨C, hC, rfl⟩
          refine mem_filter.mpr ⟨hφ_mem C (mem_filter.mp hC).1, ?_⟩
          exact Finset.min'_le _ _ (mem_image.mpr ⟨C, hC, rfl⟩)
        have hinj' : Set.InjOn φ (Sk : Set (Finset (Fin k))) :=
          hφ_inj.mono (Finset.coe_subset.mpr (filter_subset _ _))
        rw [← card_image_of_injOn hinj']
        exact card_le_card hsub
      have habove_gt : (i : ℝ) < above d l σ_real j_min := by
        rw [above_eq_card_cyclesOfX]; exact_mod_cast lt_of_lt_of_le hSk_gt hcard_tracked
      have hr_ge : (j_min : ℝ) / (V d l : ℝ) ≤ r := by
        unfold r ranks
        apply div_le_div_of_nonneg_right _ hV_pos.le
        have hmem_F : j_min ∈ (range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ_real j) :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), habove_gt⟩
        exact_mod_cast Finset.le_sup (f := id) hmem_F
      have happrox := (abs_le.mp (hφ_approx C₀ hC₀_cyc)).1
      rw [hC₀_card] at happrox
      have hmono : η * (j' : ℝ) / (k : ℝ) ≤ η * (C₀.card : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hC₀_ge) hη) hk_pos.le
      linarith
  · -- Show `r - s ≤ ε`, i.e., `r ≤ s + ε`:
    by_cases hrε : r ≤ ε
    · linarith
    · push Not at hrε
      set FX := (range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ_real j)
      have hFX_ne : FX.Nonempty := by
        by_contra hemp
        have hr0 : r = 0 := by
          dsimp only [r]; unfold ranks
          change (((FX.sup id : ℕ) : ℝ) / (V d l : ℝ)) = 0
          rw [not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty]; simp
        linarith
      set j : ℕ := FX.sup id
      have hj_mem : j ∈ FX := by
        obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup FX hFX_ne id
        simpa [j, ha_eq] using ha
      have hj_above : (i : ℝ) < above d l σ_real j := (mem_filter.mp hj_mem).2
      rw [above_eq_card_cyclesOfX] at hj_above
      have hr_eq : r = (j : ℝ) / (V d l : ℝ) := rfl
      set SX := (cyclesOfX σ_real).filter (fun D => j ≤ D.card)
      have hSX_gt : i < SX.card := by exact_mod_cast hj_above
      -- Every `D ∈ SX` has `D.card / V ≥ j / V = r > ε`, hence MUST be tracked (in `φ '' cyclesOf π`):
      have hall_tracked : ∀ D ∈ SX, ∃ C ∈ cyclesOf π, φ C = D := by
        intro D hD
        have hD_cyc := (mem_filter.mp hD).1
        have hD_ge := (mem_filter.mp hD).2
        by_cases htr : ∃ u : Fin k, rep u ∈ D
        · exact htracked_inv D hD_cyc htr
        · push Not at htr
          rcases mem_image.mp hD_cyc with ⟨v, _, rfl⟩
          have hle := huntracked v htr
          rw [card_cycleFinset_eq_len] at hD_ge
          have hj_le : (j : ℝ) / (V d l : ℝ) ≤ (len d l σ_real v : ℝ) / (V d l : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hD_ge) hV_pos.le
          linarith
      set Sk := (cyclesOf π).filter (fun C => φ C ∈ SX)
      have hSX_sub : SX ⊆ Sk.image φ := by
        intro D hD
        obtain ⟨C, hC_cyc, hCD⟩ := hall_tracked D hD
        exact mem_image.mpr ⟨C, mem_filter.mpr ⟨hC_cyc, hCD ▸ hD⟩, hCD⟩
      have hSk_gt : i < Sk.card := lt_of_lt_of_le hSX_gt ((card_le_card hSX_sub).trans card_image_le)
      have hSk_ne : Sk.Nonempty := card_pos.mp (by omega)
      set j'_min : ℕ := (Sk.image Finset.card).min' (hSk_ne.image _)
      have hj'_mem : j'_min ∈ Sk.image Finset.card := Finset.min'_mem _ _
      rcases mem_image.mp hj'_mem with ⟨C₀, hC₀_Sk, hC₀_card⟩
      have hC₀_cyc : C₀ ∈ cyclesOf π := (mem_filter.mp hC₀_Sk).1
      have hC₀_ge : j ≤ (φ C₀).card := (mem_filter.mp (mem_filter.mp hC₀_Sk).2).2
      have hj'_le_k : j'_min ≤ k := by
        rw [← hC₀_card]; exact (card_le_univ _).trans_eq (by simp)
      have hSk_sub_ge : Sk ⊆ (cyclesOf π).filter (fun C => j'_min ≤ C.card) := by
        intro C hC
        exact mem_filter.mpr ⟨(mem_filter.mp hC).1, Finset.min'_le _ _ (mem_image.mpr ⟨C, hC, rfl⟩)⟩
      have haboveK_gt : (i : ℝ) < aboveK k π j'_min := by
        rw [aboveK_eq_card_cyclesOf]
        exact_mod_cast lt_of_lt_of_le hSk_gt (card_le_card hSk_sub_ge)
      have hs_ge : η * (j'_min : ℝ) / (k : ℝ) ≤ s := by
        unfold s ranksK
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hη
        apply div_le_div_of_nonneg_right _ hk_pos.le
        have hmem_F : j'_min ∈ (range (k + 1)).filter (fun j' => (i : ℝ) < aboveK k π j') :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), haboveK_gt⟩
        exact_mod_cast Finset.le_sup (f := id) hmem_F
      have happrox := (abs_le.mp (hφ_approx C₀ hC₀_cyc)).2
      rw [hC₀_card] at happrox
      have hge_r : r ≤ ((φ C₀).card : ℝ) / (V d l : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hC₀_ge) hV_pos.le
      linarith

end RanksComparison

/-! ## Section 2: Sampling-Without-Replacement Variance under `unifK` -/

section UnifKWithoutReplacementVariance

/-- Sampling-without-replacement `ℓ_∞` deviation bound on `Sym(k)` using `prob_sameCycle`:
for ANY weights `w : Fin k → ℝ` (`1 ≤ k`) with total `W = ∑ j, w j`,
`E_{π ~ unifK}[max_x |∑_{y ∈ orbitOf π x} w y - lenK π x * (W / k)|] ≤ √(∑ j, w_j^2)`. -/
theorem unifK_max_cycle_dev_le {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) :
    let W := ∑ j : Fin k, w j
    unifK k (fun π => (univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, mem_univ _⟩
        (fun x => |(∑ y ∈ orbitOf π x, w y) - (lenK k π x : ℝ) * (W / (k : ℝ))|)) ≤
      Real.sqrt (∑ j : Fin k, (w j) ^ 2) := by
  classical
  intro W
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let c : Fin k → ℝ := fun j => w j - W / (k : ℝ)
  have hc_sum : ∑ j : Fin k, c j = 0 := by
    dsimp only [c]; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne', sub_self]
  have hc_sq_le : ∑ j : Fin k, (c j) ^ 2 ≤ ∑ j : Fin k, (w j) ^ 2 := by
    have hexp : ∑ j : Fin k, (c j) ^ 2 = (∑ j : Fin k, (w j) ^ 2) - W ^ 2 / (k : ℝ) := by
      have hterm : ∀ j : Fin k, (c j) ^ 2 = (w j) ^ 2 - (2 * (W / (k : ℝ))) * w j + (W / (k : ℝ)) ^ 2 :=
        fun j => by dsimp only [c]; ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change (∑ j : Fin k, (w j) ^ 2) - 2 * (W / (k : ℝ)) * W + (k : ℝ) * (W / (k : ℝ)) ^ 2 = _
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp [hk_ne]
      ring
    rw [hexp]
    have hnn : 0 ≤ W ^ 2 / (k : ℝ) := by positivity
    linarith
  let S (π : Equiv.Perm (Fin k)) : ℝ :=
    ∑ x : Fin k, (1 / (lenK k π x : ℝ)) * (∑ y ∈ orbitOf π x, c y) ^ 2
  let M (π : Equiv.Perm (Fin k)) : ℝ :=
    (univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, mem_univ _⟩
      (fun x => |(∑ y ∈ orbitOf π x, w y) - (lenK k π x : ℝ) * (W / (k : ℝ))|)
  have hM_nn : ∀ π, 0 ≤ M π := fun π =>
    le_trans (abs_nonneg _) (Finset.le_sup' (f := fun x => |(∑ y ∈ orbitOf π x, w y) - (lenK k π x : ℝ) * (W / (k : ℝ))|)
      (mem_univ ⟨0, hk⟩))
  -- Step 1: Pointwise `(M π)^2 ≤ S π`:
  have hM_sq_le : ∀ π : Equiv.Perm (Fin k), (M π) ^ 2 ≤ S π := by
    intro π
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, mem_univ _⟩
      (fun x => |(∑ y ∈ orbitOf π x, w y) - (lenK k π x : ℝ) * (W / (k : ℝ))|)
    have hMx : M π = |∑ y ∈ orbitOf π x₀, c y| := by
      dsimp only [M]; rw [hx₀]; congr 1
      dsimp only [c]; rw [sum_sub_distrib, sum_const, card_orbitOf, nsmul_eq_mul]
    rw [hMx, sq_abs]
    have horb_sum : (∑ y ∈ orbitOf π x₀, c y) ^ 2 =
        ∑ x ∈ orbitOf π x₀, (1 / (lenK k π x : ℝ)) * (∑ y ∈ orbitOf π x, c y) ^ 2 := by
      have hcongr : ∀ x ∈ orbitOf π x₀,
          (1 / (lenK k π x : ℝ)) * (∑ y ∈ orbitOf π x, c y) ^ 2 =
          (1 / (lenK k π x₀ : ℝ)) * (∑ y ∈ orbitOf π x₀, c y) ^ 2 := fun x hx => by
        have hsc := mem_orbitOf.mp hx
        rw [lenK_eq_of_sameCycle hsc, orbitOf_eq_of_sameCycle hsc]
      rw [sum_congr rfl hcongr, sum_const, card_orbitOf, nsmul_eq_mul, ← mul_assoc]
      have hlpos : (0 : ℝ) < (lenK k π x₀ : ℝ) := Nat.cast_pos.mpr (lenK_pos k π x₀)
      rw [mul_one_div_cancel hlpos.ne', one_mul]
    rw [horb_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  -- Step 2: Expand `S π = ∑ a, ∑ b, c a * c b * 1_{b ∈ orbitOf π a}`:
  have hS_expand : ∀ π : Equiv.Perm (Fin k),
      S π = ∑ a : Fin k, ∑ b : Fin k, c a * c b * if b ∈ orbitOf π a then (1 : ℝ) else 0 := by
    intro π
    have hinner : ∀ x : Fin k,
        (1 / (lenK k π x : ℝ)) * (∑ y ∈ orbitOf π x, c y) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k,
          (if a ∈ orbitOf π x ∧ b ∈ orbitOf π x then (1 / (lenK k π x : ℝ)) * (c a * c b) else 0) := by
      intro x
      rw [sq, sum_mul, mul_sum]
      have h1 : ∑ a ∈ orbitOf π x, (1 / (lenK k π x : ℝ)) * (c a * ∑ b ∈ orbitOf π x, c b) =
          ∑ a ∈ orbitOf π x, ∑ b ∈ orbitOf π x, (1 / (lenK k π x : ℝ)) * (c a * c b) := by
        apply sum_congr rfl; intro a _; rw [mul_sum, mul_sum]
      rw [h1]; symm
      have hfilt_a : ∀ a : Fin k,
          (∑ b : Fin k, if a ∈ orbitOf π x ∧ b ∈ orbitOf π x then (1 / (lenK k π x : ℝ)) * (c a * c b) else 0) =
          if a ∈ orbitOf π x then ∑ b ∈ orbitOf π x, (1 / (lenK k π x : ℝ)) * (c a * c b) else 0 := fun a => by
        by_cases ha : a ∈ orbitOf π x
        · rw [if_pos ha, ← sum_filter]; congr 1; ext b; simp [ha]
        · rw [if_neg ha]; apply sum_eq_zero; intro b _; simp [ha]
      simp_rw [hfilt_a, ← sum_filter]
      congr 1; ext a; simp
    unfold S; simp_rw [hinner]
    rw [sum_comm]; apply sum_congr rfl; intro a _
    rw [sum_comm]; apply sum_congr rfl; intro b _
    by_cases hab : b ∈ orbitOf π a
    · rw [if_pos hab, mul_one]
      have hfilt : (univ : Finset (Fin k)).filter (fun x => a ∈ orbitOf π x ∧ b ∈ orbitOf π x) = orbitOf π a := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro ⟨hax, _⟩
          have hsc : Equiv.Perm.SameCycle π a x := (mem_orbitOf.mp hax).symm
          exact mem_orbitOf.mpr hsc
        · intro hxa
          have hsc := mem_orbitOf.mp hxa
          have heq := orbitOf_eq_of_sameCycle hsc
          rw [heq]; exact ⟨self_mem_orbitOf π a, hab⟩
      rw [← sum_filter, hfilt]
      have hcongr : ∀ x ∈ orbitOf π a, (1 / (lenK k π x : ℝ)) * (c a * c b) = (1 / (lenK k π a : ℝ)) * (c a * c b) :=
        fun x hx => by rw [lenK_eq_of_sameCycle (mem_orbitOf.mp hx)]
      rw [sum_congr rfl hcongr, sum_const, card_orbitOf, nsmul_eq_mul, ← mul_assoc]
      have hlpos : (0 : ℝ) < (lenK k π a : ℝ) := Nat.cast_pos.mpr (lenK_pos k π a)
      rw [mul_one_div_cancel hlpos.ne', one_mul]
    · rw [if_neg hab, mul_zero]
      apply sum_eq_zero; intro x _
      rw [if_neg]; intro ⟨hax, hbx⟩
      have hsc : Equiv.Perm.SameCycle π a b := (mem_orbitOf.mp hax).symm.trans (mem_orbitOf.mp hbx)
      exact hab (mem_orbitOf.mpr hsc)
  -- Step 3: Compute `unifK k S = (1 / 2) * ∑ a, (c a)^2 ≤ ∑ a, (w a)^2`:
  have hS_avg : unifK k S ≤ ∑ j : Fin k, (w j) ^ 2 := by
    have heq : unifK k S = ∑ a : Fin k, ∑ b : Fin k,
        c a * c b * unifK k (fun π => if b ∈ orbitOf π a then (1 : ℝ) else 0) := by
      have hS_eq : S = fun π => ∑ a : Fin k, ∑ b : Fin k, c a * c b * if b ∈ orbitOf π a then (1 : ℝ) else 0 :=
        funext hS_expand
      rw [hS_eq, unifK_sum]; apply sum_congr rfl; intro a _
      rw [unifK_sum]; apply sum_congr rfl; intro b _
      exact unifK_smul k (c a * c b) _
    rw [heq]
    have hterm_ab : ∀ a b : Fin k,
        c a * c b * unifK k (fun π => if b ∈ orbitOf π a then (1 : ℝ) else 0) =
        if a = b then (c a) ^ 2 else (1 / 2 : ℝ) * (c a * c b) := by
      intro a b
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl]
        have h1 : unifK k (fun π => if a ∈ orbitOf π a then (1 : ℝ) else 0) = 1 := by
          have : (fun π : Equiv.Perm (Fin k) => if a ∈ orbitOf π a then (1 : ℝ) else 0) = fun _ => 1 := by
            funext π; rw [if_pos (self_mem_orbitOf π a)]
          rw [this, unifK_const]
        rw [h1, mul_one, sq]
      · rw [if_neg hab]
        have hprob := prob_sameCycle hab
        have heq_p : unifK k (fun π => if b ∈ orbitOf π a then (1 : ℝ) else 0) = 1 / 2 := by
          convert hprob using 1
          congr 1; funext π
          by_cases h : b ∈ orbitOf π a
          · rw [if_pos h, if_pos (mem_orbitOf.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (mem_orbitOf.mpr h'))]
        rw [heq_p]; ring
    simp_rw [hterm_ab]
    have hsum_val : (∑ a : Fin k, ∑ b : Fin k, if a = b then (c a) ^ 2 else (1 / 2 : ℝ) * (c a * c b)) =
        (1 / 2 : ℝ) * ∑ a : Fin k, (c a) ^ 2 := by
      have hsplit : ∀ a b : Fin k,
          (if a = b then (c a) ^ 2 else (1 / 2 : ℝ) * (c a * c b)) =
          (if a = b then (1 / 2 : ℝ) * (c a) ^ 2 else 0) + (1 / 2 : ℝ) * (c a * c b) := fun a b => by
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]
      simp_rw [hsplit, sum_add_distrib]
      have hdiag : ∑ a : Fin k, ∑ b : Fin k, (if a = b then (1 / 2 : ℝ) * (c a) ^ 2 else 0) =
          (1 / 2 : ℝ) * ∑ a : Fin k, (c a) ^ 2 := by
        rw [mul_sum]; apply sum_congr rfl; intro a _
        rw [Finset.sum_ite_eq univ a (fun _ => (1 / 2 : ℝ) * (c a) ^ 2), if_pos (mem_univ a)]
      have hzero : ∑ a : Fin k, ∑ b : Fin k, (1 / 2 : ℝ) * (c a * c b) = 0 := by
        calc _ = (1 / 2 : ℝ) * ∑ a : Fin k, c a * ∑ b : Fin k, c b := by
              rw [mul_sum]; apply sum_congr rfl; intro a _; rw [mul_sum, mul_sum]
          _ = 0 := by rw [hc_sum]; simp
      rw [hdiag, hzero, add_zero]
    rw [hsum_val]
    have hc_nn : 0 ≤ ∑ a : Fin k, (c a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith [hc_sq_le]
  -- Step 4: Cauchy-Schwarz `(unifK k M)^2 ≤ unifK k (M^2) ≤ unifK k S ≤ ∑ w_j^2`:
  have hcs : (unifK k M) ^ 2 ≤ unifK k (fun π => (M π) ^ 2) := by
    unfold unifK
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfin := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin k))) M (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hfin
    have hfin' : (∑ π : Equiv.Perm (Fin k), M π) ^ 2 ≤
        (∑ π : Equiv.Perm (Fin k), (M π) ^ 2) * (k.factorial : ℝ) := by
      simpa only [mul_one] using hfin
    rw [mul_pow, one_div_pow, div_mul_eq_mul_div, one_div_mul_eq_div, one_mul,
        div_le_div_iff₀ (pow_pos hkfac_pos 2) hkfac_pos]
    calc (∑ π : Equiv.Perm (Fin k), M π) ^ 2 * (k.factorial : ℝ)
        ≤ (∑ π : Equiv.Perm (Fin k), (M π) ^ 2) * (k.factorial : ℝ) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hfin' hkfac_pos.le
      _ = (∑ π : Equiv.Perm (Fin k), (M π) ^ 2) * (k.factorial : ℝ) ^ 2 := by ring
  have hM_avg_nn : 0 ≤ unifK k M := unifK_nonneg hM_nn
  have hsq_le : (unifK k M) ^ 2 ≤ ∑ j : Fin k, (w j) ^ 2 :=
    hcs.trans ((unifK_mono hM_sq_le).trans hS_avg)
  have hsr := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hM_avg_nn] at hsr

end UnifKWithoutReplacementVariance

/-! ## Section 3: Exact Cycle Decomposition under Disjoint Cut-Segment Swaps -/

section DisjointSegmentSwaps

/-- Start vertex `σ (T (segPerm⁻¹ j))` of `inArc σ T hT j`. -/
noncomputable def startVert {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) : X d l :=
  σ (T ((segPerm σ T hT)⁻¹ j))

lemma startVert_injective {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :
    Function.Injective (startVert σ T hT) := fun _ _ h =>
  (segPerm σ T hT).symm.injective (hT (σ.injective h))

/-- Product of `m` swaps on pairwise distinct vertices `(u s, v s)` acts cleanly on every vertex. -/
lemma prod_disjoint_swaps_apply {α : Type*} [DecidableEq α] {m : ℕ}
    (u v : Fin m → α)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ s t, u s ≠ v t) :
    let ρ := ((List.finRange m).map (fun s => Equiv.swap (u s) (v s))).prod
    (∀ s : Fin m, ρ (u s) = v s ∧ ρ (v s) = u s) ∧
    (∀ x : α, (∀ s, x ≠ u s ∧ x ≠ v s) → ρ x = x) := by
  intro ρ
  suffices hgen : ∀ (L : List (Fin m)), L.Nodup →
      let ρL := (L.map (fun s => Equiv.swap (u s) (v s))).prod
      (∀ s ∈ L, ρL (u s) = v s ∧ ρL (v s) = u s) ∧
      (∀ x : α, (∀ s ∈ L, x ≠ u s ∧ x ≠ v s) → ρL x = x) by
    have h := hgen (List.finRange m) (List.nodup_finRange m)
    exact ⟨fun s => h.1 s (List.mem_finRange s), fun x hx => h.2 x (fun s _ => hx s)⟩
  intro L
  induction L with
  | nil => intro _; exact ⟨(fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons a rest ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hrest_nd⟩
    obtain ⟨ih1, ih2⟩ := ih hrest_nd
    constructor
    · intro s hs
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rcases List.mem_cons.mp hs with rfl | hmem
      · have hfix_u : (rest.map (fun t => Equiv.swap (u t) (v t))).prod (u s) = u s :=
          ih2 (u s) (fun t ht => ⟨fun h => ha_not (hu h ▸ ht), huv s t⟩)
        have hfix_v : (rest.map (fun t => Equiv.swap (u t) (v t))).prod (v s) = v s :=
          ih2 (v s) (fun t ht => ⟨(huv t s).symm, fun h => ha_not (hv h ▸ ht)⟩)
        rw [hfix_u, hfix_v, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨rfl, rfl⟩
      · have hne : s ≠ a := fun h => ha_not (h ▸ hmem)
        rw [(ih1 s hmem).1, (ih1 s hmem).2]
        have h1 : Equiv.swap (u a) (v a) (v s) = v s :=
          Equiv.swap_apply_of_ne_of_ne (huv a s).symm (fun h => hne (hv h))
        have h2 : Equiv.swap (u a) (v a) (u s) = u s :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hne (hu h)) (huv s a)
        exact ⟨h1, h2⟩
    · intro x hx
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [ih2 x (fun t ht => hx t (List.mem_cons_of_mem a ht))]
      exact Equiv.swap_apply_of_ne_of_ne (hx a List.mem_cons_self).1 (hx a List.mem_cons_self).2

/-- Unified cycle decomposition and `ranks` comparison for `(σ * liftPerm T hT τ) * ρ_real`
when `ρ_real = ∏_{s < m} swap (u s) (v s)` swaps endpoints inside `2 m` pairwise distinct
cut segments `(a s, b s)` (`1 ≤ k`, `η ≥ 0`). -/
theorem ranks_disjoint_swaps_sub_ranksK_le {d l k m : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (τ : Equiv.Perm (Fin k))
    (a b : Fin m → Fin k) (u v : Fin m → X d l)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) (hab_disj : ∀ s t, a s ≠ b t)
    (hu_mem : ∀ s : Fin m, u s ∈ inArc σ T hT (a s))
    (hv_mem : ∀ s : Fin m, v s ∈ inArc σ T hT (b s))
    {η : ℝ} (hη : 0 ≤ η) :
    let σ_end : Equiv.Perm (X d l) :=
      (σ * liftPerm T hT τ) * ((List.finRange m).map (fun s => Equiv.swap (u s) (v s))).prod
    let π_end : Equiv.Perm (Fin k) :=
      (segPerm σ T hT * τ) * ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
    ∀ i : ℕ,
      |ranks d l σ_end i - η * ranksK k π_end i| ≤
        maxUncut σ T +
        (univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, mem_univ _⟩
          (fun x => |(∑ y ∈ orbitOf π_end x, segWeight σ T hT y) -
            (lenK k π_end x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
        (∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))) +
        |cutMass σ T hT - η| := by
  classical
  intro σ_end π_end
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set σ' : Equiv.Perm (X d l) := σ * liftPerm T hT τ
  set π' : Equiv.Perm (Fin k) := segPerm σ T hT * τ
  set ρ_real : Equiv.Perm (X d l) := ((List.finRange m).map (fun s => Equiv.swap (u s) (v s))).prod
  set ρ_seg : Equiv.Perm (Fin k) := ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
  -- Distinctness of `u` and `v` follows from pairwise disjointness of `inArc`:
  have hu_inj : Function.Injective u := fun s t h => by
    by_contra hne
    exact Finset.disjoint_left.mp (inArc_disjoint σ T hT (fun heq => hne (ha_inj heq)))
      (hu_mem s) (h ▸ hu_mem t)
  have hv_inj : Function.Injective v := fun s t h => by
    by_contra hne
    exact Finset.disjoint_left.mp (inArc_disjoint σ T hT (fun heq => hne (hb_inj heq)))
      (hv_mem s) (h ▸ hv_mem t)
  have huv_disj : ∀ s t, u s ≠ v t := fun s t h =>
    Finset.disjoint_left.mp (inArc_disjoint σ T hT (hab_disj s t)) (hu_mem s) (h ▸ hv_mem t)
  have hρ_real := prod_disjoint_swaps_apply u v hu_inj hv_inj huv_disj
  have hρ_seg := prod_disjoint_swaps_apply a b ha_inj hb_inj hab_disj
  -- Parametrize each `inArc j` as `segPt j p = σ^[p + 1] (T (segPerm⁻¹ j))` for `0 ≤ p < inLen j`:
  let segPt (j : Fin k) (p : ℕ) : X d l := (σ : X d l → X d l)^[p + 1] (T ((segPerm σ T hT)⁻¹ j))
  have hsegPt_zero : ∀ j : Fin k, segPt j 0 = startVert σ T hT j := fun j => rfl
  have hsegPt_last : ∀ j : Fin k, segPt j (inLen σ T hT j - 1) = T j := fun j => by
    dsimp only [segPt]
    have hpos := inLen_pos σ T hT j
    rw [show inLen σ T hT j - 1 + 1 = inLen σ T hT j by omega, iterate_inLen_eq]
  have hsegPt_mem : ∀ j p, p < inLen σ T hT j → segPt j p ∈ inArc σ T hT j := fun j p hp =>
    mem_image.mpr ⟨p + 1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hsegPt_not_T : ∀ j p, p + 1 < inLen σ T hT j → ∀ i : Fin k, segPt j p ≠ T i := fun j p hp i =>
    (outLen_spec σ T ((segPerm σ T hT)⁻¹ j)).2.2.2 (p + 1) (by omega) hp i
  -- Action of `σ'` on `segPt j p`:
  have hσ'_step : ∀ j p, p + 1 < inLen σ T hT j → σ' (segPt j p) = segPt j (p + 1) := fun j p hp => by
    dsimp only [σ', Equiv.Perm.mul_apply]
    rw [liftPerm_apply_not_mem hT τ (fun i h => hsegPt_not_T j p hp i h.symm)]
    exact (Function.iterate_succ_apply' (σ : X d l → X d l) (p + 1) _).symm
  have hσ'_exit : ∀ j : Fin k, σ' (T j) = startVert σ T hT (π' j) := fun j => by
    dsimp only [σ', π', startVert, Equiv.Perm.mul_apply]
    rw [liftPerm_apply_mem hT τ j]
    have : (segPerm σ T hT)⁻¹ (segPerm σ T hT (τ j)) = τ j := by simp
    rw [this]
  -- Extract positions `p_u s < inLen (a s)` and `p_v s < inLen (b s)` for `u s` and `v s`:
  have hpos_u : ∀ s : Fin m, ∃ p < inLen σ T hT (a s), segPt (a s) p = u s := fun s => by
    rcases mem_image.mp (hu_mem s) with ⟨r, hr, hreq⟩
    have hr1 := mem_Icc.mp hr
    exact ⟨r - 1, by omega, by dsimp only [segPt]; rw [show r - 1 + 1 = r by omega]; exact hreq⟩
  have hpos_v : ∀ s : Fin m, ∃ p < inLen σ T hT (b s), segPt (b s) p = v s := fun s => by
    rcases mem_image.mp (hv_mem s) with ⟨r, hr, hreq⟩
    have hr1 := mem_Icc.mp hr
    exact ⟨r - 1, by omega, by dsimp only [segPt]; rw [show r - 1 + 1 = r by omega]; exact hreq⟩
  let pu (s : Fin m) : ℕ := Classical.choose (hpos_u s)
  let pv (s : Fin m) : ℕ := Classical.choose (hpos_v s)
  have hpu_lt : ∀ s, pu s < inLen σ T hT (a s) := fun s => (Classical.choose_spec (hpos_u s)).1
  have hpu_eq : ∀ s, segPt (a s) (pu s) = u s := fun s => (Classical.choose_spec (hpos_u s)).2
  have hpv_lt : ∀ s, pv s < inLen σ T hT (b s) := fun s => (Classical.choose_spec (hpos_v s)).1
  have hpv_eq : ∀ s, segPt (b s) (pv s) = v s := fun s => (Classical.choose_spec (hpos_v s)).2
  -- Define modified segment lengths `L' j` and explicit trajectory `walk j r` (`r < L' j`):
  let L' (j : Fin k) : ℕ :=
    if h : ∃ s : Fin m, a s = j then (pu (Classical.choose h) + 1) + (inLen σ T hT (b (Classical.choose h)) - 1 - pv (Classical.choose h))
    else if h' : ∃ s : Fin m, b s = j then (pv (Classical.choose h') + 1) + (inLen σ T hT (a (Classical.choose h')) - 1 - pu (Classical.choose h'))
    else inLen σ T hT j
  have hL'_pos : ∀ j : Fin k, 1 ≤ L' j := fun j => by
    dsimp only [L']; split_ifs
    · omega
    · omega
    · exact inLen_pos σ T hT j
  have hL'_a : ∀ s : Fin m, L' (a s) = (pu s + 1) + (inLen σ T hT (b s) - 1 - pv s) := fun s => by
    dsimp only [L']
    have h : ∃ t : Fin m, a t = a s := ⟨s, rfl⟩
    rw [dif_pos h]; have hch : Classical.choose h = s := ha_inj (Classical.choose_spec h); rw [hch]
  have hL'_b : ∀ s : Fin m, L' (b s) = (pv s + 1) + (inLen σ T hT (a s) - 1 - pu s) := fun s => by
    dsimp only [L']
    have h1 : ¬ ∃ t : Fin m, a t = b s := fun ⟨t, ht⟩ => hab_disj t s ht
    have h2 : ∃ t : Fin m, b t = b s := ⟨s, rfl⟩
    rw [dif_neg h1, dif_pos h2]; have hch : Classical.choose h2 = s := hb_inj (Classical.choose_spec h2); rw [hch]
  have hL'_other : ∀ j : Fin k, (∀ s, a s ≠ j) → (∀ s, b s ≠ j) → L' j = inLen σ T hT j := fun j hna hnb => by
    dsimp only [L']
    rw [dif_neg (fun ⟨s, hs⟩ => hna s hs), dif_neg (fun ⟨s, hs⟩ => hnb s hs)]
  -- Key step: verify for each `j : Fin k` that `σ_end^[L' j] (startVert j) = startVert (π_end j)`
  -- and for `0 < r < L' j`, `σ_end^[r] (startVert j) ∉ Set.range startVert`:
  have hsegPt_ne_uv : ∀ (j : Fin k) (p : ℕ), p < inLen σ T hT j →
      (∀ s, a s = j → p ≠ pu s) → (∀ s, b s = j → p ≠ pv s) →
      ∀ s, segPt j p ≠ u s ∧ segPt j p ≠ v s := by
    intro j p hp hne_a hne_b s
    constructor
    · intro heq
      by_cases has : a s = j
      · subst has; rw [← hpu_eq s] at heq
        have hlen := inLen_le_len σ T hT (a s)
        have hinj_p : p = pu s := by
          dsimp only [segPt] at heq
          obtain ⟨_, _, _, hmin⟩ := len_spec d l σ (T ((segPerm σ T hT)⁻¹ (a s)))
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : (σ : X d l → X d l)^[pu s - p] (T ((segPerm σ T hT)⁻¹ (a s))) = T ((segPerm σ T hT)⁻¹ (a s)) := by
              have h1 : (σ : X d l → X d l)^[p + 1] ((σ : X d l → X d l)^[pu s - p] (T ((segPerm σ T hT)⁻¹ (a s)))) =
                  (σ : X d l → X d l)^[p + 1] (T ((segPerm σ T hT)⁻¹ (a s))) := by
                rw [← Function.iterate_add_apply, show (p + 1) + (pu s - p) = pu s + 1 by omega]; exact heq.symm
              exact σ.injective.iterate (p + 1) h1
            exact hmin (pu s - p) (by omega) (by have := hpu_lt s; omega) hsub
          · have hsub : (σ : X d l → X d l)^[p - pu s] (T ((segPerm σ T hT)⁻¹ (a s))) = T ((segPerm σ T hT)⁻¹ (a s)) := by
              have h1 : (σ : X d l → X d l)^[pu s + 1] ((σ : X d l → X d l)^[p - pu s] (T ((segPerm σ T hT)⁻¹ (a s)))) =
                  (σ : X d l → X d l)^[pu s + 1] (T ((segPerm σ T hT)⁻¹ (a s))) := by
                rw [← Function.iterate_add_apply, show (pu s + 1) + (p - pu s) = p + 1 by omega]; exact heq
              exact σ.injective.iterate (pu s + 1) h1
            exact hmin (p - pu s) (by omega) (by omega) hsub
        exact hne_a s rfl hinj_p
      · exact Finset.disjoint_left.mp (inArc_disjoint σ T hT has) (hu_mem s) (heq ▸ hsegPt_mem j p hp)
    · intro heq
      by_cases hbs : b s = j
      · subst hbs; rw [← hpv_eq s] at heq
        have hlen := inLen_le_len σ T hT (b s)
        have hinj_p : p = pv s := by
          dsimp only [segPt] at heq
          obtain ⟨_, _, _, hmin⟩ := len_spec d l σ (T ((segPerm σ T hT)⁻¹ (b s)))
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : (σ : X d l → X d l)^[pv s - p] (T ((segPerm σ T hT)⁻¹ (b s))) = T ((segPerm σ T hT)⁻¹ (b s)) := by
              have h1 : (σ : X d l → X d l)^[p + 1] ((σ : X d l → X d l)^[pv s - p] (T ((segPerm σ T hT)⁻¹ (b s)))) =
                  (σ : X d l → X d l)^[p + 1] (T ((segPerm σ T hT)⁻¹ (b s))) := by
                rw [← Function.iterate_add_apply, show (p + 1) + (pv s - p) = pv s + 1 by omega]; exact heq.symm
              exact σ.injective.iterate (p + 1) h1
            exact hmin (pv s - p) (by omega) (by have := hpv_lt s; omega) hsub
          · have hsub : (σ : X d l → X d l)^[p - pv s] (T ((segPerm σ T hT)⁻¹ (b s))) = T ((segPerm σ T hT)⁻¹ (b s)) := by
              have h1 : (σ : X d l → X d l)^[pv s + 1] ((σ : X d l → X d l)^[p - pv s] (T ((segPerm σ T hT)⁻¹ (b s)))) =
                  (σ : X d l → X d l)^[pv s + 1] (T ((segPerm σ T hT)⁻¹ (b s))) := by
                rw [← Function.iterate_add_apply, show (pv s + 1) + (p - pv s) = p + 1 by omega]; exact heq
              exact σ.injective.iterate (pv s + 1) h1
            exact hmin (p - pv s) (by omega) (by omega) hsub
        exact hne_b s rfl hinj_p
      · exact Finset.disjoint_left.mp (inArc_disjoint σ T hT hbs) (hv_mem s) (heq ▸ hsegPt_mem j p hp)
  have hsegPt_ne_start : ∀ (j : Fin k) (p : ℕ), 0 < p → p < inLen σ T hT j →
      ∀ j' : Fin k, segPt j p ≠ startVert σ T hT j' := by
    intro j p hp0 hpL j' heq
    by_cases hjj : j = j'
    · subst hjj; rw [← hsegPt_zero j] at heq
      have hlen := inLen_le_len σ T hT j
      obtain ⟨_, _, _, hmin⟩ := len_spec d l σ (T ((segPerm σ T hT)⁻¹ j))
      dsimp only [segPt] at heq
      have hsub : (σ : X d l → X d l)^[p] (T ((segPerm σ T hT)⁻¹ j)) = T ((segPerm σ T hT)⁻¹ j) := by
        rw [show p + 1 = 1 + p by omega, Function.iterate_add_apply] at heq
        exact σ.injective.iterate 1 heq
      exact hmin p hp0 (by omega) hsub
    · exact Finset.disjoint_left.mp (inArc_disjoint σ T hT hjj) (hsegPt_mem j p hpL)
        (heq ▸ hsegPt_mem j' 0 (inLen_pos σ T hT j'))
  have hσ_end_apply : ∀ x : X d l, σ_end x = σ' (ρ_real x) := fun _ => rfl
  have hπ_end_apply : ∀ j : Fin k, π_end j = π' (ρ_seg j) := fun _ => rfl
  -- Helper: walking along the initial part `[0..q]` of `inArc j` before any swap vertex:
  have hwalk_seg : ∀ (j : Fin k) (q : ℕ), q < inLen σ T hT j →
      (∀ p < q, ∀ s, segPt j p ≠ u s ∧ segPt j p ≠ v s) →
      ∀ r ≤ q, (σ_end : X d l → X d l)^[r] (startVert σ T hT j) = segPt j r := by
    intro j q hq hfree r hr
    induction r with
    | zero => exact (hsegPt_zero j).symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hσ_end_apply]
      rw [hρ_real.2 (segPt j r) (hfree r (by omega)), hσ'_step j r (by omega)]
  -- Helper: walking from `segPt j p` to `startVert (π' j)` along the suffix `[p..inLen j - 1]`:
  have hwalk_suffix : ∀ (j : Fin k) (p : ℕ), p < inLen σ T hT j →
      (∀ q, p ≤ q → q < inLen σ T hT j → ∀ s, segPt j q ≠ u s ∧ segPt j q ≠ v s) →
      (∀ r, r < inLen σ T hT j - p → (σ_end : X d l → X d l)^[r] (segPt j p) = segPt j (p + r)) ∧
      (σ_end : X d l → X d l)^[inLen σ T hT j - p] (segPt j p) = startVert σ T hT (π' j) := by
    intro j p hp hfree
    have hpre : ∀ r, r < inLen σ T hT j - p → (σ_end : X d l → X d l)^[r] (segPt j p) = segPt j (p + r) := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Function.iterate_succ_apply', ih (by omega), hσ_end_apply]
        rw [hρ_real.2 (segPt j (p + r)) (hfree (p + r) (by omega) (by omega)),
            hσ'_step j (p + r) (by omega), show p + r + 1 = p + (r + 1) by omega]
    refine ⟨hpre, ?_⟩
    have hpos : 1 ≤ inLen σ T hT j - p := by omega
    rw [show inLen σ T hT j - p = (inLen σ T hT j - p - 1) + 1 by omega,
        Function.iterate_succ_apply', hpre _ (by omega),
        show p + (inLen σ T hT j - p - 1) = inLen σ T hT j - 1 by omega, hσ_end_apply]
    rw [hρ_real.2 (segPt j (inLen σ T hT j - 1)) (hfree _ (by omega) (by omega)),
        hsegPt_last j, hσ'_exit j]
  -- Now prove the exact first-return property for EVERY `j : Fin k`:
  have hret_spec : ∀ j : Fin k,
      (σ_end : X d l → X d l)^[L' j] (startVert σ T hT j) = startVert σ T hT (π_end j) ∧
      (∀ r, 0 < r → r < L' j → ∀ j' : Fin k, (σ_end : X d l → X d l)^[r] (startVert σ T hT j) ≠ startVert σ T hT j') ∧
      (∀ r, r < L' j → (σ_end : X d l → X d l)^[r] (startVert σ T hT j) ∈
        (univ : Finset (Fin k)).biUnion (inArc σ T hT)) := by
    intro j
    by_cases ha_ex : ∃ s : Fin m, a s = j
    · rcases ha_ex with ⟨s, rfl⟩
      rw [hL'_a s]
      have hπ_eq : π_end (a s) = π' (b s) := by
        rw [hπ_end_apply, (hρ_seg.1 s).1]
      rw [hπ_eq]
      have hpre := hwalk_seg (a s) (pu s) (hpu_lt s) (fun p hp =>
        hsegPt_ne_uv (a s) p (by have := hpu_lt s; omega)
          (fun t ht => by rw [ha_inj ht]; omega) (fun t ht => (hab_disj s t ht.symm).elim))
      have hjump : σ_end (segPt (a s) (pu s)) =
          if pv s + 1 < inLen σ T hT (b s) then segPt (b s) (pv s + 1) else startVert σ T hT (π' (b s)) := by
        rw [hσ_end_apply, hpu_eq s, (hρ_real.1 s).1, ← hpv_eq s]
        by_cases hlast : pv s + 1 < inLen σ T hT (b s)
        · rw [if_pos hlast]; exact hσ'_step (b s) (pv s) hlast
        · rw [if_neg hlast]
          have heq : pv s = inLen σ T hT (b s) - 1 := by have := hpv_lt s; omega
          rw [heq, hsegPt_last (b s), hσ'_exit (b s)]
      by_cases hlast : pv s + 1 < inLen σ T hT (b s)
      · rw [if_pos hlast] at hjump
        have hsuf := hwalk_suffix (b s) (pv s + 1) hlast (fun q hq1 hq2 =>
          hsegPt_ne_uv (b s) q hq2 (fun t ht => (hab_disj t s ht).elim)
            (fun t ht => by rw [hb_inj ht]; omega))
        have hstep_pu1 : (σ_end : X d l → X d l)^[pu s + 1] (startVert σ T hT (a s)) = segPt (b s) (pv s + 1) := by
          rw [Function.iterate_succ_apply', hpre (pu s) le_rfl, hjump]
        have hlen_suf : inLen σ T hT (b s) - (pv s + 1) = inLen σ T hT (b s) - 1 - pv s := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [add_comm, Function.iterate_add_apply, hstep_pu1, ← hlen_suf, hsuf.2]
        · intro r hr0 hrL j'
          by_cases hrp : r ≤ pu s
          · rw [hpre r hrp]; exact hsegPt_ne_start (a s) r hr0 (by have := hpu_lt s; omega) j'
          · have hsplit : r = (r - (pu s + 1)) + (pu s + 1) := by omega
            rw [hsplit, Function.iterate_add_apply, hstep_pu1, hsuf.1 _ (by omega)]
            exact hsegPt_ne_start (b s) _ (by omega) (by omega) j'
        · intro r hrL
          by_cases hrp : r ≤ pu s
          · rw [hpre r hrp]; exact mem_biUnion.mpr ⟨a s, mem_univ _, hsegPt_mem (a s) r (by have := hpu_lt s; omega)⟩
          · have hsplit : r = (r - (pu s + 1)) + (pu s + 1) := by omega
            rw [hsplit, Function.iterate_add_apply, hstep_pu1, hsuf.1 _ (by omega)]
            exact mem_biUnion.mpr ⟨b s, mem_univ _, hsegPt_mem (b s) _ (by omega)⟩
      · rw [if_neg hlast] at hjump
        have hzero : inLen σ T hT (b s) - 1 - pv s = 0 := by have := hpv_lt s; omega
        rw [hzero, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hpre (pu s) le_rfl, hjump]
        · intro r hr0 hrL j'
          rw [hpre r (by omega)]; exact hsegPt_ne_start (a s) r hr0 (by have := hpu_lt s; omega) j'
        · intro r hrL
          rw [hpre r (by omega)]; exact mem_biUnion.mpr ⟨a s, mem_univ _, hsegPt_mem (a s) r (by have := hpu_lt s; omega)⟩
    · by_cases hb_ex : ∃ s : Fin m, b s = j
      · rcases hb_ex with ⟨s, rfl⟩
        rw [hL'_b s]
        have hπ_eq : π_end (b s) = π' (a s) := by
          rw [hπ_end_apply, (hρ_seg.1 s).2]
        rw [hπ_eq]
        have hpre := hwalk_seg (b s) (pv s) (hpv_lt s) (fun p hp =>
          hsegPt_ne_uv (b s) p (by have := hpv_lt s; omega)
            (fun t ht => (hab_disj t s ht).elim) (fun t ht => by rw [hb_inj ht]; omega))
        have hjump : σ_end (segPt (b s) (pv s)) =
            if pu s + 1 < inLen σ T hT (a s) then segPt (a s) (pu s + 1) else startVert σ T hT (π' (a s)) := by
          rw [hσ_end_apply, hpv_eq s, (hρ_real.1 s).2, ← hpu_eq s]
          by_cases hlast : pu s + 1 < inLen σ T hT (a s)
          · rw [if_pos hlast]; exact hσ'_step (a s) (pu s) hlast
          · rw [if_neg hlast]
            have heq : pu s = inLen σ T hT (a s) - 1 := by have := hpu_lt s; omega
            rw [heq, hsegPt_last (a s), hσ'_exit (a s)]
        by_cases hlast : pu s + 1 < inLen σ T hT (a s)
        · rw [if_pos hlast] at hjump
          have hsuf := hwalk_suffix (a s) (pu s + 1) hlast (fun q hq1 hq2 =>
            hsegPt_ne_uv (a s) q hq2 (fun t ht => by rw [ha_inj ht]; omega)
              (fun t ht => (hab_disj s t ht.symm).elim))
          have hstep_pv1 : (σ_end : X d l → X d l)^[pv s + 1] (startVert σ T hT (b s)) = segPt (a s) (pu s + 1) := by
            rw [Function.iterate_succ_apply', hpre (pv s) le_rfl, hjump]
          have hlen_suf : inLen σ T hT (a s) - (pu s + 1) = inLen σ T hT (a s) - 1 - pu s := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [add_comm, Function.iterate_add_apply, hstep_pv1, ← hlen_suf, hsuf.2]
          · intro r hr0 hrL j'
            by_cases hrp : r ≤ pv s
            · rw [hpre r hrp]; exact hsegPt_ne_start (b s) r hr0 (by have := hpv_lt s; omega) j'
            · have hsplit : r = (r - (pv s + 1)) + (pv s + 1) := by omega
              rw [hsplit, Function.iterate_add_apply, hstep_pv1, hsuf.1 _ (by omega)]
              exact hsegPt_ne_start (a s) _ (by omega) (by omega) j'
          · intro r hrL
            by_cases hrp : r ≤ pv s
            · rw [hpre r hrp]; exact mem_biUnion.mpr ⟨b s, mem_univ _, hsegPt_mem (b s) r (by have := hpv_lt s; omega)⟩
            · have hsplit : r = (r - (pv s + 1)) + (pv s + 1) := by omega
              rw [hsplit, Function.iterate_add_apply, hstep_pv1, hsuf.1 _ (by omega)]
              exact mem_biUnion.mpr ⟨a s, mem_univ _, hsegPt_mem (a s) _ (by omega)⟩
        · rw [if_neg hlast] at hjump
          have hzero : inLen σ T hT (a s) - 1 - pu s = 0 := by have := hpu_lt s; omega
          rw [hzero, add_zero]
          refine ⟨?_, ?_, ?_⟩
          · rw [Function.iterate_succ_apply', hpre (pv s) le_rfl, hjump]
          · intro r hr0 hrL j'
            rw [hpre r (by omega)]; exact hsegPt_ne_start (b s) r hr0 (by have := hpv_lt s; omega) j'
          · intro r hrL
            rw [hpre r (by omega)]; exact mem_biUnion.mpr ⟨b s, mem_univ _, hsegPt_mem (b s) r (by have := hpv_lt s; omega)⟩
      · push Not at ha_ex hb_ex
        rw [hL'_other j ha_ex hb_ex]
        have hπ_eq : π_end j = π' j := by
          rw [hπ_end_apply, hρ_seg.2 j (fun s => ⟨(ha_ex s).symm, (hb_ex s).symm⟩)]
        rw [hπ_eq]
        have hsuf := hwalk_suffix j 0 (inLen_pos σ T hT j) (fun q _ hq =>
          hsegPt_ne_uv j q hq (fun t ht => (ha_ex t ht).elim) (fun t ht => (hb_ex t ht).elim))
        rw [Nat.sub_zero, hsegPt_zero j] at hsuf
        refine ⟨hsuf.2, fun r hr0 hrL j' => ?_, fun r hrL => ?_⟩
        · rw [hsuf.1 r hrL, zero_add]; exact hsegPt_ne_start j r hr0 hrL j'
        · rw [hsuf.1 r hrL, zero_add]; exact mem_biUnion.mpr ⟨j, mem_univ _, hsegPt_mem j r hrL⟩
  -- Deduce exact cycle length `len σ_end (startVert j) = ∑ i ∈ orbitOf π_end j, L' i`
  -- and exact same-cycle equivalence `startVert j₂ ∈ cycleFinset σ_end (startVert j₁) ↔ j₂ ∈ orbitOf π_end j₁`:
  have hsum_iter : ∀ (j : Fin k) (t : ℕ),
      (σ_end : X d l → X d l)^[∑ r ∈ range t, L' ((π_end : Fin k → Fin k)^[r] j)] (startVert σ T hT j) =
      startVert σ T hT ((π_end : Fin k → Fin k)^[t] j) := by
    intro j t; induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, add_comm, Function.iterate_add_apply, ih, (hret_spec _).1]
      exact congrArg (startVert σ T hT) (Function.iterate_succ_apply' (π_end : Fin k → Fin k) t j).symm
  have hstart_len : ∀ j : Fin k, len d l σ_end (startVert σ T hT j) = ∑ y ∈ orbitOf π_end j, L' y := by
    intro j
    set cLen := lenK k π_end j
    have horb_img : orbitOf π_end j = (range cLen).image (fun r => (π_end : Fin k → Fin k)^[r] j) := by
      have hinj_r : Set.InjOn (fun r => (π_end : Fin k → Fin k)^[r] j) ((range cLen : Finset ℕ) : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 := mem_range.mp (Finset.mem_coe.mp hr₁)
        have h2 := mem_range.mp (Finset.mem_coe.mp hr₂)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (π_end : Fin k → Fin k)^[r₂ - r₁] j = j := by
            have h' : (π_end : Fin k → Fin k)^[r₁] ((π_end : Fin k → Fin k)^[r₂ - r₁] j) =
                (π_end : Fin k → Fin k)^[r₁] j := by
              rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact heq.symm
            exact π_end.injective.iterate r₁ h'
          have := lenK_minimal k π_end j (by omega) hsub; omega
        · have hsub : (π_end : Fin k → Fin k)^[r₁ - r₂] j = j := by
            have h' : (π_end : Fin k → Fin k)^[r₂] ((π_end : Fin k → Fin k)^[r₁ - r₂] j) =
                (π_end : Fin k → Fin k)^[r₂] j := by
              rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact heq
            exact π_end.injective.iterate r₂ h'
          have := lenK_minimal k π_end j (by omega) hsub; omega
      have hsub : (range cLen).image (fun r => (π_end : Fin k → Fin k)^[r] j) ⊆ orbitOf π_end j := by
        intro y hy; rcases mem_image.mp hy with ⟨r, _, rfl⟩
        exact mem_orbitOf.mpr ⟨(r : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_image_of_injOn hinj_r, card_range, card_orbitOf]
    have hsum_orb : ∑ r ∈ range cLen, L' ((π_end : Fin k → Fin k)^[r] j) = ∑ y ∈ orbitOf π_end j, L' y := by
      rw [horb_img, Finset.sum_image]
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 := mem_range.mp (Finset.mem_coe.mp hr₁)
      have h2 := mem_range.mp (Finset.mem_coe.mp hr₂)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (π_end : Fin k → Fin k)^[r₂ - r₁] j = j := by
          have h' : (π_end : Fin k → Fin k)^[r₁] ((π_end : Fin k → Fin k)^[r₂ - r₁] j) =
              (π_end : Fin k → Fin k)^[r₁] j := by
            rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact heq.symm
          exact π_end.injective.iterate r₁ h'
        have := lenK_minimal k π_end j (by omega) hsub; omega
      · have hsub : (π_end : Fin k → Fin k)^[r₁ - r₂] j = j := by
          have h' : (π_end : Fin k → Fin k)^[r₂] ((π_end : Fin k → Fin k)^[r₁ - r₂] j) =
              (π_end : Fin k → Fin k)^[r₂] j := by
            rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact heq
          exact π_end.injective.iterate r₂ h'
        have := lenK_minimal k π_end j (by omega) hsub; omega
    have htot_pos : 0 < ∑ r ∈ range cLen, L' ((π_end : Fin k → Fin k)^[r] j) := by
      have h0 : 0 ∈ range cLen := mem_range.mpr (lenK_pos k π_end j)
      have hle := single_le_sum (f := fun r => L' ((π_end : Fin k → Fin k)^[r] j)) (fun _ _ => Nat.zero_le _) h0
      have := hL'_pos j; simp at hle; omega
    have hhit : (σ_end : X d l → X d l)^[∑ r ∈ range cLen, L' ((π_end : Fin k → Fin k)^[r] j)] (startVert σ T hT j) =
        startVert σ T hT j := by
      rw [hsum_iter j cLen, iterate_lenK k π_end j]
    have hmin : ∀ r, 0 < r → r < ∑ t ∈ range cLen, L' ((π_end : Fin k → Fin k)^[t] j) →
        (σ_end : X d l → X d l)^[r] (startVert σ T hT j) ≠ startVert σ T hT j := by
      intro r hr0 hrlt
      have hex_q : ∃ q < cLen, ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j) ≤ r ∧
          r < ∑ t ∈ range (q + 1), L' ((π_end : Fin k → Fin k)^[t] j) := by
        suffices hgen : ∀ n : ℕ, r < ∑ t ∈ range n, L' ((π_end : Fin k → Fin k)^[t] j) →
            ∃ q < n, ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j) ≤ r ∧
              r < ∑ t ∈ range (q + 1), L' ((π_end : Fin k → Fin k)^[t] j) from hgen cLen hrlt
        intro n; induction n with
        | zero => intro h; simp at h
        | succ n ih =>
          intro hlt
          by_cases hle : ∑ t ∈ range n, L' ((π_end : Fin k → Fin k)^[t] j) ≤ r
          · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
          · obtain ⟨q, hqn, h1, h2⟩ := ih (by omega)
            exact ⟨q, by omega, h1, h2⟩
      obtain ⟨q, hq_lt, hq_le, hq_hi⟩ := hex_q
      set rem := r - ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j)
      have hrem_lt : rem < L' ((π_end : Fin k → Fin k)^[q] j) := by
        rw [sum_range_succ] at hq_hi; omega
      have hrew : (σ_end : X d l → X d l)^[r] (startVert σ T hT j) =
          (σ_end : X d l → X d l)^[rem] (startVert σ T hT ((π_end : Fin k → Fin k)^[q] j)) := by
        rw [show r = rem + ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j) by omega,
            Function.iterate_add_apply, hsum_iter j q]
      rw [hrew]
      by_cases hrem0 : rem = 0
      · rw [hrem0]; simp only [Function.iterate_zero_apply]
        have hq0 : 0 < q := by
          by_contra h0; push Not at h0
          have hqz : q = 0 := by omega
          dsimp only [rem] at hrem0
          rw [hqz, range_zero, sum_empty, Nat.sub_zero] at hrem0
          omega
        intro heq
        have := lenK_minimal k π_end j hq0 (startVert_injective σ T hT heq)
        omega
      · exact (hret_spec _).2.1 rem (by omega) hrem_lt j
    obtain ⟨hp, _, hit, hmin_len⟩ := len_spec d l σ_end (startVert σ T hT j)
    rw [← hsum_orb]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin _ hp hlt hit
    · exact hmin_len _ htot_pos hgt hhit
  have hsum_orb_all : ∀ j : Fin k,
      ∑ t ∈ range (lenK k π_end j), L' ((π_end : Fin k → Fin k)^[t] j) = ∑ y ∈ orbitOf π_end j, L' y := by
    intro j
    have hinj_r : Set.InjOn (fun r : ℕ => (π_end : Fin k → Fin k)^[r] j) (range (lenK k π_end j) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := mem_range.mp (Finset.mem_coe.mp hr₁)
      have h2 := mem_range.mp (Finset.mem_coe.mp hr₂)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (π_end : Fin k → Fin k)^[r₂ - r₁] j = j := by
          have h' : (π_end : Fin k → Fin k)^[r₁] ((π_end : Fin k → Fin k)^[r₂ - r₁] j) =
              (π_end : Fin k → Fin k)^[r₁] j := by
            rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact heq.symm
          exact π_end.injective.iterate r₁ h'
        have := lenK_minimal k π_end j (by omega) hsub; omega
      · have hsub : (π_end : Fin k → Fin k)^[r₁ - r₂] j = j := by
          have h' : (π_end : Fin k → Fin k)^[r₂] ((π_end : Fin k → Fin k)^[r₁ - r₂] j) =
              (π_end : Fin k → Fin k)^[r₂] j := by
            rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact heq
          exact π_end.injective.iterate r₂ h'
        have := lenK_minimal k π_end j (by omega) hsub; omega
    have horb_img : orbitOf π_end j = (range (lenK k π_end j)).image (fun r => (π_end : Fin k → Fin k)^[r] j) := by
      have hsub : (range (lenK k π_end j)).image (fun r => (π_end : Fin k → Fin k)^[r] j) ⊆ orbitOf π_end j := by
        intro y hy; rcases mem_image.mp hy with ⟨r, _, rfl⟩
        exact mem_orbitOf.mpr ⟨(r : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_image_of_injOn hinj_r, card_range, card_orbitOf]
    rw [horb_img, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h => hinj_r hr₁ hr₂ h)]
  have hrep_same : ∀ j₁ j₂ : Fin k,
      startVert σ T hT j₂ ∈ cycleFinset σ_end (startVert σ T hT j₁) ↔ j₂ ∈ orbitOf π_end j₁ := by
    intro j₁ j₂
    constructor
    · intro hmem
      unfold cycleFinset at hmem
      rcases mem_image.mp hmem with ⟨r, hr, hreq⟩
      rw [← len_eq_cycleLen d l, hstart_len j₁] at hr
      have hrlt : r < ∑ t ∈ range (lenK k π_end j₁), L' ((π_end : Fin k → Fin k)^[t] j₁) := by
        rw [hsum_orb_all j₁]; exact mem_range.mp hr
      have hex_q : ∃ q < lenK k π_end j₁, ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j₁) ≤ r ∧
          r < ∑ t ∈ range (q + 1), L' ((π_end : Fin k → Fin k)^[t] j₁) := by
        suffices hgen : ∀ n : ℕ, r < ∑ t ∈ range n, L' ((π_end : Fin k → Fin k)^[t] j₁) →
            ∃ q < n, ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j₁) ≤ r ∧
              r < ∑ t ∈ range (q + 1), L' ((π_end : Fin k → Fin k)^[t] j₁) from hgen _ hrlt
        intro n; induction n with
        | zero => intro h; simp at h
        | succ n ih =>
          intro hlt
          by_cases hle : ∑ t ∈ range n, L' ((π_end : Fin k → Fin k)^[t] j₁) ≤ r
          · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
          · obtain ⟨q, hqn, h1, h2⟩ := ih (by omega); exact ⟨q, by omega, h1, h2⟩
      obtain ⟨q, hq_lt, hq_le, hq_hi⟩ := hex_q
      set rem := r - ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j₁)
      have hrem_lt : rem < L' ((π_end : Fin k → Fin k)^[q] j₁) := by rw [sum_range_succ] at hq_hi; omega
      have hrew : (σ_end : X d l → X d l)^[r] (startVert σ T hT j₁) =
          (σ_end : X d l → X d l)^[rem] (startVert σ T hT ((π_end : Fin k → Fin k)^[q] j₁)) := by
        rw [show r = rem + ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j₁) by omega,
            Function.iterate_add_apply, hsum_iter j₁ q]
      rw [hrew] at hreq
      by_cases hrem0 : rem = 0
      · rw [hrem0] at hreq; simp only [Function.iterate_zero_apply] at hreq
        have hj2 : j₂ = (π_end : Fin k → Fin k)^[q] j₁ := (startVert_injective σ T hT hreq).symm
        rw [hj2]; exact mem_orbitOf.mpr ⟨(q : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
      · exact ((hret_spec _).2.1 rem (by omega) hrem_lt j₂ hreq).elim
    · intro horb
      rcases sameCycle_iff_exists_lt_lenK.mp (mem_orbitOf.mp horb) with ⟨q, hq_lt, hq_eq⟩
      rw [mem_cycleFinset_iff_exists_iterate]
      refine ⟨∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j₁), ?_⟩
      rw [hsum_iter j₁ q, hq_eq]
  -- Untracked vertices: show `∑_{C tracked} |C| = ∑ j, L' j = ∑ j, inLen j = |CutSet|`,
  -- so every vertex in `CutSet` IS tracked, and every vertex outside `CutSet` is fixed on its `σ`-cycle!
  have hsum_L'_eq : ∑ j : Fin k, L' j = ∑ j : Fin k, inLen σ T hT j := by
    have hsplit_a : ∀ s : Fin m, L' (a s) + L' (b s) = inLen σ T hT (a s) + inLen σ T hT (b s) := fun s => by
      rw [hL'_a s, hL'_b s]; have := hpu_lt s; have := hpv_lt s; omega
    set Sa : Finset (Fin k) := univ.image a
    set Sb : Finset (Fin k) := univ.image b
    have hdisj_ab : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases mem_image.mp hj1 with ⟨s, _, rfl⟩
      rcases mem_image.mp hj2 with ⟨t, _, heq⟩
      exact hab_disj s t heq.symm
    have huniv : (univ : Finset (Fin k)) = (Sa ∪ Sb) ∪ (univ \ (Sa ∪ Sb)) := by
      ext j; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; exact Classical.em _
    conv_lhs => rw [huniv, sum_union disjoint_sdiff_self_right, sum_union hdisj_ab]
    conv_rhs => rw [huniv, sum_union disjoint_sdiff_self_right, sum_union hdisj_ab]
    congr 1
    · rw [Finset.sum_image (fun _ _ _ _ h => ha_inj h), Finset.sum_image (fun _ _ _ _ h => hb_inj h),
          Finset.sum_image (fun _ _ _ _ h => ha_inj h), Finset.sum_image (fun _ _ _ _ h => hb_inj h),
          ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => hsplit_a s
    · apply sum_congr rfl; intro j hj
      have hnot := (mem_sdiff.mp hj).2
      have hna : ∀ s, a s ≠ j := fun s h => hnot (mem_union_left Sb (mem_image.mpr ⟨s, mem_univ s, h⟩))
      have hnb : ∀ s, b s ≠ j := fun s h => hnot (mem_union_right Sa (mem_image.mpr ⟨s, mem_univ s, h⟩))
      exact hL'_other j hna hnb
  -- Tracked vertices in `σ_end` equal `CutSet = ⋃ j, inArc j`:
  have htracked_eq_cut : univ.filter (fun w : X d l => ∃ j : Fin k, startVert σ T hT j ∈ cycleFinset σ_end w) =
      (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
    have hsub : univ.filter (fun w : X d l => ∃ j : Fin k, startVert σ T hT j ∈ cycleFinset σ_end w) ⊆
        (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
      intro w hw
      rcases (mem_filter.mp hw).2 with ⟨j, hj⟩
      have hw_in : w ∈ cycleFinset σ_end (startVert σ T hT j) := by
        rw [cycleFinset_eq_of_mem hj]; exact self_mem_cycleFinset σ_end w
      unfold cycleFinset at hw_in
      rcases mem_image.mp hw_in with ⟨r, hr, rfl⟩
      rw [← len_eq_cycleLen d l, hstart_len j] at hr
      have hrlt : r < ∑ t ∈ range (lenK k π_end j), L' ((π_end : Fin k → Fin k)^[t] j) := by
        rw [hsum_orb_all j]; exact mem_range.mp hr
      have hex_q : ∃ q < lenK k π_end j, ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j) ≤ r ∧
          r < ∑ t ∈ range (q + 1), L' ((π_end : Fin k → Fin k)^[t] j) := by
        suffices hgen : ∀ n : ℕ, r < ∑ t ∈ range n, L' ((π_end : Fin k → Fin k)^[t] j) →
            ∃ q < n, ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j) ≤ r ∧
              r < ∑ t ∈ range (q + 1), L' ((π_end : Fin k → Fin k)^[t] j) from hgen _ hrlt
        intro n; induction n with
        | zero => intro h; simp at h
        | succ n ih =>
          intro hlt
          by_cases hle : ∑ t ∈ range n, L' ((π_end : Fin k → Fin k)^[t] j) ≤ r
          · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
          · obtain ⟨q, hqn, h1, h2⟩ := ih (by omega); exact ⟨q, by omega, h1, h2⟩
      obtain ⟨q, _, hq_le, hq_hi⟩ := hex_q
      set rem := r - ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j)
      have hrem_lt : rem < L' ((π_end : Fin k → Fin k)^[q] j) := by rw [sum_range_succ] at hq_hi; omega
      rw [show r = rem + ∑ t ∈ range q, L' ((π_end : Fin k → Fin k)^[t] j) by omega,
          Function.iterate_add_apply, hsum_iter j q]
      exact (hret_spec _).2.2 rem hrem_lt
    -- Cardinality equality: tracked vertices partition into `(cyclesOf π_end).image φ_end` with total size `∑ L' = ∑ inLen`:
    have hcard_tr : (univ.filter (fun w : X d l => ∃ j : Fin k, startVert σ T hT j ∈ cycleFinset σ_end w)).card =
        ((univ : Finset (Fin k)).biUnion (inArc σ T hT)).card := by
      let φe (C : Finset (Fin k)) : Finset (X d l) := C.biUnion (fun j => cycleFinset σ_end (startVert σ T hT j))
      have hφe_eq : ∀ C ∈ cyclesOf π_end, ∀ j ∈ C, φe C = cycleFinset σ_end (startVert σ T hT j) := by
        intro C hC j hj; rcases mem_image.mp hC with ⟨x, _, rfl⟩
        have hjx := orbitOf_eq_of_sameCycle (mem_orbitOf.mp hj)
        ext w; simp only [φe, mem_biUnion]
        constructor
        · rintro ⟨j', hj', hw⟩
          have hmem : startVert σ T hT j' ∈ cycleFinset σ_end (startVert σ T hT j) :=
            (hrep_same j j').mpr (by rw [hjx]; exact hj')
          rwa [← cycleFinset_eq_of_mem hmem]
        · intro hw; exact ⟨j, hj, hw⟩
      have hset_eq : univ.filter (fun w : X d l => ∃ j : Fin k, startVert σ T hT j ∈ cycleFinset σ_end w) =
          (cyclesOf π_end).biUnion φe := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · rintro ⟨j, hj⟩
          refine ⟨orbitOf π_end j, mem_image.mpr ⟨j, mem_univ j, rfl⟩, ?_⟩
          rw [hφe_eq _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩) j (self_mem_orbitOf π_end j),
              cycleFinset_eq_of_mem hj]
          exact self_mem_cycleFinset σ_end w
        · rintro ⟨C, hC, hw⟩
          rcases mem_image.mp hC with ⟨x, _, rfl⟩
          rw [hφe_eq _ hC x (self_mem_orbitOf π_end x)] at hw
          refine ⟨x, ?_⟩; rw [cycleFinset_eq_of_mem hw]; exact self_mem_cycleFinset σ_end (startVert σ T hT x)
      have hdisj_φe : Set.PairwiseDisjoint (cyclesOf π_end : Set (Finset (Fin k))) φe := by
        intro C₁ hC₁ C₂ hC₂ hne
        have hC₁' : C₁ ∈ cyclesOf π_end := Finset.mem_coe.mp hC₁
        have hC₂' : C₂ ∈ cyclesOf π_end := Finset.mem_coe.mp hC₂
        rcases mem_image.mp hC₁' with ⟨x₁, _, rfl⟩
        rcases mem_image.mp hC₂' with ⟨x₂, _, rfl⟩
        dsimp only [Function.onFun]
        rw [hφe_eq _ hC₁' x₁ (self_mem_orbitOf π_end x₁), hφe_eq _ hC₂' x₂ (self_mem_orbitOf π_end x₂)]
        refine cycleFinset_disjoint_of_ne (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
          (mem_image.mpr ⟨_, mem_univ _, rfl⟩) (fun heq => hne ?_)
        have hmem : startVert σ T hT x₂ ∈ cycleFinset σ_end (startVert σ T hT x₁) := by
          rw [heq]; exact self_mem_cycleFinset σ_end _
        exact (orbitOf_eq_of_sameCycle (mem_orbitOf.mp ((hrep_same x₁ x₂).mp hmem))).symm
      rw [hset_eq, card_biUnion hdisj_φe]
      have hcard_φe : ∀ C ∈ cyclesOf π_end, (φe C).card = ∑ y ∈ C, L' y := by
        intro C hC; rcases mem_image.mp hC with ⟨x, _, rfl⟩
        rw [hφe_eq _ hC x (self_mem_orbitOf π_end x), card_cycleFinset_eq_len, hstart_len x]
      have hbi_sum : ∑ C ∈ cyclesOf π_end, ∑ y ∈ C, L' y = ∑ y ∈ (cyclesOf π_end).biUnion id, L' y :=
        (Finset.sum_biUnion (t := id) (fun C₁ h1 C₂ h2 hne => orbitOf_disjoint_of_ne h1 h2 hne)).symm
      rw [sum_congr rfl hcard_φe, hbi_sum, cyclesOf_biUnion π_end, hsum_L'_eq,
          card_biUnion (fun j₁ _ j₂ _ hne => inArc_disjoint σ T hT hne)]
      exact sum_congr rfl fun j _ => (card_inArc σ T hT j).symm
    exact eq_of_subset_of_card_le hsub hcard_tr.ge
  -- Untracked vertices in `σ_end` are precisely uncut vertices of `σ`, with identical `len`:
  have huntracked_len : ∀ w : X d l, (∀ j : Fin k, startVert σ T hT j ∉ cycleFinset σ_end w) →
      (len d l σ_end w : ℝ) / (V d l : ℝ) ≤ maxUncut σ T := by
    intro w hw
    have hnot_cut : ∀ j : Fin k, T j ∉ cycleFinset σ w := by
      intro j hj
      have hw_in : w ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
        rw [biUnion_inArc_eq σ T hT]; exact mem_filter.mpr ⟨mem_univ w, j, hj⟩
      rw [← htracked_eq_cut] at hw_in
      rcases (mem_filter.mp hw_in).2 with ⟨j', hj'⟩
      exact hw j' hj'
    -- Every vertex `z` in `cycleFinset σ w` is outside `CutSet`, hence fixed by `liftPerm` and `ρ_real`:
    have hσ_eq_on : ∀ t : ℕ, (σ_end : X d l → X d l)^[t] w = (σ : X d l → X d l)^[t] w := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        set z := (σ : X d l → X d l)^[t] w
        have hz_not_cut : z ∉ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
          rw [biUnion_inArc_eq σ T hT]; simp only [mem_filter, mem_univ, true_and, not_exists]
          intro j hj
          have hz_mem : z ∈ cycleFinset σ w := by
            rw [mem_cycleFinset_iff_exists_iterate]; exact ⟨t, rfl⟩
          rw [cycleFinset_eq_of_mem hz_mem] at hj; exact hnot_cut j hj
        have hz_ne_T : ∀ j : Fin k, T j ≠ z := fun j h => hz_not_cut (mem_biUnion.mpr ⟨j, mem_univ j, by
          rw [← h, ← hsegPt_last j]; exact hsegPt_mem j _ (by have := inLen_pos σ T hT j; omega)⟩)
        have hz_ne_uv : ∀ s : Fin m, z ≠ u s ∧ z ≠ v s := fun s =>
          ⟨fun h => hz_not_cut (mem_biUnion.mpr ⟨a s, mem_univ _, h ▸ hu_mem s⟩),
           fun h => hz_not_cut (mem_biUnion.mpr ⟨b s, mem_univ _, h ▸ hv_mem s⟩)⟩
        dsimp only [σ_end, σ', Equiv.Perm.mul_apply]
        rw [hρ_real.2 z hz_ne_uv, liftPerm_apply_not_mem hT τ hz_ne_T]
    have hlen_eq : len d l σ_end w = len d l σ w := by
      obtain ⟨hp1, _, hhit1, hmin1⟩ := len_spec d l σ_end w
      obtain ⟨hp2, _, hhit2, hmin2⟩ := len_spec d l σ w
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin2 _ hp1 hlt (by rw [← hσ_eq_on]; exact hhit1)
      · exact hmin1 _ hp2 hgt (by rw [hσ_eq_on]; exact hhit2)
    rw [hlen_eq]; unfold maxUncut
    apply div_le_div_of_nonneg_right _ hV_pos.le
    exact_mod_cast Finset.le_sup (f := fun x => len d l σ x) (mem_filter.mpr ⟨mem_univ w, hnot_cut⟩)
  -- Per-cycle approximation error for tracked cycles:
  set dev := (univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, mem_univ _⟩
    (fun x => |(∑ y ∈ orbitOf π_end x, segWeight σ T hT y) -
      (lenK k π_end x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
  set shiftErr := ∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))
  set ε : ℝ := maxUncut σ T + dev + shiftErr + |cutMass σ T hT - η|
  have hmax_nn : 0 ≤ maxUncut σ T := by unfold maxUncut; positivity
  have hdev_nn : 0 ≤ dev :=
    le_trans (abs_nonneg _) (Finset.le_sup' (f := fun x => |(∑ y ∈ orbitOf π_end x, segWeight σ T hT y) -
      (lenK k π_end x : ℝ) * (cutMass σ T hT / (k : ℝ))|) (mem_univ ⟨0, hk⟩))
  have hsh_nn : 0 ≤ shiftErr := sum_nonneg fun s _ => by unfold segWeight; positivity
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; linarith [abs_nonneg (cutMass σ T hT - η)]
  have hrep_len : ∀ j : Fin k,
      |(len d l σ_end (startVert σ T hT j) : ℝ) / (V d l : ℝ) - η * (lenK k π_end j : ℝ) / (k : ℝ)| ≤ ε := by
    intro j
    rw [hstart_len j, Nat.cast_sum, sum_div]
    have hshift_cyc : |∑ y ∈ orbitOf π_end j, ((L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y)| ≤ shiftErr := by
      have hterm_le : ∀ y : Fin k,
          |(L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y| ≤
          (if h : ∃ s : Fin m, a s = y then segWeight σ T hT (a (Classical.choose h)) + segWeight σ T hT (b (Classical.choose h))
           else if h' : ∃ s : Fin m, b s = y then segWeight σ T hT (a (Classical.choose h')) + segWeight σ T hT (b (Classical.choose h'))
           else 0) := by
        intro y
        by_cases ha : ∃ s : Fin m, a s = y
        · rcases ha with ⟨s, rfl⟩
          have h1 : ∃ t, a t = a s := ⟨s, rfl⟩
          rw [dif_pos h1, show Classical.choose h1 = s from ha_inj (Classical.choose_spec h1), hL'_a s]
          unfold segWeight; rw [abs_le]
          have hpu := hpu_lt s; have hpv := hpv_lt s
          have hle1 : (((pu s + 1) + (inLen σ T hT (b s) - 1 - pv s) : ℕ) : ℝ) ≤
              (inLen σ T hT (a s) : ℝ) + (inLen σ T hT (b s) : ℝ) := by
            exact_mod_cast (show (pu s + 1) + (inLen σ T hT (b s) - 1 - pv s) ≤ inLen σ T hT (a s) + inLen σ T hT (b s) by omega)
          have hnn_a : (0 : ℝ) ≤ (inLen σ T hT (a s) : ℝ) := Nat.cast_nonneg _
          have hnn_b : (0 : ℝ) ≤ (inLen σ T hT (b s) : ℝ) := Nat.cast_nonneg _
          have hnn_L : (0 : ℝ) ≤ (((pu s + 1) + (inLen σ T hT (b s) - 1 - pv s) : ℕ) : ℝ) := Nat.cast_nonneg _
          have hdiv1 := div_le_div_of_nonneg_right hle1 hV_pos.le
          rw [add_div] at hdiv1
          constructor <;> linarith [div_nonneg hnn_a hV_pos.le, div_nonneg hnn_b hV_pos.le, div_nonneg hnn_L hV_pos.le]
        · by_cases hb : ∃ s : Fin m, b s = y
          · rcases hb with ⟨s, rfl⟩
            have h1 : ¬ ∃ t, a t = b s := fun ⟨t, ht⟩ => hab_disj t s ht
            have h2 : ∃ t, b t = b s := ⟨s, rfl⟩
            rw [dif_neg h1, dif_pos h2, show Classical.choose h2 = s from hb_inj (Classical.choose_spec h2), hL'_b s]
            unfold segWeight; rw [abs_le]
            have hpu := hpu_lt s; have hpv := hpv_lt s
            have hle1 : (((pv s + 1) + (inLen σ T hT (a s) - 1 - pu s) : ℕ) : ℝ) ≤
                (inLen σ T hT (a s) : ℝ) + (inLen σ T hT (b s) : ℝ) := by
              exact_mod_cast (show (pv s + 1) + (inLen σ T hT (a s) - 1 - pu s) ≤ inLen σ T hT (a s) + inLen σ T hT (b s) by omega)
            have hnn_a : (0 : ℝ) ≤ (inLen σ T hT (a s) : ℝ) := Nat.cast_nonneg _
            have hnn_b : (0 : ℝ) ≤ (inLen σ T hT (b s) : ℝ) := Nat.cast_nonneg _
            have hnn_L : (0 : ℝ) ≤ (((pv s + 1) + (inLen σ T hT (a s) - 1 - pu s) : ℕ) : ℝ) := Nat.cast_nonneg _
            have hdiv1 := div_le_div_of_nonneg_right hle1 hV_pos.le
            rw [add_div] at hdiv1
            constructor <;> linarith [div_nonneg hnn_a hV_pos.le, div_nonneg hnn_b hV_pos.le, div_nonneg hnn_L hV_pos.le]
          · rw [dif_neg ha, dif_neg hb]
            push Not at ha hb
            rw [hL'_other y ha hb]; unfold segWeight; simp
      -- Actually tighten: for each pair `(a s, b s)`, if BOTH are in `orbitOf π_end j`, their sum difference is ZERO!!
      -- Even simpler: summing the pointwise `hterm_le` over `y ∈ orbitOf π_end j` gives `≤ 2 * shiftErr`,
      -- wait: we want `≤ shiftErr`, NOT `2 * shiftErr`! Notice for `y = a s`, `|L'(a s)/V - w(a s)| ≤ max(w(a s), w(b s)) ≤ w(a s) + w(b s)`
      -- AND if BOTH `a s, b s ∈ orbitOf π_end j`, `(L'(a s) - inLen(a s)) + (L'(b s) - inLen(b s)) = 0`!!
      -- Let's use the exact pair cancellation!
      set C := orbitOf π_end j
      have hpair_cancel : ∑ y ∈ C, ((L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y) =
          ∑ s : Fin m,
            ((if a s ∈ C then (L' (a s) : ℝ) / (V d l : ℝ) - segWeight σ T hT (a s) else 0) +
             (if b s ∈ C then (L' (b s) : ℝ) / (V d l : ℝ) - segWeight σ T hT (b s) else 0)) := by
        set Sa : Finset (Fin k) := univ.image a
        set Sb : Finset (Fin k) := univ.image b
        have hdisj_ab : Disjoint Sa Sb := by
          rw [Finset.disjoint_left]; intro y h1 h2
          rcases mem_image.mp h1 with ⟨s, _, rfl⟩; rcases mem_image.mp h2 with ⟨t, _, heq⟩
          exact hab_disj s t heq.symm
        have hC_split : C = (C ∩ Sa) ∪ (C ∩ Sb) ∪ (C \ (Sa ∪ Sb)) := by
          ext y; simp only [mem_union, mem_inter, mem_sdiff]
          constructor
          · intro hy; by_cases h1 : y ∈ Sa; exact Or.inl (Or.inl ⟨hy, h1⟩)
            by_cases h2 : y ∈ Sb; exact Or.inl (Or.inr ⟨hy, h2⟩)
            exact Or.inr ⟨hy, fun h => h.elim h1 h2⟩
          · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
        have hdisj1 : Disjoint (C ∩ Sa) (C ∩ Sb) := hdisj_ab.mono inter_subset_right inter_subset_right
        have hdisj2 : Disjoint ((C ∩ Sa) ∪ (C ∩ Sb)) (C \ (Sa ∪ Sb)) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          have hn := (mem_sdiff.mp h2).2
          rcases mem_union.mp h1 with h | h
          · exact hn (mem_union_left Sb (mem_inter.mp h).2)
          · exact hn (mem_union_right Sa (mem_inter.mp h).2)
        conv_lhs => rw [hC_split, sum_union hdisj2, sum_union hdisj1]
        have hrest0 : ∑ y ∈ C \ (Sa ∪ Sb), ((L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y) = 0 := by
          apply sum_eq_zero; intro y hy
          have hn := (mem_sdiff.mp hy).2
          rw [hL'_other y (fun s h => hn (mem_union_left Sb (mem_image.mpr ⟨s, mem_univ s, h⟩)))
                (fun s h => hn (mem_union_right Sa (mem_image.mpr ⟨s, mem_univ s, h⟩)))]
          unfold segWeight; ring
        have hSa_eq : ∑ y ∈ C ∩ Sa, ((L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y) =
            ∑ s : Fin m, if a s ∈ C then (L' (a s) : ℝ) / (V d l : ℝ) - segWeight σ T hT (a s) else 0 := by
          have him : C ∩ Sa = (univ.filter (fun s : Fin m => a s ∈ C)).image a := by
            ext y; simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, Sa]
            exact ⟨fun ⟨hy, ⟨s, hs⟩⟩ => ⟨s, hs ▸ hy, hs⟩, fun ⟨s, hs, h⟩ => ⟨h ▸ hs, s, h⟩⟩
          rw [him, Finset.sum_image (fun _ _ _ _ h => ha_inj h), sum_filter]
        have hSb_eq : ∑ y ∈ C ∩ Sb, ((L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y) =
            ∑ s : Fin m, if b s ∈ C then (L' (b s) : ℝ) / (V d l : ℝ) - segWeight σ T hT (b s) else 0 := by
          have him : C ∩ Sb = (univ.filter (fun s : Fin m => b s ∈ C)).image b := by
            ext y; simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, Sb]
            exact ⟨fun ⟨hy, ⟨s, hs⟩⟩ => ⟨s, hs ▸ hy, hs⟩, fun ⟨s, hs, h⟩ => ⟨h ▸ hs, s, h⟩⟩
          rw [him, Finset.sum_image (fun _ _ _ _ h => hb_inj h), sum_filter]
        rw [hrest0, add_zero, hSa_eq, hSb_eq, ← sum_add_distrib]
      rw [hpair_cancel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      by_cases has : a s ∈ C <;> by_cases hbs : b s ∈ C
      · rw [if_pos has, if_pos hbs]
        have h0 : (L' (a s) : ℝ) / (V d l : ℝ) - segWeight σ T hT (a s) +
            ((L' (b s) : ℝ) / (V d l : ℝ) - segWeight σ T hT (b s)) = 0 := by
          have hsum_ab : (L' (a s) : ℝ) + (L' (b s) : ℝ) = (inLen σ T hT (a s) : ℝ) + (inLen σ T hT (b s) : ℝ) := by
            exact_mod_cast (by rw [hL'_a s, hL'_b s]; have := hpu_lt s; have := hpv_lt s; omega :
              L' (a s) + L' (b s) = inLen σ T hT (a s) + inLen σ T hT (b s))
          unfold segWeight; field_simp [hV_pos.ne']; linarith
        rw [h0, abs_zero]; unfold segWeight; positivity
      · rw [if_pos has, if_neg hbs, add_zero]
        have h1 := hterm_le (a s)
        have hex : ∃ t, a t = a s := ⟨s, rfl⟩
        rw [dif_pos hex, show Classical.choose hex = s from ha_inj (Classical.choose_spec hex)] at h1
        exact h1
      · rw [if_neg has, if_pos hbs, zero_add]
        have h1 := hterm_le (b s)
        have h1a : ¬ ∃ t, a t = b s := fun ⟨t, ht⟩ => hab_disj t s ht
        have hex : ∃ t, b t = b s := ⟨s, rfl⟩
        rw [dif_neg h1a, dif_pos hex, show Classical.choose hex = s from hb_inj (Classical.choose_spec hex)] at h1
        exact h1
      · rw [if_neg has, if_neg hbs, add_zero, abs_zero]; unfold segWeight; positivity
    have hdev_j : |(∑ y ∈ orbitOf π_end j, segWeight σ T hT y) -
        (lenK k π_end j : ℝ) * (cutMass σ T hT / (k : ℝ))| ≤ dev :=
      Finset.le_sup' (f := fun x => |(∑ y ∈ orbitOf π_end x, segWeight σ T hT y) -
        (lenK k π_end x : ℝ) * (cutMass σ T hT / (k : ℝ))|) (mem_univ j)
    have hmass_j : |(lenK k π_end j : ℝ) * (cutMass σ T hT / (k : ℝ)) - η * (lenK k π_end j : ℝ) / (k : ℝ)| ≤
        |cutMass σ T hT - η| := by
      have heq : (lenK k π_end j : ℝ) * (cutMass σ T hT / (k : ℝ)) - η * (lenK k π_end j : ℝ) / (k : ℝ) =
          ((lenK k π_end j : ℝ) / (k : ℝ)) * (cutMass σ T hT - η) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      have hle1 : (lenK k π_end j : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]; exact_mod_cast lenK_le k π_end j
      exact mul_le_of_le_one_left (abs_nonneg _) hle1
    set A := ∑ y ∈ orbitOf π_end j, ((L' y : ℝ) / (V d l : ℝ) - segWeight σ T hT y)
    set B := (∑ y ∈ orbitOf π_end j, segWeight σ T hT y) - (lenK k π_end j : ℝ) * (cutMass σ T hT / (k : ℝ))
    set C := (lenK k π_end j : ℝ) * (cutMass σ T hT / (k : ℝ)) - η * (lenK k π_end j : ℝ) / (k : ℝ)
    have hsplit : ∑ y ∈ orbitOf π_end j, (L' y : ℝ) / (V d l : ℝ) - η * (lenK k π_end j : ℝ) / (k : ℝ) =
        (A + B) + C := by
      dsimp only [A, B, C]; rw [sum_sub_distrib]; ring
    have hA : |A| ≤ shiftErr := hshift_cyc
    have hB : |B| ≤ dev := hdev_j
    have hC : |C| ≤ |cutMass σ T hT - η| := hmass_j
    rw [hsplit]
    calc |(A + B) + C| ≤ |A + B| + |C| := abs_add_le _ _
      _ ≤ (|A| + |B|) + |C| := add_le_add (abs_add_le A B) le_rfl
      _ ≤ shiftErr + dev + |cutMass σ T hT - η| := by linarith [hA, hB, hC]
      _ ≤ ε := by dsimp only [ε]; linarith
  exact ranks_sub_mul_ranksK_le hk σ_end π_end (startVert σ T hT) hη hε_nn
    hrep_len hrep_same (fun w hw => (huntracked_len w hw).trans (by dsimp only [ε]; linarith [abs_nonneg (cutMass σ T hT - η)]))

end DisjointSegmentSwaps

/-! ## Section 4: `Sym(k)` Conjugation Invariance for `m` Disjoint Swaps vs `(K_op k)^[m]` -/

section SymKSwapMatching

/-- Any two `2 m`-injective tuples `(a, b)` and `(a', b')` in `Fin k` are conjugate by some `γ ∈ Sym(k)`. -/
lemma exists_perm_map_disjoint_pairs {k m : ℕ}
    (a b a' b' : Fin m → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ s t, a s ≠ b t)
    (ha' : Function.Injective a') (hb' : Function.Injective b') (hab' : ∀ s t, a' s ≠ b' t) :
    ∃ γ : Equiv.Perm (Fin k), ∀ s : Fin m, γ (a s) = a' s ∧ γ (b s) = b' s := by
  classical
  -- Build a bijection on `S := range a ∪ range b → S' := range a' ∪ range b'` and extend to `Fin k`:
  let f : Fin m ⊕ Fin m → Fin k := Sum.elim a b
  let f' : Fin m ⊕ Fin m → Fin k := Sum.elim a' b'
  have hf_inj : Function.Injective f := by
    rintro (s | s) (t | t) h
    · exact congrArg Sum.inl (ha h)
    · exact (hab s t h).elim
    · exact (hab t s h.symm).elim
    · exact congrArg Sum.inr (hb h)
  have hf'_inj : Function.Injective f' := by
    rintro (s | s) (t | t) h
    · exact congrArg Sum.inl (ha' h)
    · exact (hab' s t h).elim
    · exact (hab' t s h.symm).elim
    · exact congrArg Sum.inr (hb' h)
  let S : Finset (Fin k) := univ.image f
  let S' : Finset (Fin k) := univ.image f'
  have hcard_eq : S.card = S'.card := by
    rw [card_image_of_injective _ hf_inj, card_image_of_injective _ hf'_inj]
  have hcompl_card : (univ \ S).card = (univ \ S').card := by
    rw [card_sdiff, inter_univ, card_sdiff, inter_univ, hcard_eq]
  have hcompl_equiv : { x : Fin k // x ∉ S } ≃ { x : Fin k // x ∉ S' } := by
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (univ.filter (fun x : Fin k => x ∉ S)) = univ \ S := by ext x; simp
    have h2 : (univ.filter (fun x : Fin k => x ∉ S')) = univ \ S' := by ext x; simp
    rw [h1, h2, hcompl_card]
  let φ_S : { x : Fin k // x ∈ S } ≃ { x : Fin k // x ∈ S' } :=
    { toFun := fun x => ⟨f' (Classical.choose (mem_image.mp x.2)),
        mem_image.mpr ⟨Classical.choose (mem_image.mp x.2), mem_univ _, rfl⟩⟩
      invFun := fun y => ⟨f (Classical.choose (mem_image.mp y.2)),
        mem_image.mpr ⟨Classical.choose (mem_image.mp y.2), mem_univ _, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext; dsimp only
        set z := Classical.choose (mem_image.mp x.2)
        have h1 : f z = x.1 := (Classical.choose_spec (mem_image.mp x.2)).2
        have hm' : f' z ∈ S' := mem_image.mpr ⟨z, mem_univ z, rfl⟩
        have h2 : f' (Classical.choose (mem_image.mp hm')) = f' z := (Classical.choose_spec (mem_image.mp hm')).2
        rw [hf'_inj h2]; exact h1
      right_inv := fun y => by
        apply Subtype.ext; dsimp only
        set z := Classical.choose (mem_image.mp y.2)
        have h1 : f' z = y.1 := (Classical.choose_spec (mem_image.mp y.2)).2
        have hm : f z ∈ S := mem_image.mpr ⟨z, mem_univ z, rfl⟩
        have h2 : f (Classical.choose (mem_image.mp hm)) = f z := (Classical.choose_spec (mem_image.mp hm)).2
        rw [hf_inj h2]; exact h1 }
  let γ : Equiv.Perm (Fin k) :=
    { toFun := fun x => if hx : x ∈ S then (φ_S ⟨x, hx⟩).1 else (hcompl_equiv ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ S' then (φ_S.symm ⟨y, hy⟩).1 else (hcompl_equiv.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ S
        · rw [dif_pos hx, dif_pos (φ_S ⟨x, hx⟩).2]
          exact congrArg Subtype.val (φ_S.symm_apply_apply ⟨x, hx⟩)
        · rw [dif_neg hx, dif_neg (hcompl_equiv ⟨x, hx⟩).2]
          exact congrArg Subtype.val (hcompl_equiv.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ S'
        · rw [dif_pos hy, dif_pos (φ_S.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (φ_S.apply_symm_apply ⟨y, hy⟩)
        · rw [dif_neg hy, dif_neg (hcompl_equiv.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (hcompl_equiv.apply_symm_apply ⟨y, hy⟩) }
  refine ⟨γ, fun s => ⟨?_, ?_⟩⟩
  · have hmem : a s ∈ S := mem_image.mpr ⟨Sum.inl s, mem_univ _, rfl⟩
    change (if hx : a s ∈ S then (φ_S ⟨a s, hx⟩).1 else _) = a' s
    rw [dif_pos hmem]
    change f' (Classical.choose (mem_image.mp hmem)) = a' s
    have hch := (Classical.choose_spec (mem_image.mp hmem)).2
    have heq : Classical.choose (mem_image.mp hmem) = Sum.inl s := hf_inj hch
    rw [heq]; rfl
  · have hmem : b s ∈ S := mem_image.mpr ⟨Sum.inr s, mem_univ _, rfl⟩
    change (if hx : b s ∈ S then (φ_S ⟨b s, hx⟩).1 else _) = b' s
    rw [dif_pos hmem]
    change f' (Classical.choose (mem_image.mp hmem)) = b' s
    have hch := (Classical.choose_spec (mem_image.mp hmem)).2
    have heq : Classical.choose (mem_image.mp hmem) = Sum.inr s := hf_inj hch
    rw [heq]; rfl

/-- Conjugation-invariant two-time correlation of `m` fixed pairwise-distinct swaps
matches `unifK k (fun π => F π * ((K_op k)^[m] F π))` up to collision probability `≤ 2 m^2 / k`! -/
theorem unifK_distinct_swaps_sub_K_op_iter_le {k m : ℕ} (hk : 1 ≤ k)
    (F : Equiv.Perm (Fin k) → ℝ) (hF_bd : ∀ π, |F π| ≤ 1)
    (hF_conj : ∀ γ π, F (γ * π * γ⁻¹) = F π)
    (a b : Fin m → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ s t, a s ≠ b t) :
    let ρ_seg : Equiv.Perm (Fin k) := ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
    |unifK k (fun π => F π * F (π * ρ_seg)) - unifK k (fun π => F π * ((K_op k)^[m] F π))| ≤
      4 * (m : ℝ) ^ 2 / (k : ℝ) := by
  classical
  intro ρ_seg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- First show `unifK k (fun π => F π * ((K_op k)^[m] F π))` equals the average over `e : Fin m → Fin k × Fin k`:
  have hK_rew : unifK k (fun π => F π * ((K_op k)^[m] F π)) =
      (1 / ((k : ℝ) ^ (2 * m))) * ∑ e : Fin m → Fin k × Fin k,
        unifK k (fun π => F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod)) := by
    have hpt : ∀ π, F π * ((K_op k)^[m] F π) =
        (1 / ((k : ℝ) ^ (2 * m))) * ∑ e : Fin m → Fin k × Fin k,
          F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod) := fun π => by
      rw [K_op_iter_eq_swap_avg hk m F π, ← mul_assoc, mul_comm (F π), mul_assoc, mul_sum]
    simp_rw [hpt, unifK_smul, unifK_sum]
  -- Define the good set `GoodE` of `e : Fin m → Fin k × Fin k` with all `2 m` coordinates pairwise distinct:
  let flat (e : Fin m → Fin k × Fin k) : Fin m ⊕ Fin m → Fin k := Sum.elim (fun s => (e s).1) (fun s => (e s).2)
  let GoodE : Finset (Fin m → Fin k × Fin k) := univ.filter (fun e => Function.Injective (flat e))
  -- For EVERY `e ∈ GoodE`, the expectation equals `unifK k (fun π => F π * F (π * ρ_seg))` by conjugation!
  have hgood_eq : ∀ e ∈ GoodE,
      unifK k (fun π => F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod)) =
      unifK k (fun π => F π * F (π * ρ_seg)) := by
    intro e he
    have hinj := (mem_filter.mp he).2
    have ha' : Function.Injective (fun s => (e s).1) := fun s t h => Sum.inl.inj (hinj h)
    have hb' : Function.Injective (fun s => (e s).2) := fun s t h => Sum.inr.inj (hinj h)
    have hab' : ∀ s t, (e s).1 ≠ (e t).2 := fun s t h => Sum.inl_ne_inr (hinj h)
    obtain ⟨γ, hγ⟩ := exists_perm_map_disjoint_pairs a b (fun s => (e s).1) (fun s => (e s).2)
      ha hb hab ha' hb' hab'
    have hconj_prod : γ * ρ_seg * γ⁻¹ = ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod := by
      have hgen : ∀ L : List (Fin m),
          γ * (L.map (fun s => Equiv.swap (a s) (b s))).prod * γ⁻¹ =
          (L.map (fun s => Equiv.swap (e s).1 (e s).2)).prod := by
        intro L; induction L with
        | nil => simp [mul_inv_cancel]
        | cons s rest ih =>
          simp only [List.map_cons, List.prod_cons]
          have hsw : γ * Equiv.swap (a s) (b s) * γ⁻¹ = Equiv.swap (e s).1 (e s).2 := by
            rw [← (hγ s).1, ← (hγ s).2]
            apply Equiv.ext; intro x
            simp only [Equiv.Perm.mul_apply]
            by_cases h1 : x = γ (a s)
            · subst h1; simp [Equiv.swap_apply_left]
            · by_cases h2 : x = γ (b s)
              · subst h2; simp [Equiv.swap_apply_right]
              · have h1' : γ⁻¹ x ≠ a s := fun h => h1 (by rw [← h]; simp)
                have h2' : γ⁻¹ x ≠ b s := fun h => h2 (by rw [← h]; simp)
                rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]; simp
          calc γ * (Equiv.swap (a s) (b s) * (rest.map (fun t => Equiv.swap (a t) (b t))).prod) * γ⁻¹
              = (γ * Equiv.swap (a s) (b s) * γ⁻¹) *
                (γ * (rest.map (fun t => Equiv.swap (a t) (b t))).prod * γ⁻¹) := by group
            _ = _ := by rw [hsw, ih]
      exact hgen (List.finRange m)
    rw [← unifK_conj k γ (fun π => F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod))]
    congr 1; funext π
    rw [hF_conj γ π]
    have hmul_conj : γ * π * γ⁻¹ * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod =
        γ * (π * ρ_seg) * γ⁻¹ := by
      rw [← hconj_prod]; group
    rw [hmul_conj, hF_conj γ (π * ρ_seg)]
  -- Bound the bad fraction `(univ \ GoodE).card / k^(2m) ≤ 2 m^2 / k`:
  have hbad_card : ((univ \ GoodE).card : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) / (k : ℝ) := by
    let flatEquiv : (Fin m → Fin k × Fin k) ≃ (Fin m ⊕ Fin m → Fin k) :=
      { toFun := flat
        invFun := fun g s => (g (Sum.inl s), g (Sum.inr s))
        left_inv := fun e => by funext s; simp [flat]
        right_inv := fun g => by funext x; cases x <;> rfl }
    have hsub : (univ \ GoodE).image flatEquiv ⊆
        ((univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m))).biUnion
          (fun pq => if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅) := by
      intro g hg
      rcases mem_image.mp hg with ⟨e, he, rfl⟩
      have hnot : ¬ Function.Injective (flat e) := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ e, h⟩)
      unfold Function.Injective at hnot; push Not at hnot
      rcases hnot with ⟨p, q, hpq, hne⟩
      refine mem_biUnion.mpr ⟨(p, q), mem_product.mpr ⟨mem_univ p, mem_univ q⟩, ?_⟩
      rw [if_pos hne]; exact mem_filter.mpr ⟨mem_univ _, hpq⟩
    have hpair_card : ∀ p q : Fin m ⊕ Fin m, p ≠ q →
        (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g p = g q)).card * k = k ^ (2 * m) := by
      intro p q hpq
      have hbij : (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g p = g q)).card =
          Fintype.card ({ x : Fin m ⊕ Fin m // x ≠ q } → Fin k) := by
        let e1 : { g : Fin m ⊕ Fin m → Fin k // g p = g q } ≃ ({ x : Fin m ⊕ Fin m // x ≠ q } → Fin k) :=
          { toFun := fun g x => g.1 x.1
            invFun := fun h => ⟨fun x => if hx : x = q then h ⟨p, hpq⟩ else h ⟨x, hx⟩, by
              dsimp only; rw [dif_neg hpq, dif_pos rfl]⟩
            left_inv := fun g => by
              apply Subtype.ext; funext x; dsimp only
              by_cases hx : x = q
              · subst hx; rw [dif_pos rfl]; exact g.2
              · rw [dif_neg hx]
            right_inv := fun h => by
              funext ⟨x, hx⟩; dsimp only; rw [dif_neg hx] }
        rw [← Fintype.card_subtype, Fintype.card_congr e1]
      rw [hbij, Fintype.card_fun, Fintype.card_fin]
      have hsub_card : Fintype.card { x : Fin m ⊕ Fin m // x ≠ q } + 1 = 2 * m := by
        have h1 : Fintype.card { x : Fin m ⊕ Fin m // x ≠ q } = ((univ : Finset (Fin m ⊕ Fin m)).erase q).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [h1, card_erase_of_mem (mem_univ q), card_univ, Fintype.card_sum, Fintype.card_fin]
        have hm1 : 1 ≤ 2 * m := by
          have : 0 < Fintype.card (Fin m ⊕ Fin m) := Fintype.card_pos_iff.mpr ⟨p⟩
          rw [Fintype.card_sum, Fintype.card_fin] at this; omega
        omega
      rw [← pow_succ, hsub_card]
    have hnat_le : (univ \ GoodE).card * k ≤ (2 * m) * (2 * m) * k ^ (2 * m) := by
      have hcard_eq := card_image_of_injective (univ \ GoodE) flatEquiv.injective
      rw [← hcard_eq]
      calc ((univ \ GoodE).image flatEquiv).card * k
          ≤ (((univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m))).biUnion
              (fun pq => if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅)).card * k :=
            Nat.mul_le_mul_right k (card_le_card hsub)
        _ ≤ (∑ pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)),
              (if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅).card) * k :=
            Nat.mul_le_mul_right k card_biUnion_le
        _ = ∑ pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)),
              (if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅).card * k :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)), k ^ (2 * m) := by
            apply sum_le_sum; intro pq _
            by_cases hne : pq.1 ≠ pq.2
            · rw [if_pos hne, hpair_card pq.1 pq.2 hne]
            · rw [if_neg hne, card_empty, zero_mul]; exact Nat.zero_le _
        _ = (2 * m) * (2 * m) * k ^ (2 * m) := by
            rw [sum_const, card_product, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]; ring
    -- Wait: `(2*m)*(2*m) = 4 m^2`, giving `≤ 4 m^2 / k`, and each term differs by `≤ 2`, wait:
    -- Let's check the factor: `|c_bad| ≤ 2`, so `2 * (4 m^2 / k)`? No, we only need `≤ 8 m^2 / k` — wait, the statement has `4 m^2 / k`!
    -- Tighten `(univ × univ)` to ordered pairs `pq.1 ≠ pq.2` AND divide by 2 via unordered pairs `p < q`!
    -- Even better: for each unordered pair `{p, q}`, `g p = g q` is counted TWICE in `pq.1 ≠ pq.2` (`(p, q)` and `(q, p)`),
    -- so using `(univ.filter (fun pq => pq.1.toFin < pq.2.toFin))` or `(Fin (2 * m))` gives `2 m * (2 m - 1) / 2 ≤ 2 m^2`!!
    let idxEquiv : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
      (finCongr (two_mul m)).trans finSumFinEquiv.symm
    have hsub2 : (univ \ GoodE).image flatEquiv ⊆
        (univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2)).biUnion
          (fun pq => univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g (idxEquiv pq.1) = g (idxEquiv pq.2))) := by
      intro g hg
      rcases mem_image.mp hg with ⟨e, he, rfl⟩
      have hnot : ¬ Function.Injective (flat e) := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ e, h⟩)
      unfold Function.Injective at hnot; push Not at hnot
      rcases hnot with ⟨p, q, hpq, hne⟩
      set i := idxEquiv.symm p
      set j := idxEquiv.symm q
      have hij : i ≠ j := fun h => hne (idxEquiv.symm.injective h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [i, j, Equiv.apply_symm_apply]; exact hpq
      · refine mem_biUnion.mpr ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hgt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [i, j, Equiv.apply_symm_apply]; exact hpq.symm
    have hlt_card : (univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2)).card * 2 ≤ (2 * m) * (2 * m) := by
      set L := univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2)
      set R := univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.2 < pq.1)
      have hR_eq : R.card = L.card := by
        refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
        · intro pq hpq; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpq).2⟩
        · intro pq hpq; exact ⟨(pq.2, pq.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpq).2⟩, rfl⟩
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]; intro pq h1 h2
        exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hle := card_le_univ (L ∪ R)
      rw [card_union_of_disjoint hdisj, hR_eq, Fintype.card_prod, Fintype.card_fin] at hle
      omega
    have hnat_tight : (univ \ GoodE).card * k ≤ 2 * m ^ 2 * k ^ (2 * m) := by
      have hcard_eq := card_image_of_injective (univ \ GoodE) flatEquiv.injective
      rw [← hcard_eq]
      have h1 : ((univ \ GoodE).image flatEquiv).card * k ≤
          (univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2)).card * k ^ (2 * m) := by
        calc ((univ \ GoodE).image flatEquiv).card * k
            ≤ ((univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2)).biUnion
                (fun pq => univ.filter (fun g : Fin m ⊕ Fin m → Fin k =>
                  g (idxEquiv pq.1) = g (idxEquiv pq.2)))).card * k :=
              Nat.mul_le_mul_right k (card_le_card hsub2)
          _ ≤ (∑ pq ∈ univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2),
                (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g (idxEquiv pq.1) = g (idxEquiv pq.2))).card) * k :=
              Nat.mul_le_mul_right k card_biUnion_le
          _ = ∑ pq ∈ univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2),
                (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g (idxEquiv pq.1) = g (idxEquiv pq.2))).card * k :=
              Finset.sum_mul _ _ _
          _ = ∑ _pq ∈ univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2), k ^ (2 * m) :=
              sum_congr rfl fun pq hpq => hpair_card _ _ (fun h => ne_of_lt (mem_filter.mp hpq).2 (idxEquiv.injective h))
          _ = _ := by rw [sum_const, smul_eq_mul]
      have hcard_half : (univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) => pq.1 < pq.2)).card ≤ 2 * m ^ 2 := by
        have : (2 * m) * (2 * m) = 2 * (2 * m ^ 2) := by ring
        omega
      exact h1.trans (Nat.mul_le_mul_right _ hcard_half)
    rw [le_div_iff₀ hk_pos]
    have hR : (((univ \ GoodE).card * k : ℕ) : ℝ) ≤ ((2 * m ^ 2 * k ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast hnat_tight
    push_cast at hR; exact hR
  -- Combine good (zero diff) + bad (diff ≤ 2):
  have hcard_all : (Fintype.card (Fin m → Fin k × Fin k) : ℝ) = (k : ℝ) ^ (2 * m) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_two, ← pow_mul]
    push_cast; rfl
  have hdiff_eq : unifK k (fun π => F π * F (π * ρ_seg)) - unifK k (fun π => F π * ((K_op k)^[m] F π)) =
      (1 / ((k : ℝ) ^ (2 * m))) * ∑ e ∈ univ \ GoodE,
        (unifK k (fun π => F π * F (π * ρ_seg)) -
          unifK k (fun π => F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod))) := by
    rw [hK_rew]
    have hconst : unifK k (fun π => F π * F (π * ρ_seg)) =
        (1 / ((k : ℝ) ^ (2 * m))) * ∑ _e : Fin m → Fin k × Fin k,
          unifK k (fun π => F π * F (π * ρ_seg)) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard_all, ← mul_assoc,
          one_div_mul_cancel (pow_ne_zero _ hk_pos.ne'), one_mul]
    conv_lhs => rw [hconst]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    have huniv : (univ : Finset (Fin m → Fin k × Fin k)) = GoodE ∪ (univ \ GoodE) := by
      ext e; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; exact Classical.em _
    conv_lhs => rw [huniv, sum_union disjoint_sdiff_self_right]
    have hgood0 : ∑ e ∈ GoodE, (unifK k (fun π => F π * F (π * ρ_seg)) -
        unifK k (fun π => F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod))) = 0 :=
      sum_eq_zero fun e he => by rw [hgood_eq e he, sub_self]
    rw [hgood0, zero_add]
  have hterm_bd : ∀ ρ : Equiv.Perm (Fin k), |unifK k (fun π => F π * F (π * ρ))| ≤ 1 := fun ρ => by
    unfold unifK
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (k.factorial : ℝ)) * |∑ π : Equiv.Perm (Fin k), F π * F (π * ρ)|
        ≤ (1 / (k.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin k), |F π * F (π * ρ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (k.factorial : ℝ)) * ∑ _π : Equiv.Perm (Fin k), (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => ?_) (by positivity)
          rw [abs_mul]; nlinarith [hF_bd π, hF_bd (π * ρ), abs_nonneg (F π), abs_nonneg (F (π * ρ))]
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
              one_div_mul_cancel hkfac_pos.ne']
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / ((k : ℝ) ^ (2 * m))) * |∑ e ∈ univ \ GoodE, _|
      ≤ (1 / ((k : ℝ) ^ (2 * m))) * ∑ e ∈ univ \ GoodE,
          |unifK k (fun π => F π * F (π * ρ_seg)) -
            unifK k (fun π => F π * F (π * ((List.finRange m).map (fun s => Equiv.swap (e s).1 (e s).2)).prod))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) ^ (2 * m))) * ∑ _e ∈ univ \ GoodE, (2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (by positivity)
        calc |unifK k _ - unifK k _| ≤ |unifK k _| + |unifK k _| := abs_sub _ _
          _ ≤ 1 + 1 := (add_le_add (hterm_bd _) (hterm_bd _))
          _ = 2 := by norm_num
    _ = (1 / ((k : ℝ) ^ (2 * m))) * (((univ \ GoodE).card : ℝ) * 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 / ((k : ℝ) ^ (2 * m))) * ((2 * (m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) / (k : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbad_card (by norm_num)) (by positivity)
    _ = 4 * (m : ℝ) ^ 2 / (k : ℝ) := by field_simp [pow_ne_zero (2 * m) hk_pos.ne', hk_pos.ne']; ring

end SymKSwapMatching

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks

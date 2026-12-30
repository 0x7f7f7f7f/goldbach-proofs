import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.RefWalkTrajectories

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section RefWalkCylinderLower

/-! ## Section 1: Discretization Helpers & Bad-Event Bounds -/

private def tClampOf (j : ℕ) (u : ℚ) : ℝ :=
  min (j : ℝ) (max 0 (u : ℝ))

private def tFracOf (β : ℝ) (j : ℕ) (u : ℚ) : ℝ :=
  (tClampOf j u - (⌊tClampOf j u⌋₊ : ℝ)) * β

private lemma tFracOf_bounds {β : ℝ} (hβ : 0 < β) (j : ℕ) (u : ℚ) :
    0 ≤ tFracOf β j u ∧ tFracOf β j u < β := by
  have h0 : 0 ≤ tClampOf j u := le_min (Nat.cast_nonneg j) (le_max_left 0 _)
  have h1 : (⌊tClampOf j u⌋₊ : ℝ) ≤ tClampOf j u := Nat.floor_le h0
  have h2 : tClampOf j u < (⌊tClampOf j u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (tClampOf j u)
  dsimp only [tFracOf]; constructor <;> nlinarith

private def sOfSlice {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K) (j : ℕ) (u : ℚ) : Fin K :=
  if h : 0 < tFracOf β j u then
    ⟨⌊tFracOf β j u / (β / (K : ℝ))⌋₊, by
      have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hΔ_pos : 0 < β / (K : ℝ) := div_pos hβ hKrpos
      have hlt : tFracOf β j u / (β / (K : ℝ)) < (K : ℝ) := by
        rw [div_lt_iff₀ hΔ_pos, mul_div_cancel₀ β hKrpos.ne']
        exact (tFracOf_bounds hβ j u).2
      exact (Nat.floor_lt (div_nonneg (tFracOf_bounds hβ j u).1 hΔ_pos.le)).mpr hlt⟩
  else ⟨0, hK⟩

private def RwBadAdj {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (β : ℝ) (j K : ℕ) (s : Fin K) : Set Ξ :=
  let Δ := β / (K : ℝ)
  let t2 : ℝ := min β (((s.val + 2 : ℕ) : ℝ) * Δ)
  {ξ | 2 ≤ ∑ a : Fin j, ∑ e : RwDir d,
    (N e ((a.val : ℝ) * β + t2) ξ - N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)}

private def RwBadEnd {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (β : ℝ) (j K : ℕ) : Set Ξ :=
  let Δ := β / (K : ℝ)
  {ξ | ∃ a : Fin j, ∃ e : RwDir d,
    1 ≤ N e ((a.val : ℝ) * β + β) ξ - N e ((a.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ}

private def RwBadSamp {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) {β : ℝ} (hβ : 0 < β)
    {K : ℕ} (hK : 0 < K) (j : ℕ) (F : Finset ℚ) : Set Ξ :=
  let Δ := β / (K : ℝ)
  {ξ | ∃ u ∈ F, 0 < tFracOf β j u ∧ ∃ e : RwDir d,
    1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
        N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ}

private def ValidTrajSet {d : ℕ} {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K)
    (T : Finset (Lat d)) (x y : Lat d) (j R : ℕ) (F : Finset ℚ) (z : ℚ → Lat d) :
    Finset (Fin j → Fin K → Option (RwDir d)) :=
  Finset.univ.filter fun τ =>
    (∀ s : Fin K, (Finset.univ.filter (fun a : Fin j => (τ a s).isSome)).card ≤ 1) ∧
    trajJumpCount τ ≤ R ∧
    trajPos x τ (j - 1) K = y ∧
    (∀ a : Fin j, 0 < a.val → trajPos x τ a.val 0 ∉ T) ∧
    (∀ a b : Fin j, a ≠ b → ∀ s : Fin (K + 1),
      2 ≤ l1Dist (trajPos x τ a.val s.val) (trajPos x τ b.val s.val)) ∧
    (∀ u ∈ F,
      if 0 < tFracOf β j u then
        ∃ ha : ⌊tClampOf j u⌋₊ < j,
          τ ⟨⌊tClampOf j u⌋₊, ha⟩ (sOfSlice hβ hK j u) = none ∧
          trajPos x τ ⌊tClampOf j u⌋₊ (sOfSlice hβ hK j u).val = z u
      else
        (if ⌊tClampOf j u⌋₊ < j then trajPos x τ ⌊tClampOf j u⌋₊ 0 else y) = z u)

private def RwFollows {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (β : ℝ) {j K : ℕ}
    (τ : Fin j → Fin K → Option (RwDir d)) : Set Ξ :=
  let Δ := β / (K : ℝ)
  {ξ | ∀ (a : Fin j) (s : Fin K) (e : RwDir d),
    N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
      N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = if τ a s = some e then 1 else 0}

private lemma rw_pois_ge1_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas_N : ∀ e t, Measurable (N e t))
    (hPois_N : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (e : RwDir d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (ν {ξ | 1 ≤ N e b ξ - N e a ξ}).toReal ≤ b - a := by
  have h0 : (ν {ξ | N e b ξ - N e a ξ = 0}).toReal = Real.exp (-(b - a)) := by
    have h := hPois_N 1 (fun _ => e) (fun _ => a) (fun _ => b) (fun _ => 0)
      (fun _ => ⟨ha, hab⟩) (fun i₁ i₂ h => absurd (Subsingleton.elim i₁ i₂) h)
    simpa using h
  have hdisj : Disjoint {ξ | N e b ξ - N e a ξ = 0} {ξ | 1 ≤ N e b ξ - N e a ξ} := by
    rw [Set.disjoint_left]; intro ξ h1 h2; change N e b ξ - N e a ξ = 0 at h1; change 1 ≤ _ at h2; omega
  have hm1 : MeasurableSet {ξ | 1 ≤ N e b ξ - N e a ξ} :=
    measurableSet_le measurable_const ((hMeas_N e b).sub (hMeas_N e a))
  have hsum1 : (ν {ξ | N e b ξ - N e a ξ = 0}).toReal + (ν {ξ | 1 ≤ N e b ξ - N e a ξ}).toReal ≤ 1 := by
    have h1 : ν ({ξ | N e b ξ - N e a ξ = 0} ∪ {ξ | 1 ≤ N e b ξ - N e a ξ}) ≤ 1 := by
      rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    rw [measure_union hdisj hm1] at h1
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  linarith [Real.add_one_le_exp (-(b - a))]

private lemma rw_bad_discretization_bounds {d : ℕ} {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas_N : ∀ e t, Measurable (N e t))
    (hPois_N : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (j : ℕ) (F : Finset ℚ) :
    (ν (⋃ s : Fin K, RwBadAdj N β j K s)).toReal ≤ 16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * β ^ 2 / (K : ℝ) ∧
    (ν (RwBadEnd N β j K)).toReal ≤ 2 * (d : ℝ) * (j : ℝ) * β / (K : ℝ) ∧
    (ν (RwBadSamp N hβ hK j F)).toReal ≤ (F.card : ℝ) * (2 * (d : ℝ) * β) / (K : ℝ) := by
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set Δ : ℝ := β / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hβ hKrpos
  refine ⟨?_, ?_, ?_⟩
  · have heach : ∀ s : Fin K, (ν (RwBadAdj N β j K s)).toReal ≤ 16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * Δ ^ 2 := fun s => by
      let Q := Fintype.card (Fin j × RwDir d)
      let eqQ : Fin Q ≃ Fin j × RwDir d := (Fintype.equivFin _).symm
      set t2 : ℝ := min β (((s.val + 2 : ℕ) : ℝ) * Δ)
      have hs_lt_t2 : (s.val : ℝ) * Δ < t2 := lt_min
        (by dsimp only [Δ]; rw [mul_div_assoc', div_lt_iff₀ hKrpos]
            have : (s.val : ℝ) < (K : ℝ) := by exact_mod_cast s.isLt
            nlinarith)
        (mul_lt_mul_of_pos_right (by exact_mod_cast (show s.val < s.val + 2 by omega)) hΔ_pos)
      have ht2_len : t2 - (s.val : ℝ) * Δ ≤ 2 * Δ := by
        have h1 : t2 ≤ ((s.val + 2 : ℕ) : ℝ) * Δ := min_le_right _ _
        push_cast at h1; linarith
      let eQ : Fin Q → RwDir d := fun q => (eqQ q).2
      let aQ : Fin Q → ℝ := fun q => ((eqQ q).1.val : ℝ) * β + (s.val : ℝ) * Δ
      let bQ : Fin Q → ℝ := fun q => ((eqQ q).1.val : ℝ) * β + t2
      have hrew : RwBadAdj N β j K s = {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)} := by
        ext ξ; simp only [RwBadAdj, Set.mem_ofPred_eq]
        have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) =
            ∑ a : Fin j, ∑ e : RwDir d,
              (N e ((a.val : ℝ) * β + t2) ξ - N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) := by
          rw [Fintype.sum_equiv eqQ _ (fun p : Fin j × RwDir d =>
            N p.2 ((p.1.val : ℝ) * β + t2) ξ - N p.2 ((p.1.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) (fun _ => rfl),
            Fintype.sum_prod_type]
        rw [hsum]
      rw [hrew]
      have hbd := rw_poisson_sum_ge_two_le ν N hMeas_N hPois_N Q eQ aQ bQ
        (fun q => ⟨by positivity, by dsimp only [aQ, bQ]; linarith⟩)
        (fun q₁ q₂ hne heq => by
          have hne' : eqQ q₁ ≠ eqQ q₂ := fun h => hne (eqQ.injective h)
          have h1ne : (eqQ q₁).1.val ≠ (eqQ q₂).1.val := fun h => hne' (Prod.ext (Fin.ext h) heq)
          have ht2_β : t2 ≤ β := min_le_left _ _
          dsimp only [aQ, bQ]
          rcases lt_or_gt_of_ne h1ne with hlt | hgt
          · left; have : ((eqQ q₁).1.val : ℝ) + 1 ≤ ((eqQ q₂).1.val : ℝ) := by exact_mod_cast hlt
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.val) hΔ_pos.le]
          · right; have : ((eqQ q₂).1.val : ℝ) + 1 ≤ ((eqQ q₁).1.val : ℝ) := by exact_mod_cast hgt
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.val) hΔ_pos.le])
      have hsum_len : (∑ q : Fin Q, (bQ q - aQ q)) ≤ 4 * (d : ℝ) * (j : ℝ) * Δ := by
        have hcardQ : (Q : ℝ) = 2 * (d : ℝ) * (j : ℝ) := by
          dsimp only [Q, RwDir]; simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
        calc _ ≤ ∑ _q : Fin Q, (2 * Δ) := Finset.sum_le_sum fun q _ => by dsimp only [aQ, bQ]; linarith
          _ = (Q : ℝ) * (2 * Δ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 4 * (d : ℝ) * (j : ℝ) * Δ := by rw [hcardQ]; ring
      exact hbd.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun q _ => by dsimp only [aQ, bQ]; linarith) hsum_len 2).trans_eq (by ring))
    have h1 : (ν (⋃ s : Fin K, RwBadAdj N β j K s)).toReal ≤ ∑ s : Fin K, (ν (RwBadAdj N β j K s)).toReal := by
      have hts := ENNReal.toReal_mono
        (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _)
        (measure_iUnion_le (μ := ν) (RwBadAdj N β j K))
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at hts
    calc _ ≤ ∑ _s : Fin K, (16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * Δ ^ 2) := h1.trans (Finset.sum_le_sum fun s _ => heach s)
      _ = (K : ℝ) * (16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * (β / (K : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * β ^ 2 / (K : ℝ) := by field_simp [hKrpos.ne']
  · have hU : RwBadEnd N β j K = ⋃ p : Fin j × RwDir d,
        {ξ | 1 ≤ N p.2 ((p.1.val : ℝ) * β + β) ξ - N p.2 ((p.1.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ} := by
      ext ξ; simp [RwBadEnd, Δ]
    rw [hU]
    have h1 : (ν (⋃ p : Fin j × RwDir d,
          {ξ | 1 ≤ N p.2 ((p.1.val : ℝ) * β + β) ξ - N p.2 ((p.1.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ})).toReal ≤
        ∑ p : Fin j × RwDir d,
        (ν {ξ | 1 ≤ N p.2 ((p.1.val : ℝ) * β + β) ξ - N p.2 ((p.1.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ}).toReal := by
      have hts := ENNReal.toReal_mono
        (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _)
        (measure_iUnion_le (μ := ν) (fun p : Fin j × RwDir d =>
          {ξ | 1 ≤ N p.2 ((p.1.val : ℝ) * β + β) ξ - N p.2 ((p.1.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ}))
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at hts
    have hlen : β - ((K - 1 : ℕ) : ℝ) * Δ = Δ := by
      have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
      have hKΔ : (K : ℝ) * Δ = β := mul_div_cancel₀ β hKrpos.ne'
      nlinarith
    have hcard : (Fintype.card (Fin j × RwDir d) : ℝ) = 2 * (d : ℝ) * (j : ℝ) := by
      dsimp only [RwDir]; simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    calc _ ≤ ∑ _p : Fin j × RwDir d, Δ := h1.trans (Finset.sum_le_sum fun p _ => by
            have hb := rw_pois_ge1_le ν N hMeas_N hPois_N p.2
              (by positivity : 0 ≤ (p.1.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ)
              (by linarith : (p.1.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ < (p.1.val : ℝ) * β + β)
            linarith)
      _ = (Fintype.card (Fin j × RwDir d) : ℝ) * Δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (d : ℝ) * (j : ℝ) * β / (K : ℝ) := by rw [hcard]; dsimp only [Δ]; ring
  · have hsub : RwBadSamp N hβ hK j F ⊆ ⋃ u ∈ F, ⋃ e : RwDir d,
        {ξ | 1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
            N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ} := by
      intro ξ ⟨u, huF, _, e, he⟩; exact Set.mem_iUnion₂.mpr ⟨u, huF, Set.mem_iUnion.mpr ⟨e, he⟩⟩
    have h1 : (ν (RwBadSamp N hβ hK j F)).toReal ≤ ∑ u ∈ F, ∑ e : RwDir d,
        (ν {ξ | 1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
            N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ}).toReal := by
      have hmu : ν (RwBadSamp N hβ hK j F) ≤ ∑ u ∈ F, ∑ e : RwDir d,
          ν {ξ | 1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
            N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ} :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le F _).trans (Finset.sum_le_sum fun u _ => by
          have hle := measure_iUnion_le (μ := ν) (fun e : RwDir d =>
            {ξ | 1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
              N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ})
          rwa [tsum_fintype] at hle))
      have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _) hmu
      rw [ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _] at htr
      have hsum_eq : (∑ u ∈ F, (∑ e : RwDir d,
            ν {ξ | 1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
              N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ}).toReal) =
          ∑ u ∈ F, ∑ e : RwDir d,
            (ν {ξ | 1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
              N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ}).toReal :=
        Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => measure_ne_top ν _
      rwa [hsum_eq] at htr
    have hcardD : (Fintype.card (RwDir d) : ℝ) = 2 * (d : ℝ) := by
      dsimp only [RwDir]; simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    calc _ ≤ ∑ _u ∈ F, ∑ _e : RwDir d, Δ := h1.trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun e _ => by
            have hle := rw_pois_ge1_le ν N hMeas_N hPois_N e
              (by positivity : 0 ≤ (⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ)
              (by push_cast; linarith :
                (⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ <
                (⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ)
            have hdiff : ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) -
                ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) = Δ := by push_cast; ring
            exact hle.trans_eq hdiff)
      _ = (F.card : ℝ) * (2 * (d : ℝ) * β) / (K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardD]
          dsimp only [Δ]; ring

private lemma rwFollows_prob_eq {d : ℕ} {β : ℝ} (hβ : 0 < β) {j K : ℕ} (hK : 0 < K)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N : RwDir d → ℝ → Ξ → ℕ)
    (hPois_N : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (τ : Fin j → Fin K → Option (RwDir d)) :
    (ν (RwFollows N β τ)).toReal = Real.exp (-2 * (d : ℝ) * (j : ℝ) * β) * (β / (K : ℝ)) ^ (trajJumpCount τ) := by
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set Δ : ℝ := β / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hβ hKrpos
  let P := Fin j × Fin K × RwDir d
  let eqP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let eP : Fin (Fintype.card P) → RwDir d := fun i => (eqP i).2.2
  let aP : Fin (Fintype.card P) → ℝ := fun i => ((eqP i).1.val : ℝ) * β + ((eqP i).2.1.val : ℝ) * Δ
  let bP : Fin (Fintype.card P) → ℝ := fun i => ((eqP i).1.val : ℝ) * β + (((eqP i).2.1.val + 1 : ℕ) : ℝ) * Δ
  let kP : Fin (Fintype.card P) → ℕ := fun i => if τ (eqP i).1 (eqP i).2.1 = some (eqP i).2.2 then 1 else 0
  have hrew : RwFollows N β τ = {ξ | ∀ i, N (eP i) (bP i) ξ - N (eP i) (aP i) ξ = kP i} := by
    ext ξ; simp only [RwFollows, Set.mem_ofPred_eq]
    exact ⟨fun h i => h (eqP i).1 (eqP i).2.1 (eqP i).2.2,
      fun h a s e => by simpa [eP, aP, bP, kP] using h (eqP.symm (a, s, e))⟩
  rw [hrew]
  have hP := hPois_N (Fintype.card P) eP aP bP kP
    (fun i => ⟨by positivity, by dsimp only [aP, bP]; push_cast; linarith⟩)
    (fun i₁ i₂ hne heq => by
      have hpne : eqP i₁ ≠ eqP i₂ := fun h => hne (eqP.injective h)
      dsimp only [aP, bP]
      by_cases ha : (eqP i₁).1.val = (eqP i₂).1.val
      · have hsne : (eqP i₁).2.1.val ≠ (eqP i₂).2.1.val := fun hs =>
          hpne (Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hs) heq))
        rw [ha]
        rcases lt_or_gt_of_ne hsne with hlt | hgt
        · left; exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hΔ_pos.le) _
        · right; exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hΔ_pos.le) _
      · rcases lt_or_gt_of_ne ha with hlt | hgt
        · left
          have h1 : (((eqP i₁).2.1.val + 1 : ℕ) : ℝ) * Δ ≤ β := by
            have : (((eqP i₁).2.1.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (eqP i₁).2.1.isLt
            dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith
          have h2 : ((eqP i₁).1.val : ℝ) + 1 ≤ ((eqP i₂).1.val : ℝ) := by exact_mod_cast hlt
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (eqP i₂).2.1.val) hΔ_pos.le]
        · right
          have h1 : (((eqP i₂).2.1.val + 1 : ℕ) : ℝ) * Δ ≤ β := by
            have : (((eqP i₂).2.1.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (eqP i₂).2.1.isLt
            dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith
          have h2 : ((eqP i₂).1.val : ℝ) + 1 ≤ ((eqP i₁).1.val : ℝ) := by exact_mod_cast hgt
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (eqP i₁).2.1.val) hΔ_pos.le])
  rw [hP]
  have hlen : ∀ i, bP i - aP i = Δ := fun i => by dsimp only [aP, bP]; push_cast; ring
  have hfac : ∀ i, Real.exp (-Δ) * Δ ^ kP i / (Nat.factorial (kP i) : ℝ) = Real.exp (-Δ) * Δ ^ kP i := fun i => by
    dsimp only [kP]; split_ifs <;> simp
  simp_rw [hlen, hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum]
  have hcardP : (Fintype.card P : ℝ) * (-Δ) = -2 * (d : ℝ) * (j : ℝ) * β := by
    have hc : (Fintype.card P : ℝ) = 2 * (d : ℝ) * (j : ℝ) * (K : ℝ) := by
      dsimp only [P, RwDir]; simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    rw [hc]; dsimp only [Δ]; field_simp [hKrpos.ne']
  have hsumk : (∑ i : Fin (Fintype.card P), kP i) = trajJumpCount τ := by
    rw [Fintype.sum_equiv eqP _ (fun p : P => if τ p.1 p.2.1 = some p.2.2 then 1 else 0) (fun _ => rfl),
      Fintype.sum_prod_type]
    unfold trajJumpCount
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rcases Option.eq_none_or_eq_some (τ a s) with hτ | ⟨dir, hτ⟩
    · simp [hτ]
    · simp only [hτ, Option.isSome_some, ↓reduceIte]
      rw [Finset.sum_eq_single dir]
      · simp
      · intro e _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ dir) h
  rw [hcardP, hsumk]

/-! ## Section 2: `GoodCylR ⊆ Bad ∪ ⋃ τ ∈ ValidTraj, RwFollows τ` -/

private lemma rw_goodCyl_subset_validTraj {d : ℕ} {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K)
    {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ)
    (hZero_N : ∀ e ξ, N e 0 ξ = 0)
    (hMono_N : ∀ e ξ, Monotone (fun t => N e t ξ))
    (T : Finset (Lat d)) (x y : Lat d) (j R : ℕ) (hj : 1 ≤ j)
    (F : Finset ℚ) (z : ℚ → Lat d) :
    GoodBridge N T x y β j ∩ {ξ | ∀ u ∈ F, (recY N β ξ x j).2 u = z u} ∩
      {ξ | (∑ e : RwDir d, N e ((j : ℝ) * β) ξ) ≤ R} ⊆
    (⋃ s : Fin K, RwBadAdj N β j K s) ∪ RwBadEnd N β j K ∪ RwBadSamp N hβ hK j F ∪
      ⋃ τ ∈ ValidTrajSet hβ hK T x y j R F z, RwFollows N β τ := by
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set Δ : ℝ := β / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hβ hKrpos
  have hKΔ : (K : ℝ) * Δ = β := mul_div_cancel₀ β hKrpos.ne'
  intro ξ ⟨⟨⟨hy, havoid, hsep⟩, hcyl⟩, hTotR⟩
  by_cases h1 : ξ ∈ ⋃ s : Fin K, RwBadAdj N β j K s
  · exact Or.inl (Or.inl (Or.inl h1))
  by_cases h2 : ξ ∈ RwBadEnd N β j K
  · exact Or.inl (Or.inl (Or.inr h2))
  by_cases h3 : ξ ∈ RwBadSamp N hβ hK j F
  · exact Or.inl (Or.inr h3)
  right
  have hslice_le1 : ∀ s : Fin K, (∑ a : Fin j, ∑ e : RwDir d,
      (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
        N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) ≤ 1 := fun s => by
    have hnb : ¬ (2 ≤ ∑ a : Fin j, ∑ e : RwDir d,
        (N e ((a.val : ℝ) * β + min β (((s.val + 2 : ℕ) : ℝ) * Δ)) ξ -
          N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) := fun h => h1 (Set.mem_iUnion.mpr ⟨s, h⟩)
    have hle_t2 : ((s.val + 1 : ℕ) : ℝ) * Δ ≤ min β (((s.val + 2 : ℕ) : ℝ) * Δ) := le_min
      (by have : ((s.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast s.isLt
          dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.val + 1 ≤ s.val + 2 by omega)) hΔ_pos.le)
    have hmono_s : (∑ a : Fin j, ∑ e : RwDir d,
          (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
            N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) ≤
        ∑ a : Fin j, ∑ e : RwDir d,
          (N e ((a.val : ℝ) * β + min β (((s.val + 2 : ℕ) : ℝ) * Δ)) ξ -
            N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ =>
        Nat.sub_le_sub_right (hMono_N e ξ (add_le_add le_rfl hle_t2)) _
    omega
  let τ : Fin j → Fin K → Option (RwDir d) := fun a s =>
    if h : ∃ e : RwDir d, N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
        N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = 1
    then some (Classical.choose h) else none
  have hRwF_Δ : ∀ (a : Fin j) (s : Fin K) (e : RwDir d),
      N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
        N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = if τ a s = some e then 1 else 0 := fun a s e => by
    have hsum1 := hslice_le1 s
    have hle_ae : N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
        N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ ≤ 1 := by
      have h_in := Finset.single_le_sum (f := fun e' : RwDir d =>
        N e' ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
          N e' ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      have h_out := Finset.single_le_sum (f := fun a' : Fin j => ∑ e' : RwDir d,
        (N e' ((a'.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
          N e' ((a'.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    dsimp only [τ]
    by_cases hex : ∃ e' : RwDir d, N e' ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
        N e' ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = 1
    · simp only [hex, ↓reduceDIte, Option.some.injEq]
      set e0 := Classical.choose hex
      have he0 : N e0 ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
          N e0 ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = 1 := Classical.choose_spec hex
      by_cases he : e0 = e
      · subst he; simp only [↓reduceIte]; exact he0
      · simp only [eq_false he, ite_false]
        have hpair : (N e0 ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e0 ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) +
            (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) ≤ 1 := by
          have h_out := Finset.single_le_sum (f := fun a' : Fin j => ∑ e' : RwDir d,
            (N e' ((a'.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e' ((a'.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({e0, e} : Finset (RwDir d))) (t := Finset.univ)
            (f := fun e' : RwDir d =>
              N e' ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
                N e' ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)
            (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair he] at hsub; omega
        omega
    · simp only [hex, ↓reduceDIte, reduceCtorEq, ite_false]
      push Not at hex; have := hex e; omega
  have hRwF : ξ ∈ RwFollows N β τ := hRwF_Δ
  have hPosEq : ∀ (a : ℕ), a < j → ∀ s : ℕ, s ≤ K →
      trajPos x τ a s = rwPos N x ξ ((a : ℝ) * β + (s : ℝ) * Δ) := by
    intro a
    induction a with
    | zero =>
      intro h0 s; induction s with
      | zero => intro _; simp [trajPos, rwPos_zero hZero_N]
      | succ s ih =>
        intro hsK
        set sf : Fin K := ⟨s, Nat.lt_of_succ_le hsK⟩
        rw [trajPos_succ_slice x τ ⟨0, h0⟩ sf, ih (Nat.le_of_succ_le hsK)]
        have hstep := rwPos_sub_eq_rwStep hMono_N x ξ (a := (0 : ℝ) * β + (s : ℝ) * Δ)
          (b := (0 : ℝ) * β + ((s + 1 : ℕ) : ℝ) * Δ) (by push_cast; linarith)
        funext i
        have hi := congr_fun hstep i
        have ht := hRwF_Δ ⟨0, h0⟩ sf (i, true); have hf := hRwF_Δ ⟨0, h0⟩ sf (i, false)
        dsimp only [sf] at ht hf; rw [Nat.cast_zero] at ht hf
        simp only [Pi.sub_apply, rwStep, ht, hf] at hi
        cases hτ : τ ⟨0, h0⟩ sf with
        | none => rw [hτ] at hi; simp at hi ⊢; linarith
        | some dir =>
          rw [hτ] at hi
          rcases dir with ⟨di, db⟩
          simp only [rwDirVec, Pi.add_apply] at hi ⊢
          by_cases hdi : i = di <;> cases db <;> simp [hdi, eq_comm] at hi ⊢ <;> linarith
    | succ a iha =>
      intro ha s; induction s with
      | zero =>
        intro _
        have hK_a := iha (Nat.lt_of_succ_lt ha) K le_rfl
        rw [trajPos_next_strand, hK_a, hKΔ]
        congr 1; push_cast; ring
      | succ s ihs =>
        intro hsK
        set sf : Fin K := ⟨s, Nat.lt_of_succ_le hsK⟩
        rw [trajPos_succ_slice x τ ⟨a + 1, ha⟩ sf, ihs (Nat.le_of_succ_le hsK)]
        have hstep := rwPos_sub_eq_rwStep hMono_N x ξ (a := ((a + 1 : ℕ) : ℝ) * β + (s : ℝ) * Δ)
          (b := ((a + 1 : ℕ) : ℝ) * β + ((s + 1 : ℕ) : ℝ) * Δ) (by push_cast; linarith)
        funext i
        have hi := congr_fun hstep i
        have ht := hRwF_Δ ⟨a + 1, ha⟩ sf (i, true); have hf := hRwF_Δ ⟨a + 1, ha⟩ sf (i, false)
        dsimp only [sf] at ht hf
        simp only [Pi.sub_apply, rwStep, ht, hf] at hi
        cases hτ : τ ⟨a + 1, ha⟩ sf with
        | none => rw [hτ] at hi; simp at hi ⊢; linarith
        | some dir =>
          rw [hτ] at hi
          rcases dir with ⟨di, db⟩
          simp only [rwDirVec, Pi.add_apply] at hi ⊢
          by_cases hdi : i = di <;> cases db <;> simp [hdi, eq_comm] at hi ⊢ <;> linarith
  have hτ_valid : τ ∈ ValidTrajSet hβ hK T x y j R F z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      have hsum_eq : (Finset.univ.filter (fun a : Fin j => (τ a s).isSome)).card =
          ∑ a : Fin j, ∑ e : RwDir d,
            (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [hRwF_Δ a s]
        rcases Option.eq_none_or_eq_some (τ a s) with hτ | ⟨dir, hτ⟩
        · rw [hτ]; simp
        · rw [hτ]; simp only [Option.isSome_some, ↓reduceIte]
          rw [Finset.sum_eq_single dir]
          · simp
          · intro e _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ dir) h
      rw [hsum_eq]; exact hslice_le1 s
    · have htele : ∀ e : RwDir d, (∑ a : Fin j, ∑ s : Fin K,
          (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
            N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) = N e ((j : ℝ) * β) ξ := fun e => by
        have hinner : ∀ a : Fin j, (∑ s : Fin K,
            (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) =
            N e (((a.val + 1 : ℕ) : ℝ) * β) ξ - N e ((a.val : ℝ) * β) ξ := fun a => by
          have hK_tele : ∀ m : ℕ, m ≤ K →
              (∑ s ∈ Finset.range m,
                (N e ((a.val : ℝ) * β + (((s + 1 : ℕ) : ℝ) * Δ)) ξ -
                  N e ((a.val : ℝ) * β + (s : ℝ) * Δ) ξ)) =
              N e ((a.val : ℝ) * β + (m : ℝ) * Δ) ξ - N e ((a.val : ℝ) * β) ξ := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              rw [Finset.sum_range_succ, ihm (Nat.le_of_succ_le hm)]
              have hm1 := hMono_N e ξ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hΔ_pos.le) :
                (a.val : ℝ) * β ≤ (a.val : ℝ) * β + (m : ℝ) * Δ)
              have hm2 := hMono_N e ξ (show (a.val : ℝ) * β + (m : ℝ) * Δ ≤
                (a.val : ℝ) * β + ((m + 1 : ℕ) : ℝ) * Δ by push_cast; linarith)
              dsimp only at hm1 hm2; omega
          rw [Fin.sum_univ_eq_sum_range (fun s => N e ((a.val : ℝ) * β + (((s + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e ((a.val : ℝ) * β + (s : ℝ) * Δ) ξ) K, hK_tele K le_rfl, hKΔ]
          congr 2; push_cast; ring
        simp_rw [hinner]
        have hJ_tele : ∀ m : ℕ,
            (∑ a ∈ Finset.range m, (N e (((a + 1 : ℕ) : ℝ) * β) ξ - N e ((a : ℝ) * β) ξ)) =
            N e ((m : ℝ) * β) ξ := by
          intro m; induction m with
          | zero => simp [hZero_N]
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            have hm := hMono_N e ξ (show (m : ℝ) * β ≤ ((m + 1 : ℕ) : ℝ) * β by push_cast; linarith)
            dsimp only at hm; omega
        rw [Fin.sum_univ_eq_sum_range (fun a => N e (((a + 1 : ℕ) : ℝ) * β) ξ - N e ((a : ℝ) * β) ξ) j]
        exact hJ_tele j
      have htc_eq : trajJumpCount τ = ∑ e : RwDir d, N e ((j : ℝ) * β) ξ := by
        unfold trajJumpCount
        have h1 : ∀ a : Fin j, ∀ s : Fin K, (if (τ a s).isSome then 1 else 0) =
            ∑ e : RwDir d, (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
              N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) := fun a s => by
          simp_rw [hRwF_Δ a s]
          rcases Option.eq_none_or_eq_some (τ a s) with hτ | ⟨dir, hτ⟩
          · rw [hτ]; simp
          · rw [hτ]; simp only [Option.isSome_some, ↓reduceIte]
            rw [Finset.sum_eq_single dir]
            · simp
            · intro e _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ dir) h
        simp_rw [h1]
        have h2 : (∑ a : Fin j, ∑ s : Fin K, ∑ e : RwDir d,
              (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
                N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) =
            ∑ e : RwDir d, ∑ a : Fin j, ∑ s : Fin K,
              (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
                N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) := by
          have hs1 : (∑ a : Fin j, ∑ s : Fin K, ∑ e : RwDir d,
                (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
                  N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) =
              ∑ a : Fin j, ∑ e : RwDir d, ∑ s : Fin K,
                (N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
                  N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hs1, Finset.sum_comm]
        rw [h2]
        exact Finset.sum_congr rfl fun e _ => htele e
      rw [htc_eq]; exact hTotR
    · rw [hPosEq (j - 1) (by omega) K le_rfl, hKΔ]
      have heq : ((j - 1 : ℕ) : ℝ) * β + β = (j : ℝ) * β := by
        have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
        nlinarith
      rw [heq]; exact hy
    · intro a ha0
      rw [hPosEq a.val a.isLt 0 (Nat.zero_le _)]
      simpa using havoid a.val ha0 a.isLt
    · intro a b hab s
      rw [hPosEq a.val a.isLt s.val (Nat.lt_succ_iff.mp s.isLt),
        hPosEq b.val b.isLt s.val (Nat.lt_succ_iff.mp s.isLt)]
      wlog hlt : a.val < b.val generalizing a b
      · rw [l1Dist_symm]; exact this b a hab.symm (by omega)
      by_cases hs0 : s.val = 0
      · rw [hs0]; simpa using hsep a.val b.val hlt b.isLt 0 le_rfl hβ.le
      · by_cases hsK : s.val = K
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (show ((K - 1 : ℕ) : ℝ) * Δ < β by
              have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
              nlinarith)
          have hconst_end : ∀ c : Fin j,
              rwPos N x ξ ((c.val : ℝ) * β + (s.val : ℝ) * Δ) = rwPos N x ξ ((c.val : ℝ) * β + (q : ℝ)) := fun c => by
            rw [hsK, hKΔ]; funext i; simp only [rwPos]
            have hne_end : ∀ e : RwDir d, N e ((c.val : ℝ) * β + β) ξ = N e ((c.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ := fun e => by
              have hnb : ¬ (1 ≤ N e ((c.val : ℝ) * β + β) ξ - N e ((c.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ) ξ) :=
                fun h => h2 ⟨c, e, h⟩
              have hm := hMono_N e ξ (show (c.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ ≤ (c.val : ℝ) * β + β by linarith)
              dsimp only at hm; omega
            have h1t := hMono_N (i, true) ξ (show (c.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ ≤ (c.val : ℝ) * β + (q : ℝ) by linarith)
            have h2t := hMono_N (i, true) ξ (show (c.val : ℝ) * β + (q : ℝ) ≤ (c.val : ℝ) * β + β by linarith)
            have h1f := hMono_N (i, false) ξ (show (c.val : ℝ) * β + ((K - 1 : ℕ) : ℝ) * Δ ≤ (c.val : ℝ) * β + (q : ℝ) by linarith)
            have h2f := hMono_N (i, false) ξ (show (c.val : ℝ) * β + (q : ℝ) ≤ (c.val : ℝ) * β + β by linarith)
            dsimp only at h1t h2t h1f h2f
            have et := hne_end (i, true); have ef := hne_end (i, false)
            have : N (i, true) ((c.val : ℝ) * β + β) ξ = N (i, true) ((c.val : ℝ) * β + (q : ℝ)) ξ := by omega
            have : N (i, false) ((c.val : ℝ) * β + β) ξ = N (i, false) ((c.val : ℝ) * β + (q : ℝ)) ξ := by omega
            omega
          rw [hconst_end a, hconst_end b]
          exact hsep a.val b.val hlt b.isLt q (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (K - 1)) hΔ_pos.le]) hq2.le
        · have hs_ltK : s.val < K := by omega
          set sm1 : Fin K := ⟨s.val - 1, by omega⟩
          have hnb : ¬ (2 ≤ ∑ c : Fin j, ∑ e : RwDir d,
              (N e ((c.val : ℝ) * β + min β (((sm1.val + 2 : ℕ) : ℝ) * Δ)) ξ -
                N e ((c.val : ℝ) * β + (sm1.val : ℝ) * Δ) ξ)) := fun h => h1 (Set.mem_iUnion.mpr ⟨sm1, h⟩)
          have ht2_eq : min β (((sm1.val + 2 : ℕ) : ℝ) * Δ) = ((s.val + 1 : ℕ) : ℝ) * Δ := by
            have hsm2 : sm1.val + 2 = s.val + 1 := by dsimp only [sm1]; omega
            rw [hsm2]; exact min_eq_right (by
              have : ((s.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hs_ltK
              dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith)
          have hsum_adj : (∑ c : Fin j, ∑ e : RwDir d,
              (N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ - N e ((c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ) ξ)) +
              (∑ c : Fin j, ∑ e : RwDir d,
                (N e ((c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ - N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) ≤ 1 := by
            rw [← Finset.sum_add_distrib]
            have hcomb : (∑ c : Fin j, ((∑ e : RwDir d,
                  (N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ - N e ((c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ) ξ)) +
                (∑ e : RwDir d,
                  (N e ((c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ - N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)))) =
                ∑ c : Fin j, ∑ e : RwDir d,
                  (N e ((c.val : ℝ) * β + min β (((sm1.val + 2 : ℕ) : ℝ) * Δ)) ξ -
                    N e ((c.val : ℝ) * β + (sm1.val : ℝ) * Δ) ξ) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← Finset.sum_add_distrib, ht2_eq]
              refine Finset.sum_congr rfl fun e _ => ?_
              have hm1 := hMono_N e ξ (show (c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ ≤
                (c.val : ℝ) * β + (s.val : ℝ) * Δ by
                  have : ((s.val - 1 : ℕ) : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast Nat.sub_le _ _
                  nlinarith)
              have hm2 := hMono_N e ξ (show (c.val : ℝ) * β + (s.val : ℝ) * Δ ≤
                (c.val : ℝ) * β + ((s.val + 1 : ℕ) : ℝ) * Δ by push_cast; linarith)
              dsimp only [sm1] at hm1 hm2 ⊢; omega
            rw [hcomb]; omega
          rcases (show (∑ c : Fin j, ∑ e : RwDir d,
                (N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ - N e ((c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ) ξ)) = 0 ∨
              (∑ c : Fin j, ∑ e : RwDir d,
                (N e ((c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ - N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)) = 0 by omega)
            with hleft0 | hright0
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (mul_lt_mul_of_pos_right (by exact_mod_cast (show s.val - 1 < s.val by omega) :
                ((s.val - 1 : ℕ) : ℝ) < (s.val : ℝ)) hΔ_pos)
            have hconst : ∀ c : Fin j,
                rwPos N x ξ ((c.val : ℝ) * β + (s.val : ℝ) * Δ) = rwPos N x ξ ((c.val : ℝ) * β + (q : ℝ)) := fun c => by
              funext i; simp only [rwPos]
              have hzero : ∀ e : RwDir d, N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ -
                  N e ((c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ) ξ = 0 := fun e => by
                have h1 := Finset.single_le_sum (f := fun e' : RwDir d =>
                  N e' ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ - N e' ((c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ) ξ)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
                have h2 := Finset.single_le_sum (f := fun c' : Fin j => ∑ e' : RwDir d,
                  (N e' ((c'.val : ℝ) * β + (s.val : ℝ) * Δ) ξ - N e' ((c'.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ) ξ))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
                omega
              have hm1t := hMono_N (i, true) ξ (by linarith : (c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ ≤ (c.val : ℝ) * β + (q : ℝ))
              have hm2t := hMono_N (i, true) ξ (by linarith : (c.val : ℝ) * β + (q : ℝ) ≤ (c.val : ℝ) * β + (s.val : ℝ) * Δ)
              have hm1f := hMono_N (i, false) ξ (by linarith : (c.val : ℝ) * β + ((s.val - 1 : ℕ) : ℝ) * Δ ≤ (c.val : ℝ) * β + (q : ℝ))
              have hm2f := hMono_N (i, false) ξ (by linarith : (c.val : ℝ) * β + (q : ℝ) ≤ (c.val : ℝ) * β + (s.val : ℝ) * Δ)
              dsimp only at hm1t hm2t hm1f hm2f
              have et := hzero (i, true); have ef := hzero (i, false)
              have : N (i, true) ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = N (i, true) ((c.val : ℝ) * β + (q : ℝ)) ξ := by omega
              have : N (i, false) ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = N (i, false) ((c.val : ℝ) * β + (q : ℝ)) ξ := by omega
              omega
            rw [hconst a, hconst b]
            have hqβ : (q : ℝ) ≤ β := hq2.le.trans (by
              have : (s.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast hs_ltK.le
              dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith)
            exact hsep a.val b.val hlt b.isLt q (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (s.val - 1)) hΔ_pos.le]) hqβ
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self s.val :
                (s.val : ℝ) < ((s.val + 1 : ℕ) : ℝ)) hΔ_pos)
            have hconst : ∀ c : Fin j,
                rwPos N x ξ ((c.val : ℝ) * β + (s.val : ℝ) * Δ) = rwPos N x ξ ((c.val : ℝ) * β + (q : ℝ)) := fun c => by
              funext i; simp only [rwPos]
              have hzero : ∀ e : RwDir d, N e ((c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
                  N e ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = 0 := fun e => by
                have h1 := Finset.single_le_sum (f := fun e' : RwDir d =>
                  N e' ((c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ - N e' ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
                have h2 := Finset.single_le_sum (f := fun c' : Fin j => ∑ e' : RwDir d,
                  (N e' ((c'.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ - N e' ((c'.val : ℝ) * β + (s.val : ℝ) * Δ) ξ))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
                omega
              have hm1t := hMono_N (i, true) ξ (by linarith : (c.val : ℝ) * β + (s.val : ℝ) * Δ ≤ (c.val : ℝ) * β + (q : ℝ))
              have hm2t := hMono_N (i, true) ξ (by linarith : (c.val : ℝ) * β + (q : ℝ) ≤ (c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ))
              have hm1f := hMono_N (i, false) ξ (by linarith : (c.val : ℝ) * β + (s.val : ℝ) * Δ ≤ (c.val : ℝ) * β + (q : ℝ))
              have hm2f := hMono_N (i, false) ξ (by linarith : (c.val : ℝ) * β + (q : ℝ) ≤ (c.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ))
              dsimp only at hm1t hm2t hm1f hm2f
              have et := hzero (i, true); have ef := hzero (i, false)
              have : N (i, true) ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = N (i, true) ((c.val : ℝ) * β + (q : ℝ)) ξ := by omega
              have : N (i, false) ((c.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = N (i, false) ((c.val : ℝ) * β + (q : ℝ)) ξ := by omega
              omega
            rw [hconst a, hconst b]
            have hqβ : (q : ℝ) ≤ β := hq2.le.trans (by
              have : ((s.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hs_ltK
              dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith)
            exact hsep a.val b.val hlt b.isLt q (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.val) hΔ_pos.le]) hqβ
    · intro u huF
      have hzu : rwPos N x ξ (tClampOf j u * β) = z u := hcyl u huF
      by_cases htf : 0 < tFracOf β j u
      · simp only [eq_true htf, ite_true]
        have hfloor_lt : ⌊tClampOf j u⌋₊ < j := by
          have hle_j : tClampOf j u ≤ (j : ℝ) := min_le_left _ _
          have hne_j : tClampOf j u ≠ (j : ℝ) := fun heq => by
            dsimp only [tFracOf] at htf; rw [heq, Nat.floor_natCast, sub_self, zero_mul] at htf; linarith
          have hlt_j : tClampOf j u < (j : ℝ) := lt_of_le_of_ne hle_j hne_j
          exact (Nat.floor_lt (le_min (Nat.cast_nonneg j) (le_max_left 0 _))).mpr hlt_j
        have hquiet_u : ∀ e : RwDir d,
            N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
              N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ = 0 := fun e => by
          have hnb : ¬ (1 ≤ N e ((⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ) ξ -
              N e ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ) :=
            fun h => h3 ⟨u, huF, htf, e, h⟩
          omega
        refine ⟨hfloor_lt, ?_, ?_⟩
        · cases hτu : τ ⟨⌊tClampOf j u⌋₊, hfloor_lt⟩ (sOfSlice hβ hK j u) with
          | none => rfl
          | some dir =>
            have h1 := hRwF_Δ ⟨⌊tClampOf j u⌋₊, hfloor_lt⟩ (sOfSlice hβ hK j u) dir
            rw [hτu] at h1; simp only [↓reduceIte] at h1
            have h0 := hquiet_u dir; omega
        · rw [hPosEq ⌊tClampOf j u⌋₊ hfloor_lt (sOfSlice hβ hK j u).val (sOfSlice hβ hK j u).isLt.le, ← hzu]
          have htu_eq : tClampOf j u * β = (⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u := by dsimp only [tFracOf]; ring
          rw [htu_eq]
          have hs_ge : ((sOfSlice hβ hK j u).val : ℝ) * Δ ≤ tFracOf β j u := by
            dsimp only [sOfSlice]; simp only [htf, ↓reduceDIte]
            exact (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg (tFracOf_bounds hβ j u).1 hΔ_pos.le))
          have hs_lt : tFracOf β j u < (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ := by
            dsimp only [sOfSlice]; simp only [htf, ↓reduceDIte]; push_cast
            exact (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
          funext i; simp only [rwPos]
          have hm1t := hMono_N (i, true) ξ (by linarith : (⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ ≤ (⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u)
          have hm2t := hMono_N (i, true) ξ (by linarith : (⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u ≤ (⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ)
          have hm1f := hMono_N (i, false) ξ (by linarith : (⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ ≤ (⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u)
          have hm2f := hMono_N (i, false) ξ (by linarith : (⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u ≤ (⌊tClampOf j u⌋₊ : ℝ) * β + (((sOfSlice hβ hK j u).val + 1 : ℕ) : ℝ) * Δ)
          dsimp only at hm1t hm2t hm1f hm2f
          have et := hquiet_u (i, true); have ef := hquiet_u (i, false)
          have : N (i, true) ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ = N (i, true) ((⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u) ξ := by omega
          have : N (i, false) ((⌊tClampOf j u⌋₊ : ℝ) * β + ((sOfSlice hβ hK j u).val : ℝ) * Δ) ξ = N (i, false) ((⌊tClampOf j u⌋₊ : ℝ) * β + tFracOf β j u) ξ := by omega
          omega
      · simp only [eq_false htf, ite_false]
        have htf0 : tFracOf β j u = 0 := le_antisymm (not_lt.mp htf) (tFracOf_bounds hβ j u).1
        have htc_eq : tClampOf j u = (⌊tClampOf j u⌋₊ : ℝ) := by
          dsimp only [tFracOf] at htf0
          have h := mul_eq_zero.mp htf0 |>.resolve_right hβ.ne'
          linarith
        by_cases hfl : ⌊tClampOf j u⌋₊ < j
        · simp only [eq_true hfl, ite_true]
          rw [hPosEq ⌊tClampOf j u⌋₊ hfl 0 (Nat.zero_le _), Nat.cast_zero, zero_mul, add_zero, ← htc_eq, hzu]
        · simp only [eq_false hfl, ite_false]
          have hfl_eq : ⌊tClampOf j u⌋₊ = j := by
            have hle : ⌊tClampOf j u⌋₊ ≤ j := by
              rw [← Nat.cast_le (α := ℝ), ← htc_eq]; exact min_le_left _ _
            omega
          rw [← hzu, htc_eq, hfl_eq]; exact hy.symm
  exact Set.mem_iUnion₂.mpr ⟨τ, hτ_valid, hRwF⟩

/-! ## Section 3: `(⋃ τ ∈ ValidTraj, BellsFollow τ) \ NullΩ ⊆ RealCyl` -/

private def BadPiAt {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (π : ℝ → Ω → Equiv.Perm (Lat d)) (t : ℝ) : Set Ω :=
  {ω | ¬ (∀ x' y', π t ω x' = y' ↔
    (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x') (a, y') ∧
      ∀ e, frozenTouches e y' → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))}

private lemma bells_validTraj_subset_realCyl {d : ℕ} {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K)
    {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (T : Finset (Lat d)) (x y : Lat d) (j R : ℕ) (hj : 1 ≤ j)
    (F : Finset ℚ) (z : ℚ → Lat d) :
    (⋃ τ ∈ ValidTrajSet hβ hK T x y j R F z, BellsFollow bells β x τ) \
      (BadPiAt bells π 0 ∪ BadPiAt bells π β ∪ ⋃ u ∈ F, BadPiAt bells π (tFracOf β j u)) ⊆
    {ω | (0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
        ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T) ∧
      (∀ u ∈ F, (recX π β ω x j).2 u = z u)} := by
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set Δ : ℝ := β / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hβ hKrpos
  have hKΔ : (K : ℝ) * Δ = β := mul_div_cancel₀ β hKrpos.ne'
  rintro ω ⟨hU, hnotNull⟩
  rcases Set.mem_iUnion₂.mp hU with ⟨τ, hτV, hωτ⟩
  rcases (Finset.mem_filter.mp hτV).2 with ⟨hAtMost1, _, hEnd, hAvoid, hSep, hSamp⟩
  have hπ0 : ∀ x' y', π 0 ω x' = y' ↔
      (∃ a : ℝ, a ≤ 0 ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x') (a, y') ∧
        ∀ e, frozenTouches e y' → ∀ u ∈ bells e ω, u ≤ 0 → u ≤ a) := by
    by_contra h; exact hnotNull (Or.inl (Or.inl h))
  have hπβ : ∀ x' y', π β ω x' = y' ↔
      (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x') (a, y') ∧
        ∀ e, frozenTouches e y' → ∀ u ∈ bells e ω, u ≤ β → u ≤ a) := by
    by_contra h; exact hnotNull (Or.inl (Or.inr h))
  have hπF : ∀ u ∈ F, ∀ x' y', π (tFracOf β j u) ω x' = y' ↔
      (∃ a : ℝ, a ≤ tFracOf β j u ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x') (a, y') ∧
        ∀ e, frozenTouches e y' → ∀ w ∈ bells e ω, w ≤ tFracOf β j u → w ≤ a) := fun u huF => by
    by_contra h; exact hnotNull (Or.inr (Set.mem_iUnion₂.mpr ⟨u, huF, h⟩))
  have hπ0_id : ∀ x' : Lat d, π 0 ω x' = x' := fun x' =>
    (hπ0 x' x').mpr ⟨0, le_rfl, Relation.ReflTransGen.refl, fun _ _ _ _ hw0 => hw0⟩
  have hπβ_strand : ∀ a : Fin j, π β ω (trajPos x τ a.val 0) = trajPos x τ a.val K := fun a => by
    obtain ⟨t_last, ht_le, hpath, hq⟩ := BellsFollow_strand_witness hβ hK x τ hAtMost1 hSep hωτ a K le_rfl
    rw [hKΔ] at ht_le hq
    exact (hπβ _ _).mpr ⟨t_last, ht_le, hpath, hq⟩
  have horbit_eq : ∀ k : ℕ, k < j → Nat.iterate (π β ω : Lat d → Lat d) k x = trajPos x τ k 0 := by
    intro k; induction k with
    | zero => intro _; simp [trajPos]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hk),
        hπβ_strand ⟨k, Nat.lt_of_succ_lt hk⟩, trajPos_next_strand]
  have horbit_j : Nat.iterate (π β ω : Lat d → Lat d) j x = y := by
    have h1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
    rw [h1, Function.iterate_succ_apply', horbit_eq (j - 1) (by omega),
      hπβ_strand ⟨j - 1, by omega⟩, hEnd]
  refine ⟨⟨by omega, horbit_j, fun k hk0 hkj => ?_⟩, fun u huF => ?_⟩
  · rw [horbit_eq k hkj]; exact hAvoid ⟨k, hkj⟩ hk0
  · dsimp only [recX]
    have hsu := hSamp u huF
    by_cases htf : 0 < tFracOf β j u
    · simp only [eq_true htf, ite_true] at hsu
      rcases hsu with ⟨ha, hτ_none, hpos_z⟩
      change π (tFracOf β j u) ω (Nat.iterate (π β ω : Lat d → Lat d) ⌊tClampOf j u⌋₊ x) = z u
      rw [horbit_eq ⌊tClampOf j u⌋₊ ha, ← hpos_z]
      set sf := sOfSlice hβ hK j u
      obtain ⟨t_last, ht_le, hpath, hq⟩ :=
        BellsFollow_strand_witness hβ hK x τ hAtMost1 hSep hωτ ⟨⌊tClampOf j u⌋₊, ha⟩ sf.val sf.isLt.le
      have hs_ge : (sf.val : ℝ) * Δ ≤ tFracOf β j u := by
        dsimp only [sf, sOfSlice]; simp only [htf, ↓reduceDIte]
        exact (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg (tFracOf_bounds hβ j u).1 hΔ_pos.le))
      have hs_lt : tFracOf β j u < ((sf.val + 1 : ℕ) : ℝ) * Δ := by
        dsimp only [sf, sOfSlice]; simp only [htf, ↓reduceDIte]; push_cast
        exact (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
      have hq_tu : ∀ e, frozenTouches e (trajPos x τ ⌊tClampOf j u⌋₊ sf.val) →
          ∀ w ∈ bells e ω, w ≤ tFracOf β j u → w ≤ t_last := fun e hte w hw hw_le => by
        by_cases hws : w ≤ (sf.val : ℝ) * Δ
        · exact hq e hte w hw hws
        · push Not at hws
          have hnotR : e ∉ trajRingEdges x τ sf := by
            intro hr; rcases Finset.mem_biUnion.mp hr with ⟨b, _, hb⟩
            cases hτb : τ b sf with
            | none => simp [hτb] at hb
            | some dir =>
              simp only [hτb, Finset.mem_singleton] at hb; subst hb
              have hba : b ≠ ⟨⌊tClampOf j u⌋₊, ha⟩ := fun heq => by subst heq; rw [hτ_none] at hτb; cases hτb
              have hd1 := hSep b ⟨⌊tClampOf j u⌋₊, ha⟩ hba ⟨sf.val, Nat.lt_succ_of_lt sf.isLt⟩
              have hd2 := hSep b ⟨⌊tClampOf j u⌋₊, ha⟩ hba ⟨sf.val + 1, Nat.succ_lt_succ sf.isLt⟩
              rw [trajPos_succ_slice x τ b sf, hτb, trajPos_succ_slice x τ ⟨⌊tClampOf j u⌋₊, ha⟩ sf, hτ_none] at hd2
              exact not_touches_of_l1Dist_ge_two hd1 hd2 hte
          have he_all : e ∈ trajAllEdges x τ sf :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨⌊tClampOf j u⌋₊, ha⟩, Finset.mem_univ _, by
              simp only [hτ_none]; exact (mem_incidentEdges_iff _ _).mpr hte⟩, hnotR⟩)
          have hc0 : clockCount bells e ((sf.val : ℝ) * Δ) (((sf.val + 1 : ℕ) : ℝ) * Δ) ω = 0 := by
            rw [hωτ sf e he_all]; simp [hnotR]
          have hpos : 0 < clockCount bells e ((sf.val : ℝ) * Δ) (((sf.val + 1 : ℕ) : ℝ) * Δ) ω :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hws, hw_le.trans hs_lt.le⟩⟩
          omega
      exact (hπF u huF _ _).mpr ⟨t_last, ht_le.trans hs_ge, hpath, hq_tu⟩
    · simp only [eq_false htf, ite_false] at hsu
      have htf0 : tFracOf β j u = 0 := le_antisymm (not_lt.mp htf) (tFracOf_bounds hβ j u).1
      change π (tFracOf β j u) ω (Nat.iterate (π β ω : Lat d → Lat d) ⌊tClampOf j u⌋₊ x) = z u
      rw [htf0, hπ0_id]
      by_cases hfl : ⌊tClampOf j u⌋₊ < j
      · simp only [eq_true hfl, ite_true] at hsu
        rw [horbit_eq ⌊tClampOf j u⌋₊ hfl, hsu]
      · simp only [eq_false hfl, ite_false] at hsu
        have htc_eq : tClampOf j u = (⌊tClampOf j u⌋₊ : ℝ) := by
          dsimp only [tFracOf] at htf0
          linarith [mul_eq_zero.mp htf0 |>.resolve_right hβ.ne']
        have hfl_eq : ⌊tClampOf j u⌋₊ = j := by
          have hle : ⌊tClampOf j u⌋₊ ≤ j := by rw [← Nat.cast_le (α := ℝ), ← htc_eq]; exact min_le_left _ _
          omega
        rw [hfl_eq, horbit_j, hsu]

/-! ## Section 4: Main Cylinder Lower Bound `γ(cyl) ≤ μ_real(cyl)` -/

/-- **Direct Cylinder Lower Bound (`γ(cyl) ≤ μ_real(cyl)`)**:
For any `j ≥ 1`, finite `F : Finset ℚ`, and target `z : ℚ → Lat d`,
the `GoodBridge` cylinder probability under `ν` is at most the real interchange cylinder probability under `μ`. -/
theorem gamma_cyl_le_real_cyl {d : ℕ} (_hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (_hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas_bells : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois_bells : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hπ_spec : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
          ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas_N : ∀ e t, Measurable (N e t))
    (hZero_N : ∀ e ξ, N e 0 ξ = 0)
    (hMono_N : ∀ e ξ, Monotone (fun t => N e t ξ))
    (hPois_N : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (T : Finset (Lat d)) (x y : Lat d) (j : ℕ) (hj : 1 ≤ j)
    (F : Finset ℚ) (z : ℚ → Lat d) :
    (ν (GoodBridge N T x y β j ∩ {ξ | ∀ u ∈ F, (recY N β ξ x j).2 u = z u})).toReal ≤
      (μ {ω | (0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
          ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T) ∧
        (∀ u ∈ F, (recX π β ω x j).2 u = z u)}).toReal := by
  set GoodCyl : Set Ξ := GoodBridge N T x y β j ∩ {ξ | ∀ u ∈ F, (recY N β ξ x j).2 u = z u}
  set RealCyl : Set Ω := {ω | (0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
      ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T) ∧
    (∀ u ∈ F, (recX π β ω x j).2 u = z u)}
  set NullΩ : Set Ω := BadPiAt bells π 0 ∪ BadPiAt bells π β ∪ ⋃ u ∈ F, BadPiAt bells π (tFracOf β j u)
  have hNull_zero : μ NullΩ = 0 := by
    have h0 : μ (BadPiAt bells π 0) = 0 := hπ_spec 0 le_rfl hβ.le
    have hβ0 : μ (BadPiAt bells π β) = 0 := hπ_spec β hβ.le le_rfl
    have hF0 : μ (⋃ u ∈ F, BadPiAt bells π (tFracOf β j u)) = 0 := by
      have hrew : (⋃ u ∈ F, BadPiAt bells π (tFracOf β j u)) =
          ⋃ u ∈ (F : Set ℚ), BadPiAt bells π (tFracOf β j u) := by ext ω; simp
      rw [hrew, measure_biUnion_null_iff (Finset.countable_toSet F)]
      intro u _; exact hπ_spec (tFracOf β j u) (tFracOf_bounds hβ j u).1 (tFracOf_bounds hβ j u).2.le
    have hle : μ NullΩ ≤ μ (BadPiAt bells π 0) + μ (BadPiAt bells π β) +
        μ (⋃ u ∈ F, BadPiAt bells π (tFracOf β j u)) :=
      (measure_union_le (BadPiAt bells π 0 ∪ BadPiAt bells π β) _).trans
        (add_le_add (measure_union_le (BadPiAt bells π 0) (BadPiAt bells π β)) le_rfl)
    rw [h0, hβ0, hF0, add_zero, add_zero] at hle
    exact le_antisymm hle zero_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Step 1: Truncate total jumps to `≤ R`:
  let TotJumps : Ξ → ℕ := fun ξ => ∑ e : RwDir d, N e ((j : ℝ) * β) ξ
  have hTail_R : ∃ R : ℕ, (ν {ξ | R < TotJumps ξ}).toReal < ε / 4 := by
    let Tail : ℕ → Set Ξ := fun R => {ξ | R < TotJumps ξ}
    have hmT : ∀ R : ℕ, MeasurableSet (Tail R) := fun R =>
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun e _ => hMeas_N e ((j : ℝ) * β))
    have hAnti : Antitone Tail := fun a b hab ξ hξ => lt_of_le_of_lt hab hξ
    have hEmpty : (⋂ R : ℕ, Tail R) = ∅ := by
      ext ξ; simp only [Set.mem_iInter, Tail, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      push Not; exact ⟨TotJumps ξ, le_rfl⟩
    have hTend := tendsto_measure_iInter_atTop (μ := ν) (s := Tail)
      (fun R => (hmT R).nullMeasurableSet) hAnti ⟨0, measure_ne_top ν _⟩
    rw [hEmpty, measure_empty] at hTend
    have hTendR : Filter.Tendsto (fun R => (ν (Tail R)).toReal) Filter.atTop (nhds 0) := by
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hTend
      rwa [ENNReal.toReal_zero] at hcomp
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hTendR.eventually (gt_mem_nhds (by linarith : 0 < ε / 4)))
    exact ⟨R, hR R le_rfl⟩
  obtain ⟨R, hR_prob⟩ := hTail_R
  set GoodCylR : Set Ξ := GoodCyl ∩ {ξ | TotJumps ξ ≤ R}
  have hTrunc : (ν GoodCyl).toReal ≤ (ν GoodCylR).toReal + ε / 4 := by
    have hsub : GoodCyl ⊆ GoodCylR ∪ {ξ | R < TotJumps ξ} := fun ξ hξ => by
      by_cases hle : TotJumps ξ ≤ R
      · exact Or.inl ⟨hξ, hle⟩
      · exact Or.inr (Nat.lt_of_not_ge hle)
    have h1 : ν GoodCyl ≤ ν GoodCylR + ν {ξ | R < TotJumps ξ} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h2
    linarith
  -- Step 2: Choose large `K ≥ 4`:
  set C_badK : ℝ := (16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * β ^ 2 + 2 * (d : ℝ) * (j : ℝ) * β +
    (F.card : ℝ) * (2 * (d : ℝ) * β) + 2 * (d : ℝ) * (R : ℝ) * β) + 1
  have hCbadK_pos : 0 < C_badK := by positivity
  obtain ⟨K_raw, hKraw⟩ := exists_nat_gt (4 * C_badK / ε)
  set K : ℕ := max 4 K_raw
  have hKpos : 0 < K := by omega
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  set Δ : ℝ := β / (K : ℝ)
  have hCbad_divK : C_badK / (K : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hKrpos]
    have h1 : 4 * C_badK < ε * (K_raw : ℝ) := by have := (div_lt_iff₀ hε).mp hKraw; linarith
    have h2 : (K_raw : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 4 K_raw
    nlinarith
  obtain ⟨hBadAdj_le, hBadEnd_le, hBadSamp_le⟩ := rw_bad_discretization_bounds hβ hKpos ν N hMeas_N hPois_N j F
  set ValidTraj := ValidTrajSet hβ hKpos T x y j R F z
  have hCoverΞ := rw_goodCyl_subset_validTraj hβ hKpos N hZero_N hMono_N T x y j R hj F z
  have hInclΩ := bells_validTraj_subset_realCyl hβ hKpos bells π T x y j R hj F z
  set S_tr : ℝ := ∑ τ ∈ ValidTraj, Real.exp (-2 * (d : ℝ) * (j : ℝ) * β) * Δ ^ (trajJumpCount τ)
  have hGoodR_le : (ν GoodCylR).toReal ≤ S_tr + ε / 4 := by
    have hmu : ν GoodCylR ≤ ν (⋃ s : Fin K, RwBadAdj N β j K s) + ν (RwBadEnd N β j K) +
        ν (RwBadSamp N hβ hKpos j F) + ∑ τ ∈ ValidTraj, ν (RwFollows N β τ) :=
      (measure_mono hCoverΞ).trans ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
        (measure_biUnion_finset_le ValidTraj (RwFollows N β))))
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩,
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩) hmu
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
        measure_ne_top _ _⟩) (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htr
    have hsum_eq : (∑ τ ∈ ValidTraj, (ν (RwFollows N β τ)).toReal) = S_tr :=
      Finset.sum_congr rfl fun τ _ => rwFollows_prob_eq hβ hKpos ν N hPois_N τ
    rw [hsum_eq] at htr
    have hbad_sum : 16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * β ^ 2 / (K : ℝ) +
        2 * (d : ℝ) * (j : ℝ) * β / (K : ℝ) + (F.card : ℝ) * (2 * (d : ℝ) * β) / (K : ℝ) ≤
        C_badK / (K : ℝ) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hKrpos.le
      dsimp only [C_badK]; linarith [show 0 ≤ 2 * (d : ℝ) * (R : ℝ) * β by positivity]
    linarith
  have hmBF : ∀ τ : Fin j → Fin K → Option (RwDir d), MeasurableSet (BellsFollow bells β x τ) := fun τ => by
    have hrew : BellsFollow bells β x τ =
        ⋂ s : Fin K, ⋂ e ∈ trajAllEdges x τ s,
          {ω | clockCount bells e ((s.val : ℝ) * Δ) (((s.val + 1 : ℕ) : ℝ) * Δ) ω =
            if e ∈ trajRingEdges x τ s then 1 else 0} := by ext ω; simp [BellsFollow, Δ]
    rw [hrew]
    exact MeasurableSet.iInter fun s => MeasurableSet.biInter (Finset.countable_toSet _) fun e _ =>
      measurableSet_clockCount_eq hMeas_bells e _ _ _
  have hDisjΩ : Set.PairwiseDisjoint (ValidTraj : Set (Fin j → Fin K → Option (RwDir d)))
      (BellsFollow bells β x) := fun τ₁ h1 τ₂ h2 hne => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨o1, _, _, _, s1, _⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨o2, _, _, _, s2, _⟩
    exact BellsFollow_pairwiseDisjoint bells x τ₁ τ₂ o1 s1 o2 s2 hne
  have hReal_ge : Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ) * S_tr ≤ (μ RealCyl).toReal := by
    have hmu1 : μ (⋃ τ ∈ ValidTraj, BellsFollow bells β x τ) ≤ μ RealCyl := by
      have h1 : μ ((⋃ τ ∈ ValidTraj, BellsFollow bells β x τ) \ NullΩ) ≤ μ RealCyl := measure_mono hInclΩ
      rw [measure_sdiff_null hNull_zero] at h1
      exact h1
    rw [measure_biUnion_finset hDisjΩ (fun τ _ => hmBF τ)] at hmu1
    have htr := ENNReal.toReal_mono (measure_ne_top μ RealCyl) hmu1
    rw [ENNReal.toReal_sum fun _ _ => measure_ne_top μ _] at htr
    dsimp only [S_tr]; rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun τ hτ => ?_).trans htr
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hone, hM_le, _, _, _, _⟩
    have hexp_mono : Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ) ≤ Real.exp (-2 * (d : ℝ) * (trajJumpCount τ : ℝ) * Δ) := by
      refine Real.exp_le_exp.mpr ?_
      have hMR : (trajJumpCount τ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hM_le
      have h2dΔ : 0 ≤ 2 * (d : ℝ) * Δ := by
        have hΔ_nn : 0 ≤ Δ := div_nonneg hβ.le hKrpos.le
        positivity
      nlinarith only [hMR, h2dΔ]
    exact (mul_le_mul_of_nonneg_right hexp_mono (by positivity)).trans
      (BellsFollow_prob_ge hβ hKpos μ bells hPois_bells x τ hone)
  have hStr_le1 : S_tr ≤ 1 := by
    have hdisjR : Set.PairwiseDisjoint (ValidTraj : Set (Fin j → Fin K → Option (RwDir d))) (RwFollows N β) := by
      intro τ₁ _ τ₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      apply hne; funext a s
      cases hτ1 : τ₁ a s with
      | none =>
        cases hτ2 : τ₂ a s with
        | none => rfl
        | some e2 =>
          have e_1 := h1 a s e2; have e_2 := h2 a s e2
          rw [hτ1] at e_1; rw [hτ2] at e_2
          simp only [reduceCtorEq, ↓reduceIte] at e_1 e_2; omega
      | some e1 =>
        have e_1 := h1 a s e1; have e_2 := h2 a s e1
        rw [hτ1] at e_1; simp only [↓reduceIte] at e_1
        cases hτ2 : τ₂ a s with
        | none => rw [hτ2] at e_2; simp only [reduceCtorEq, ite_false] at e_2; omega
        | some e2 =>
          rw [hτ2] at e_2; simp only [Option.some.injEq] at e_2
          by_cases he : e2 = e1
          · rw [he]
          · simp only [eq_false he, ite_false] at e_2; omega
    have hmR : ∀ τ : Fin j → Fin K → Option (RwDir d), MeasurableSet (RwFollows N β τ) := fun τ => by
      have hrew : RwFollows N β τ = ⋂ a : Fin j, ⋂ s : Fin K, ⋂ e : RwDir d,
          {ξ | N e ((a.val : ℝ) * β + (((s.val + 1 : ℕ) : ℝ) * Δ)) ξ -
            N e ((a.val : ℝ) * β + (s.val : ℝ) * Δ) ξ = if τ a s = some e then 1 else 0} := by ext ξ; simp [RwFollows, Δ]
      rw [hrew]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun s => MeasurableSet.iInter fun e =>
        ((hMeas_N e _).sub (hMeas_N e _)) (MeasurableSet.singleton _)
    have hmu : ν (⋃ τ ∈ ValidTraj, RwFollows N β τ) ≤ 1 := by
      rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    rw [measure_biUnion_finset hdisjR fun τ _ => hmR τ] at hmu
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hmu
    rw [ENNReal.toReal_one, ENNReal.toReal_sum fun _ _ => measure_ne_top ν _] at htr
    have hsum_eq : (∑ τ ∈ ValidTraj, (ν (RwFollows N β τ)).toReal) = S_tr :=
      Finset.sum_congr rfl fun τ _ => rwFollows_prob_eq hβ hKpos ν N hPois_N τ
    rwa [hsum_eq] at htr
  have hexp_gap : 1 - Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ) ≤ ε / 4 := by
    have h1 : 1 - Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ) ≤ 2 * (d : ℝ) * (R : ℝ) * Δ := by
      linarith [Real.add_one_le_exp (-2 * (d : ℝ) * (R : ℝ) * Δ)]
    have h2 : 2 * (d : ℝ) * (R : ℝ) * Δ ≤ C_badK / (K : ℝ) := by
      dsimp only [Δ]; rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hKrpos.le
      dsimp only [C_badK]; linarith [show 0 ≤ 16 * (d : ℝ) ^ 2 * (j : ℝ) ^ 2 * β ^ 2 +
        2 * (d : ℝ) * (j : ℝ) * β + (F.card : ℝ) * (2 * (d : ℝ) * β) by positivity]
    linarith
  have hgap_mul : S_tr - Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ) * S_tr ≤ ε / 4 := by
    have hΔ_nn : 0 ≤ Δ := div_nonneg hβ.le hKrpos.le
    have hnonpos : -2 * (d : ℝ) * (R : ℝ) * Δ ≤ 0 := by
      have hpos : 0 ≤ 2 * (d : ℝ) * (R : ℝ) * Δ := by positivity
      linarith
    calc S_tr - Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ) * S_tr
        = (1 - Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ)) * S_tr := by ring
      _ ≤ (1 - Real.exp (-2 * (d : ℝ) * (R : ℝ) * Δ)) * 1 :=
          mul_le_mul_of_nonneg_left hStr_le1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hnonpos))
      _ ≤ ε / 4 := by linarith
  linarith

end RefWalkCylinderLower

end TothCapstone

end

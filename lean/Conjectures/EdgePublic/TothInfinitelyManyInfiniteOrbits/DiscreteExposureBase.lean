import Mathlib
import Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation
import Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits.DiscreteNetwork

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteExposure

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Exposure of Cycles Avoiding `allPins T` -/

def blockedV (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K)) :
    Finset (Fin (nVert d L K)) :=
  Finset.univ.filter (fun v : Fin (nVert d L K) =>
    decide (∀ k ∈ Finset.range (nVert d L K + 1),
      ((fun z => netPerm d L K hd b z)^[k]) v ∉ allPins d L K T))

def usedSw (hd : 0 < d) (B : Finset (Fin (nVert d L K))) : Finset (Fin (nSw d L K)) :=
  Finset.univ.filter (fun j : Fin (nSw d L K) =>
    decide (swA d L K hd j ∈ B ∨ swB d L K hd j ∈ B))

def exposureBits (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K)) :
    Finset (Fin (nVert d L K)) × Finset (Fin (nSw d L K) × Bool) :=
  (blockedV d L K hd T b, (usedSw d L K hd (blockedV d L K hd T b)).image (fun j => (j, b j)))

def exposureCfg (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) :=
  exposureBits d L K hd T (cfgEquiv d L K ω)

def blockedAt (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (ℓ : Fin (nS d L K + 1)) : Finset (Tor d L) :=
  Finset.univ.filter (fun v : Tor d L =>
    vEquiv d L K (Sum.inl (ℓ, v)) ∈ blockedV d L K hd T (cfgEquiv d L K ω))

def blockedSlice (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) (k : Fin K) :
    Finset (Tor d L) :=
  blockedAt d L K hd T ω ⟨k.val * nE d L, by
    have : k.val * nE d L < K * nE d L := Nat.mul_lt_mul_of_pos_right k.isLt (nE_pos d L hd)
    unfold nS; omega⟩

/-- Whether edge-switch `ℓ` is exposed (touches `blockedV`). -/
def isExposedEdge (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) (ℓ : Fin (nS d L K)) : Prop :=
  swEquiv d L K (Sum.inl ℓ) ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω))

/-- Whether slice `k` has NO exposed ON edge-switch. -/
def isQuietSlice (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) (k : Fin K) : Prop :=
  ∀ ℓ : Fin (nS d L K), k.val * nE d L ≤ ℓ.val → ℓ.val < (k.val + 1) * nE d L →
    isExposedEdge d L K hd T ω ℓ → ω.1 ℓ = false

/-- Total number of exposed ON edge-switches (depends only on `exposureCfg`). -/
def exposedOnCount (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) : ℕ :=
  (Finset.univ.filter (fun ℓ : Fin (nS d L K) =>
    isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true)).card

lemma orbit_period_le {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card α ∧ σ^[p] x = x := by
  have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card α + 1) => σ^[i.val] x) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i1, i2, heq, hne⟩
  wlog hlt : i1.val < i2.val generalizing i1 i2
  · exact this i2 i1 heq.symm hne.symm (by omega)
  refine ⟨i2.val - i1.val, by omega, by omega, ?_⟩
  have hadd : i1.val + (i2.val - i1.val) = i2.val := by omega
  rw [← hadd, Function.iterate_add_apply] at heq
  exact (σ.bijective.1.iterate i1.val) heq.symm

lemma perm_iter_avoid_iff {α : Type*} [Fintype α] (σ : Equiv.Perm α) (P : Finset α) (x : α) :
    (∀ k ∈ Finset.range (Fintype.card α + 1), σ^[k] x ∉ P) ↔ (∀ k : ℕ, σ^[k] x ∉ P) := by
  constructor
  · intro h k
    obtain ⟨p, hp0, hple, hpx⟩ := orbit_period_le σ x
    have hpow : ∀ m : ℕ, σ^[p * m] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hpx]
    have hmod : σ^[k] x = σ^[k % p] x := by
      have hdiv : k = k % p + p * (k / p) := by rw [add_comm]; exact (Nat.div_add_mod k p).symm
      conv_lhs => rw [hdiv, Function.iterate_add_apply, hpow]
    rw [hmod]
    have hlt : k % p < Fintype.card α + 1 := lt_of_lt_of_le (Nat.mod_lt k hp0) (by omega)
    exact h (k % p) (Finset.mem_range.mpr hlt)
  · intro h k _; exact h k

lemma mem_blockedV_iff (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K))
    (z : Fin (nVert d L K)) :
    z ∈ blockedV d L K hd T b ↔
      ∀ k : ℕ, (netPerm d L K hd b)^[k] z ∉ allPins d L K T := by
  unfold blockedV
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
  have h := perm_iter_avoid_iff (netPerm d L K hd b) (allPins d L K T) z
  simpa [Fintype.card_fin] using h

lemma blockedV_apply_iff (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K))
    (z : Fin (nVert d L K)) :
    netPerm d L K hd b z ∈ blockedV d L K hd T b ↔ z ∈ blockedV d L K hd T b := by
  rw [mem_blockedV_iff, mem_blockedV_iff]
  constructor
  · intro h k
    cases k with
    | zero =>
      obtain ⟨p, hp0, _, hpx⟩ := orbit_period_le (netPerm d L K hd b) z
      have h1 : (netPerm d L K hd b)^[p - 1] (netPerm d L K hd b z) = z := by
        rw [← Function.iterate_succ_apply (netPerm d L K hd b)]
        have hp1 : (p - 1).succ = p := by omega
        rw [hp1, hpx]
      simpa [h1] using h (p - 1)
    | succ k =>
      have hk := h k
      rwa [← Function.iterate_succ_apply (netPerm d L K hd b)] at hk
  · intro h k
    have hk := h (k + 1)
    rwa [Function.iterate_succ_apply (netPerm d L K hd b)] at hk

lemma blockedV_disjoint_allPins (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K)) :
    Disjoint (blockedV d L K hd T b) (allPins d L K T) := by
  rw [Finset.disjoint_left]
  intro z hz hP
  exact (mem_blockedV_iff d L K hd T b z).mp hz 0 hP

lemma blockedSlice_subset_avoidSetE (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (k : Fin K) :
    blockedSlice d L K hd T ω k ⊆ avoidSetE d L K hd ω k := by
  intro x hx
  unfold blockedSlice blockedAt at hx
  have h1 := (mem_blockedV_iff d L K hd T (cfgEquiv d L K ω) _).mp (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r haux => ?_⟩
  exact h1 r (Finset.subset_union_left haux)

lemma blockedAt_last_eq_zero (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L)) (ω : Cfg d L K) :
    blockedAt d L K hd T ω (Fin.last (nS d L K)) = blockedAt d L K hd T ω 0 := by
  ext v
  unfold blockedAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    have hstep := (blockedV_apply_iff d L K hd T (cfgEquiv d L K ω) _).mpr hv
    rw [netPerm_apply_seam d L K hd hL ω v] at hstep
    cases hpin : ω.2 v
    · simpa [hpin] using hstep
    · simp only [hpin, ↓reduceIte] at hstep
      exact absurd ((mem_auxPins_iff d L K _).mpr ⟨v, rfl⟩)
        (fun ha => Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T _) hstep
          (Finset.subset_union_left ha))
  · intro hv
    cases hpin : ω.2 v
    · have hstep := netPerm_apply_seam d L K hd hL ω v
      simp only [hpin, Bool.false_eq_true, ↓reduceIte] at hstep
      exact (blockedV_apply_iff d L K hd T (cfgEquiv d L K ω) _).mp (hstep.symm ▸ hv)
    · have haux := netPerm_apply_aux d L K hd hL ω v
      simp only [hpin, ↓reduceIte] at haux
      have hauxB : vEquiv d L K (Sum.inr v) ∈ blockedV d L K hd T (cfgEquiv d L K ω) :=
        (blockedV_apply_iff d L K hd T (cfgEquiv d L K ω) _).mp (haux.symm ▸ hv)
      exact absurd ((mem_auxPins_iff d L K _).mpr ⟨v, rfl⟩)
        (fun ha => Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T _) hauxB
          (Finset.subset_union_left ha))

lemma blockedAt_succ_iff (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (ℓ : Fin (nS d L K)) (v : Tor d L) :
    layerSwap d L K hd ω.1 ℓ v ∈ blockedAt d L K hd T ω ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ ↔
      v ∈ blockedAt d L K hd T ω ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
  unfold blockedAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← netPerm_apply_layer d L K hd hL ω ℓ v]
  exact blockedV_apply_iff d L K hd T (cfgEquiv d L K ω) _

lemma isExposedEdge_iff (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) (ℓ : Fin (nS d L K)) :
    isExposedEdge d L K hd T ω ℓ ↔
      (edgeAt d L K hd ℓ).1 ∈ blockedAt d L K hd T ω ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ ∨
      torTip (edgeAt d L K hd ℓ) ∈ blockedAt d L K hd T ω ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
  unfold isExposedEdge usedSw blockedAt
  simp [swA, swB]

lemma blockedAt_succ_of_not_exposed (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (ℓ : Fin (nS d L K)) (hnot : ¬ isExposedEdge d L K hd T ω ℓ) :
    blockedAt d L K hd T ω ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ =
      blockedAt d L K hd T ω ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
  rw [isExposedEdge_iff] at hnot
  push Not at hnot
  ext v
  have hiff := blockedAt_succ_iff d L K hd hL T ω ℓ ((layerSwap d L K hd ω.1 ℓ).symm v)
  simp only [Equiv.apply_symm_apply] at hiff
  rw [hiff]
  unfold layerSwap
  cases ω.1 ℓ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [↓reduceIte, Equiv.symm_swap]
    by_cases hv1 : v = (edgeAt d L K hd ℓ).1
    · subst hv1; simp [Equiv.swap_apply_left, hnot.1, hnot.2]
    · by_cases hv2 : v = torTip (edgeAt d L K hd ℓ)
      · subst hv2; simp [Equiv.swap_apply_right, hnot.1, hnot.2]
      · simp [Equiv.swap_apply_of_ne_of_ne hv1 hv2]

lemma disjoint_T_blockedAt_zero (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K) :
    Disjoint T (blockedAt d L K hd T ω 0) := by
  rw [Finset.disjoint_left]
  intro x hxT hxB
  unfold blockedAt at hxB
  have h1 := (Finset.mem_filter.mp hxB).2
  have hP : vEquiv d L K (Sum.inl (0, x)) ∈ allPins d L K T :=
    (mem_allPins_layer_iff d L K T 0 x).mpr ⟨rfl, hxT⟩
  exact Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T _) h1 hP

lemma pinSw_mem_usedSw_iff (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (v : Tor d L) :
    swEquiv d L K (Sum.inr v) ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω)) ↔
      v ∈ blockedAt d L K hd T ω 0 := by
  rw [← blockedAt_last_eq_zero d L K hd hL T ω]
  unfold usedSw blockedAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, swA, swB,
    Equiv.symm_apply_apply]
  have haux : vEquiv d L K (Sum.inr v) ∉ blockedV d L K hd T (cfgEquiv d L K ω) := fun hB =>
    Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T _) hB
      (Finset.subset_union_left ((mem_auxPins_iff d L K _).mpr ⟨v, rfl⟩))
  simp [haux]

/-! ## Section 2: Layer Transition Matrices `layerMat`, `matRange`, `cycleMat`, and `Umat` -/

def swapMat (e : TorEdge d L) : Matrix (Tor d L) (Tor d L) ℝ :=
  fun i j => if Equiv.swap e.1 (torTip e) j = i then 1 else 0

omit [NeZero L] in
lemma swapMat_symm (e : TorEdge d L) : (swapMat d L e).transpose = swapMat d L e := by
  ext i j
  simp only [Matrix.transpose_apply, swapMat]
  have hiff : Equiv.swap e.1 (torTip e) i = j ↔ Equiv.swap e.1 (torTip e) j = i := by
    constructor <;> intro h <;> rw [← h, Equiv.swap_apply_self]
  exact if_congr hiff rfl rfl

omit [NeZero L] in
lemma swapMat_nonneg (e : TorEdge d L) (i j : Tor d L) : 0 ≤ swapMat d L e i j := by
  unfold swapMat; split_ifs <;> norm_num

lemma swapMat_col_sum (e : TorEdge d L) (j : Tor d L) : ∑ i : Tor d L, swapMat d L e i j = 1 := by
  unfold swapMat; simp

lemma swapMat_row_sum (e : TorEdge d L) (i : Tor d L) : ∑ j : Tor d L, swapMat d L e i j = 1 := by
  rw [← swapMat_col_sum d L e i]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congr_fun (congr_fun (swapMat_symm d L e) j) i
  simpa [Matrix.transpose_apply] using this

def layerMat (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) : Matrix (Tor d L) (Tor d L) ℝ :=
  if isExposedEdge d L K hd T ω₀ ℓ then
    if ω₀.1 ℓ then swapMat d L (edgeAt d L K hd ℓ) else (1 : Matrix (Tor d L) (Tor d L) ℝ)
  else
    (1 - pE) • (1 : Matrix (Tor d L) (Tor d L) ℝ) + pE • swapMat d L (edgeAt d L K hd ℓ)

lemma layerMat_symm (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) :
    (layerMat d L K hd pE T ω₀ ℓ).transpose = layerMat d L K hd pE T ω₀ ℓ := by
  unfold layerMat
  split_ifs
  · exact swapMat_symm d L _
  · exact Matrix.transpose_one
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, swapMat_symm]

lemma layerMat_nonneg (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (ℓ : Fin (nS d L K)) (i j : Tor d L) :
    0 ≤ layerMat d L K hd pE T ω₀ ℓ i j := by
  unfold layerMat
  split_ifs
  · exact swapMat_nonneg d L _ i j
  · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have h1 : 0 ≤ (1 - pE) * (if i = j then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> norm_num)
    have h2 : 0 ≤ pE * swapMat d L (edgeAt d L K hd ℓ) i j :=
      mul_nonneg hp0 (swapMat_nonneg d L _ i j)
    linarith

lemma layerMat_col_sum (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) (j : Tor d L) :
    ∑ i : Tor d L, layerMat d L K hd pE T ω₀ ℓ i j = 1 := by
  unfold layerMat
  split_ifs
  · exact swapMat_col_sum d L _ j
  · simp [Matrix.one_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      swapMat_col_sum]
    ring

lemma layerMat_row_sum (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) (i : Tor d L) :
    ∑ j : Tor d L, layerMat d L K hd pE T ω₀ ℓ i j = 1 := by
  rw [← layerMat_col_sum d L K hd pE T ω₀ ℓ i]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congr_fun (congr_fun (layerMat_symm d L K hd pE T ω₀ ℓ) j) i
  simpa [Matrix.transpose_apply] using this

lemma layerMat_block_diag (hd : 0 < d) (hL : 2 ≤ L) (pE : ℝ) (T : Finset (Tor d L))
    (ω₀ : Cfg d L K) (ℓ : Fin (nS d L K)) (i j : Tor d L)
    (hcross : (j ∈ blockedAt d L K hd T ω₀ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ ∧
        i ∉ blockedAt d L K hd T ω₀ ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩) ∨
      (j ∉ blockedAt d L K hd T ω₀ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ ∧
        i ∈ blockedAt d L K hd T ω₀ ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩)) :
    layerMat d L K hd pE T ω₀ ℓ i j = 0 := by
  unfold layerMat
  split_ifs with hexp hbit
  · unfold swapMat
    split_ifs with hsw
    · exfalso
      have hiff := blockedAt_succ_iff d L K hd hL T ω₀ ℓ j
      unfold layerSwap at hiff
      simp only [hbit, ↓reduceIte, hsw] at hiff
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mpr h1)
      · exact h1 (hiff.mp h2)
    · rfl
  · simp only [Matrix.one_apply]
    split_ifs with hij
    · exfalso
      subst hij
      have hiff := blockedAt_succ_iff d L K hd hL T ω₀ ℓ i
      unfold layerSwap at hiff
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq] at hiff
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mpr h1)
      · exact h1 (hiff.mp h2)
    · rfl
  · have hBeq := blockedAt_succ_of_not_exposed d L K hd hL T ω₀ ℓ hexp
    rw [hBeq] at hcross
    have hnot : (edgeAt d L K hd ℓ).1 ∉ blockedAt d L K hd T ω₀ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ ∧
        torTip (edgeAt d L K hd ℓ) ∉ blockedAt d L K hd T ω₀ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
      rw [isExposedEdge_iff] at hexp; push Not at hexp; exact hexp
    have hne : i ≠ j := by
      intro h; subst h; rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    have hsw_ne : Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) j ≠ i := by
      intro h
      by_cases hj1 : j = (edgeAt d L K hd ℓ).1
      · rw [hj1, Equiv.swap_apply_left] at h
        rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hnot.1 (hj1 ▸ h1)
        · exact hnot.2 (h ▸ h2)
      · by_cases hj2 : j = torTip (edgeAt d L K hd ℓ)
        · rw [hj2, Equiv.swap_apply_right] at h
          rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hnot.2 (hj2 ▸ h1)
          · exact hnot.1 (h ▸ h2)
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2] at h
          exact hne h.symm
    simp [Matrix.add_apply, Matrix.smul_apply, swapMat, hne, hsw_ne]

lemma exposureCfg_eq_implies (hd : 0 < d) (T : Finset (Tor d L)) {ω₁ ω₂ : Cfg d L K}
    (h : exposureCfg d L K hd T ω₁ = exposureCfg d L K hd T ω₂) :
    blockedV d L K hd T (cfgEquiv d L K ω₁) = blockedV d L K hd T (cfgEquiv d L K ω₂) ∧
    ∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₁)),
      cfgEquiv d L K ω₁ j = cfgEquiv d L K ω₂ j := by
  unfold exposureCfg exposureBits at h
  have h1 := congr_arg Prod.fst h
  have h2 := congr_arg Prod.snd h
  dsimp only at h1 h2
  refine ⟨h1, fun j hj => ?_⟩
  have hmem : (j, cfgEquiv d L K ω₁ j) ∈
      (usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₂))).image
        (fun j' => (j', cfgEquiv d L K ω₂ j')) := by
    rw [← h2]; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨j', _, heq⟩
  have hj' : j' = j := congr_arg Prod.fst heq
  subst hj'
  exact (congr_arg Prod.snd heq).symm

lemma layerMat_eq_of_exposure_eq (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) {ω₁ ω₂ : Cfg d L K}
    (h : exposureCfg d L K hd T ω₁ = exposureCfg d L K hd T ω₂) (ℓ : Fin (nS d L K)) :
    layerMat d L K hd pE T ω₁ ℓ = layerMat d L K hd pE T ω₂ ℓ := by
  obtain ⟨hB, hagree⟩ := exposureCfg_eq_implies d L K hd T h
  unfold layerMat isExposedEdge
  rw [hB]
  by_cases hexp : swEquiv d L K (Sum.inl ℓ) ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₂))
  · simp only [hexp, ↓reduceIte]
    have hbit : ω₁.1 ℓ = ω₂.1 ℓ := by
      have := hagree (swEquiv d L K (Sum.inl ℓ)) (hB.symm ▸ hexp)
      simpa [cfgEquiv, cfgToBits] using this
    rw [hbit]
  · simp only [hexp, ↓reduceIte]

/-- Ordered matrix product across edge-switch layers `a ≤ ℓ < b` (`layerMat (b-1) * ... * layerMat a`). -/
def matRange (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (a b : ℕ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  (((List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b))).reverse.map
    (layerMat d L K hd pE T ω₀)).prod

def cycleMat (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  matRange d L K hd pE T ω₀ 0 (nS d L K)

def Umat (hd : 0 < d) (pE q : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  (1 - q) • cycleMat d L K hd pE T ω₀

lemma matRange_self (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (a : ℕ) :
    matRange d L K hd pE T ω₀ a a = 1 := by
  unfold matRange
  have hempty : (List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ℓ _ h; simp only [decide_eq_true_eq] at h; omega
  rw [hempty]; rfl

lemma matRange_succ (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {a b : ℕ} (hab : a ≤ b) (hb : b < nS d L K) :
    matRange d L K hd pE T ω₀ a (b + 1) =
      layerMat d L K hd pE T ω₀ ⟨b, hb⟩ * matRange d L K hd pE T ω₀ a b := by
  unfold matRange
  have hsplit :
      (List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b + 1)) =
      (List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b)) ++ [⟨b, hb⟩] := by
    have hfin : ∀ (m : ℕ) (hm : m ≤ nS d L K),
        ((List.finRange (nS d L K)).take m).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b + 1)) =
        ((List.finRange (nS d L K)).take m).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b)) ++
          (if b < m then [⟨b, hb⟩] else []) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlt : m < nS d L K := Nat.lt_of_succ_le hm
        have htake : (List.finRange (nS d L K)).take (m + 1) =
            (List.finRange (nS d L K)).take m ++ [⟨m, hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        rw [htake, List.filter_append, List.filter_append, ih (Nat.le_of_succ_le hm)]
        by_cases hbm : m = b
        · subst m
          have h2 : b < b + 1 := Nat.lt_succ_self b
          simp [h2, hab]
        · by_cases hlt' : b < m
          · have h1 : b < m + 1 := Nat.lt_succ_of_lt hlt'
            have h3 : ¬ m < b := by omega
            simp [hlt', h1, h3]
          · have h1 : ¬ b < m + 1 := by omega
            have hmb : m < b := by omega
            have hle : m ≤ b := le_of_lt hmb
            simp [hlt', h1, List.filter_cons, hmb, hle]
    have := hfin (nS d L K) le_rfl
    rw [List.take_of_length_le (by simp)] at this
    simpa [hb] using this
  rw [hsplit, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons]

lemma matRange_mul (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ nS d L K) :
    matRange d L K hd pE T ω₀ b c * matRange d L K hd pE T ω₀ a b =
      matRange d L K hd pE T ω₀ a c := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hab.trans hbc)
    subst ha0; subst hb0; simp [matRange_self]
  | succ c ih =>
    by_cases hbc' : b = c + 1
    · subst hbc'; simp [matRange_self]
    · have hle : b ≤ c := by omega
      have hclt : c < nS d L K := Nat.lt_of_succ_le hc
      rw [matRange_succ d L K hd pE T ω₀ hle hclt,
        matRange_succ d L K hd pE T ω₀ (hab.trans hle) hclt,
        Matrix.mul_assoc, ih hle (Nat.le_of_succ_le hc)]

lemma matRange_nonneg (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (i j : Tor d L) :
    0 ≤ matRange d L K hd pE T ω₀ a b i j := by
  induction b generalizing i with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [matRange_self]; simp only [Matrix.one_apply]; split_ifs <;> norm_num
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rw [matRange_self]; simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [matRange_succ d L K hd pE T ω₀ hle hblt, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (layerMat_nonneg d L K hd hp0 hp1 T ω₀ ⟨b, hblt⟩ i k)
          (ih hle (Nat.le_of_succ_le hb) k)

lemma matRange_col_sum (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (j : Tor d L) :
    ∑ i : Tor d L, matRange d L K hd pE T ω₀ a b i j = 1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [matRange_self]; simp [Matrix.one_apply]
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rw [matRange_self]; simp [Matrix.one_apply]
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [matRange_succ d L K hd pE T ω₀ hle hblt]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, layerMat_col_sum, one_mul]
      exact ih hle (Nat.le_of_succ_le hb)

lemma matRange_row_sum (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (i : Tor d L) :
    ∑ j : Tor d L, matRange d L K hd pE T ω₀ a b i j = 1 := by
  induction b generalizing i with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [matRange_self]; simp [Matrix.one_apply]
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rw [matRange_self]; simp [Matrix.one_apply]
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [matRange_succ d L K hd pE T ω₀ hle hblt]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ih hle (Nat.le_of_succ_le hb), mul_one]
      exact layerMat_row_sum d L K hd pE T ω₀ ⟨b, hblt⟩ i

lemma matRange_block_diag (hd : 0 < d) (hL : 2 ≤ L) (pE : ℝ) (T : Finset (Tor d L))
    (ω₀ : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (i j : Tor d L)
    (hcross : (j ∈ blockedAt d L K hd T ω₀ ⟨a, by omega⟩ ∧
        i ∉ blockedAt d L K hd T ω₀ ⟨b, by omega⟩) ∨
      (j ∉ blockedAt d L K hd T ω₀ ⟨a, by omega⟩ ∧
        i ∈ blockedAt d L K hd T ω₀ ⟨b, by omega⟩)) :
    matRange d L K hd pE T ω₀ a b i j = 0 := by
  induction b generalizing i with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [matRange_self]; simp only [Matrix.one_apply]
    split_ifs with hij
    · subst hij; rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 h2
      · exact absurd h2 h1
    · rfl
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rw [matRange_self]; simp only [Matrix.one_apply]
      split_ifs with hij
      · subst hij; rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 h2
        · exact absurd h2 h1
      · rfl
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [matRange_succ d L K hd pE T ω₀ hle hblt, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ blockedAt d L K hd T ω₀ ⟨b, Nat.lt_succ_of_lt hblt⟩
      · rcases hcross with ⟨_, hi⟩ | ⟨hj, _⟩
        · rw [layerMat_block_diag d L K hd hL pE T ω₀ ⟨b, hblt⟩ i k (Or.inl ⟨hk, hi⟩), zero_mul]
        · rw [ih hle (Nat.le_of_succ_le hb) k (Or.inr ⟨hj, hk⟩), mul_zero]
      · rcases hcross with ⟨hj, _⟩ | ⟨_, hi⟩
        · rw [ih hle (Nat.le_of_succ_le hb) k (Or.inl ⟨hj, hk⟩), mul_zero]
        · rw [layerMat_block_diag d L K hd hL pE T ω₀ ⟨b, hblt⟩ i k (Or.inr ⟨hk, hi⟩), zero_mul]

lemma matRange_eq_of_exposure_eq (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L))
    {ω₁ ω₂ : Cfg d L K} (h : exposureCfg d L K hd T ω₁ = exposureCfg d L K hd T ω₂)
    (a b : ℕ) :
    matRange d L K hd pE T ω₁ a b = matRange d L K hd pE T ω₂ a b := by
  unfold matRange
  exact congr_arg List.prod (List.map_congr_left fun ℓ _ => layerMat_eq_of_exposure_eq d L K hd pE T h ℓ)

/-! ## Section 3: Killed Return Potential `fExp`, `gExp`, and Dissipation `dissipT` -/

def ipT (v w : Tor d L → ℝ) : ℝ := ∑ i : Tor d L, v i * w i

def etaT (T : Finset (Tor d L)) : Tor d L → ℝ := fun i => if i ∈ T then 1 else 0

def dissipT (hd : 0 < d) (pE q : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (v : Tor d L → ℝ) : ℝ :=
  let U := Umat d L K hd pE q T ω₀
  ipT d L v (v - (1 / 2 : ℝ) • (U.mulVec v + U.transpose.mulVec v))

/-- Extract `(f, g)` and all dissipation identities from `TothKilledReturnKernelAndDissipation`. -/
lemma exists_fExp_spec (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K) :
    (∀ v : Tor d L → ℝ, q * ipT d L v v ≤ dissipT d L K hd pE q T ω₀ v) ∧
    ∃ f : Tor d L → ℝ,
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      (∀ i ∈ T, f i = 1) ∧
      (∀ i, i ∉ T → f i = (Umat d L K hd pE q T ω₀).transpose.mulVec f i) ∧
      (∀ h : Tor d L → ℝ, (∀ i ∈ T, h i = 1) →
        (∀ i, i ∉ T → h i = (Umat d L K hd pE q T ω₀).transpose.mulVec h i) → h = f) ∧
      let g := f - etaT d L T
      let U := Umat d L K hd pE q T ω₀
      (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
      (∀ i ∈ T, g i = 0) ∧
      ipT d L (U.mulVec (etaT d L T)) f =
        ipT d L (U.mulVec (etaT d L T)) (etaT d L T) +
        ipT d L ((U + U.transpose).mulVec (etaT d L T)) g -
        dissipT d L K hd pE q T ω₀ g ∧
      ipT d L g g - ipT d L (U.mulVec g) (U.mulVec g) ≤ 2 * dissipT d L K hd pE q T ω₀ g ∧
      ipT d L g g - ipT d L (U.transpose.mulVec g) (U.transpose.mulVec g) ≤
        2 * dissipT d L K hd pE q T ω₀ g := by
  let e : Tor d L ≃ Fin (nV d L) := Fintype.equivFin (Tor d L)
  let Kfin : Matrix (Fin (nV d L)) (Fin (nV d L)) ℝ :=
    fun i j => cycleMat d L K hd pE T ω₀ (e.symm i) (e.symm j)
  let Tfin : Finset (Fin (nV d L)) := T.image e
  have hKnn : ∀ i j, 0 ≤ Kfin i j := fun i j =>
    matRange_nonneg d L K hd hp0 hp1 T ω₀ (Nat.zero_le _) le_rfl (e.symm i) (e.symm j)
  have hKrow : ∀ i, ∑ j, Kfin i j = 1 := fun i => by
    dsimp only [Kfin]
    rw [e.symm.sum_comp (fun x => cycleMat d L K hd pE T ω₀ (e.symm i) x)]
    exact matRange_row_sum d L K hd pE T ω₀ (Nat.zero_le _) le_rfl (e.symm i)
  have hKcol : ∀ j, ∑ i, Kfin i j = 1 := fun j => by
    dsimp only [Kfin]
    rw [e.symm.sum_comp (fun x => cycleMat d L K hd pE T ω₀ x (e.symm j))]
    exact matRange_col_sum d L K hd pE T ω₀ (Nat.zero_le _) le_rfl (e.symm j)
  have hTfin : Tfin.Nonempty := hT.image e
  obtain ⟨hDlb, ffin, _, hf_bd, hf_T, hf_off, hf_uniq, hg_bd, hg_T, _, hEq6, hDiss2, _⟩ :=
    Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation
      (nV d L) Kfin q Tfin hKnn hKrow hKcol hq0 hq1 hTfin
  have hip_eq : ∀ v w : Tor d L → ℝ,
      (∑ i : Fin (nV d L), v (e.symm i) * w (e.symm i)) = ipT d L v w := fun v w =>
    e.symm.sum_comp (fun x => v x * w x)
  have hmulVec : ∀ (v : Tor d L → ℝ) (i : Fin (nV d L)),
      (((1 - q) • Kfin).mulVec (fun j => v (e.symm j))) i =
      (Umat d L K hd pE q T ω₀).mulVec v (e.symm i) := fun v i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Kfin, Umat]
    exact e.symm.sum_comp (fun x => ((1 - q) * cycleMat d L K hd pE T ω₀ (e.symm i) x) * v x)
  have hmulVecT : ∀ (v : Tor d L → ℝ) (i : Fin (nV d L)),
      (((1 - q) • Kfin).transpose.mulVec (fun j => v (e.symm j))) i =
      (Umat d L K hd pE q T ω₀).transpose.mulVec v (e.symm i) := fun v i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Kfin, Umat]
    exact e.symm.sum_comp (fun x => ((1 - q) * cycleMat d L K hd pE T ω₀ x (e.symm i)) * v x)
  have hdiss_eq : ∀ v : Tor d L → ℝ,
      (∑ i : Fin (nV d L), v (e.symm i) *
        (v (e.symm i) - (1 / 2 : ℝ) * ((((1 - q) • Kfin).mulVec (fun j => v (e.symm j))) i +
          (((1 - q) • Kfin).transpose.mulVec (fun j => v (e.symm j))) i))) =
      dissipT d L K hd pE q T ω₀ v := fun v => by
    simp_rw [hmulVec, hmulVecT]
    unfold dissipT ipT
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have heta_eq : ∀ i : Fin (nV d L),
      (if i ∈ Tfin then (1 : ℝ) else 0) = etaT d L T (e.symm i) := fun i => by
    unfold etaT Tfin
    have hiff : i ∈ T.image e ↔ e.symm i ∈ T := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro h; exact ⟨e.symm i, h, by simp⟩
    exact if_congr hiff rfl rfl
  let etafin : Fin (nV d L) → ℝ := fun j => if j ∈ Tfin then (1 : ℝ) else 0
  let gfin : Fin (nV d L) → ℝ := ffin - etafin
  have hg_fn : (fun j => ((fun x => ffin (e x)) - etaT d L T) (e.symm j)) = gfin := by
    funext j; simp [gfin, etafin, Pi.sub_apply, heta_eq]
  have h1g : ipT d L ((fun x => ffin (e x)) - etaT d L T) ((fun x => ffin (e x)) - etaT d L T) =
      ∑ i : Fin (nV d L), gfin i * gfin i := by
    rw [← hip_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congr_fun hg_fn i]
  have h3g : dissipT d L K hd pE q T ω₀ ((fun x => ffin (e x)) - etaT d L T) =
      ∑ i : Fin (nV d L), gfin i *
        (gfin i - (1 / 2 : ℝ) *
          ((((1 - q) • Kfin).mulVec gfin) i + (((1 - q) • Kfin).transpose.mulVec gfin) i)) := by
    rw [← hdiss_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((fun x => ffin (e x)) - etaT d L T) (e.symm i) = gfin i := congr_fun hg_fn i
    rw [hi, hg_fn]
  refine ⟨fun v => ?_, fun x => ffin (e x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdlb := hDlb (fun i => v (e.symm i))
    dsimp only at hdlb
    rw [hip_eq] at hdlb
    have hEqR : (∑ i : Fin (nV d L), v (e.symm i) *
        ((fun j => v (e.symm j)) - (1 / 2 : ℝ) • ((((1 - q) • Kfin).mulVec (fun j => v (e.symm j))) +
          (((1 - q) • Kfin).transpose.mulVec (fun j => v (e.symm j))))) i) =
        dissipT d L K hd pE q T ω₀ v := by
      rw [← hdiss_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith [hdlb, hEqR]
  · intro x; exact hf_bd (e x)
  · intro x hx; exact hf_T (e x) (Finset.mem_image_of_mem e hx)
  · intro x hx
    have hx' : e x ∉ Tfin := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, hyx⟩
      exact hx (e.injective hyx ▸ hy)
    have h1 := hf_off (e x) hx'
    have h2 := hmulVecT (fun y => ffin (e y)) (e x)
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
    rwa [h2] at h1
  · intro h hT1 hoff
    have hfin : (fun i => h (e.symm i)) = ffin := by
      apply hf_uniq
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
        simpa using hT1 x hx
      · intro i hi
        have hx : e.symm i ∉ T := fun hm => hi (by
          have h1 := Finset.mem_image_of_mem e hm
          simpa [Tfin] using h1)
        have := hoff (e.symm i) hx
        rwa [← hmulVecT h i] at this
    funext x
    have := congr_fun hfin (e x)
    simpa using this
  · intro x
    have := hg_bd (e x)
    have hsub : ((fun y => ffin (e y)) - etaT d L T) x = gfin (e x) := by
      simpa using congr_fun hg_fn (e x)
    simpa [hsub, gfin, etafin] using this
  · intro x hx
    have := hg_T (e x) (Finset.mem_image_of_mem e hx)
    have hsub : ((fun y => ffin (e y)) - etaT d L T) x = gfin (e x) := by
      simpa using congr_fun hg_fn (e x)
    simpa [hsub, gfin, etafin] using this
  · have h_eta_symm : (fun j => etaT d L T (e.symm j)) = etafin :=
      funext fun j => (heta_eq j).symm
    have hL : ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T)) (fun x => ffin (e x)) =
        ∑ i : Fin (nV d L), (((1 - q) • Kfin).mulVec etafin) i * ffin i := by
      rw [← hip_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmulVec (etaT d L T) i, h_eta_symm]; simp
    have hR1 : ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T)) (etaT d L T) =
        ∑ i : Fin (nV d L), (((1 - q) • Kfin).mulVec etafin) i * etafin i := by
      rw [← hip_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmulVec (etaT d L T) i, h_eta_symm, ← heta_eq]
    have hR2 : ipT d L (((Umat d L K hd pE q T ω₀) + (Umat d L K hd pE q T ω₀).transpose).mulVec (etaT d L T))
          ((fun x => ffin (e x)) - etaT d L T) =
        ∑ i : Fin (nV d L), ((((1 - q) • Kfin) + ((1 - q) • Kfin).transpose).mulVec etafin) i * gfin i := by
      rw [← hip_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ((fun x => ffin (e x)) - etaT d L T) (e.symm i) = gfin i := congr_fun hg_fn i
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
        ← hmulVec (etaT d L T) i, ← hmulVecT (etaT d L T) i, h_eta_symm, hi]
    rw [hL, hR1, hR2, h3g]
    dsimp only at hEq6
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hEq6
    exact hEq6
  · have hF := hDiss2 false
    dsimp only at hF
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul] at hF
    have hnn : 0 ≤ ∑ i : Fin (nV d L),
        ((ffin i - if i ∈ Tfin then 1 else 0) - (((1 - q) • Kfin).mulVec (ffin - fun j => if j ∈ Tfin then 1 else 0)) i) *
        ((ffin i - if i ∈ Tfin then 1 else 0) - (((1 - q) • Kfin).mulVec (ffin - fun j => if j ∈ Tfin then 1 else 0)) i) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : ipT d L ((Umat d L K hd pE q T ω₀).mulVec ((fun x => ffin (e x)) - etaT d L T))
          ((Umat d L K hd pE q T ω₀).mulVec ((fun x => ffin (e x)) - etaT d L T)) =
        ∑ i : Fin (nV d L), (((1 - q) • Kfin).mulVec gfin) i * (((1 - q) • Kfin).mulVec gfin) i := by
      rw [← hip_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmulVec _ i, hg_fn]
    rw [h1g, h2, h3g]
    dsimp only [gfin, etafin]
    simp only [Pi.sub_apply]
    linarith [hF, hnn]
  · have hT' := hDiss2 true
    dsimp only at hT'
    simp only [↓reduceIte, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hT'
    have hnn : 0 ≤ ∑ i : Fin (nV d L),
        ((ffin i - if i ∈ Tfin then 1 else 0) - (((1 - q) • Kfin).transpose.mulVec (ffin - fun j => if j ∈ Tfin then 1 else 0)) i) *
        ((ffin i - if i ∈ Tfin then 1 else 0) - (((1 - q) • Kfin).transpose.mulVec (ffin - fun j => if j ∈ Tfin then 1 else 0)) i) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : ipT d L ((Umat d L K hd pE q T ω₀).transpose.mulVec ((fun x => ffin (e x)) - etaT d L T))
          ((Umat d L K hd pE q T ω₀).transpose.mulVec ((fun x => ffin (e x)) - etaT d L T)) =
        ∑ i : Fin (nV d L), (((1 - q) • Kfin).transpose.mulVec gfin) i * (((1 - q) • Kfin).transpose.mulVec gfin) i := by
      rw [← hip_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmulVecT _ i, hg_fn]
    rw [h1g, h2, h3g]
    dsimp only [gfin, etafin]
    simp only [Pi.sub_apply]
    linarith [hT', hnn]

def fExp (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω₀ : Cfg d L K) : Tor d L → ℝ :=
  Classical.choose (exists_fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₀).2

def gExp (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω₀ : Cfg d L K) : Tor d L → ℝ :=
  fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ - etaT d L T

lemma fExp_spec (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K) :
    let f := fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀
    let g := gExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀
    let U := Umat d L K hd pE q T ω₀
    (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
    (∀ i ∈ T, f i = 1) ∧
    (∀ i, i ∉ T → f i = U.transpose.mulVec f i) ∧
    (∀ h : Tor d L → ℝ, (∀ i ∈ T, h i = 1) →
      (∀ i, i ∉ T → h i = U.transpose.mulVec h i) → h = f) ∧
    (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
    (∀ i ∈ T, g i = 0) ∧
    ipT d L (U.mulVec (etaT d L T)) f =
      ipT d L (U.mulVec (etaT d L T)) (etaT d L T) +
      ipT d L ((U + U.transpose).mulVec (etaT d L T)) g -
      dissipT d L K hd pE q T ω₀ g ∧
    ipT d L g g - ipT d L (U.mulVec g) (U.mulVec g) ≤ 2 * dissipT d L K hd pE q T ω₀ g ∧
    ipT d L g g - ipT d L (U.transpose.mulVec g) (U.transpose.mulVec g) ≤
      2 * dissipT d L K hd pE q T ω₀ g :=
  Classical.choose_spec (exists_fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₀).2

lemma fExp_eq_zero_on_blocked (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    {v : Tor d L} (hv : v ∈ blockedAt d L K hd T ω₀ 0) :
    fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ v = 0 := by
  have hspec := fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₀
  let h : Tor d L → ℝ := fun x =>
    if x ∈ blockedAt d L K hd T ω₀ 0 then 0 else fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ x
  have hh_eq : h = fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ := by
    apply hspec.2.2.2.1
    · intro x hxT
      have hnotB : x ∉ blockedAt d L K hd T ω₀ 0 :=
        Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω₀) hxT
      simp [h, hnotB, hspec.2.1 x hxT]
    · intro x hxT
      by_cases hxB : x ∈ blockedAt d L K hd T ω₀ 0
      · simp only [h, hxB, ↓reduceIte]
        symm
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Umat, Matrix.smul_apply,
          smul_eq_mul]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hyB : y ∈ blockedAt d L K hd T ω₀ 0
        · simp [hyB]
        · have hyLast : y ∉ blockedAt d L K hd T ω₀ (Fin.last (nS d L K)) := by
            rwa [blockedAt_last_eq_zero d L K hd hL T ω₀]
          have hzero := matRange_block_diag d L K hd hL pE T ω₀ (Nat.zero_le _) le_rfl y x
            (Or.inl ⟨hxB, hyLast⟩)
          unfold cycleMat; rw [hzero]; simp
      · simp only [h, hxB, ↓reduceIte]
        rw [hspec.2.2.1 x hxT]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Umat, Matrix.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyB : y ∈ blockedAt d L K hd T ω₀ 0
        · have hyLast : y ∈ blockedAt d L K hd T ω₀ (Fin.last (nS d L K)) := by
            rwa [blockedAt_last_eq_zero d L K hd hL T ω₀]
          have hzero := matRange_block_diag d L K hd hL pE T ω₀ (Nat.zero_le _) le_rfl y x
            (Or.inr ⟨hxB, hyLast⟩)
          unfold cycleMat; rw [hzero]; simp
        · simp [hyB]
  have := congr_fun hh_eq v
  simpa [h, hv] using this.symm

lemma gExp_eq_zero_on_blocked (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    {v : Tor d L} (hv : v ∈ blockedAt d L K hd T ω₀ 0) :
    gExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ v = 0 := by
  have hnotT : v ∉ T := Finset.disjoint_right.mp (disjoint_T_blockedAt_zero d L K hd T ω₀) hv
  simp [gExp, etaT, hnotT, fExp_eq_zero_on_blocked d L K hd hL hp0 hp1 hq0 hq1 T hT ω₀ hv]

lemma fExp_eq_of_exposure_eq (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    {ω₁ ω₂ : Cfg d L K} (h : exposureCfg d L K hd T ω₁ = exposureCfg d L K hd T ω₂) :
    fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₁ = fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₂ := by
  have hU : Umat d L K hd pE q T ω₁ = Umat d L K hd pE q T ω₂ := by
    unfold Umat cycleMat
    rw [matRange_eq_of_exposure_eq d L K hd pE T h 0 (nS d L K)]
  have hs1 := fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₁
  have hs2 := fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₂
  exact hs2.2.2.2.1 _ hs1.2.1 (fun i hi => by rw [← hU]; exact hs1.2.2.1 i hi)

end DiscreteExposure

end TothCapstone

end

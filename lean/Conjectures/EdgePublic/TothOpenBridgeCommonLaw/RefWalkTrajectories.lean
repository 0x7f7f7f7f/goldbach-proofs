import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.RefWalkCollision

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section RefWalkTrajectories

/-! ## Section 1: Poisson Sum `≥ 2` Bound, Lattice Edge Incidence & `j`-Strand Trajectories -/

/-- For `Q` disjoint Poisson increments with rates summing to `Λ`, the probability that
their sum is `≥ 2` is at most `Λ ^ 2`. -/
lemma rw_poisson_sum_ge_two_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (Q : ℕ) (eQ : Fin Q → RwDir d) (aQ bQ : Fin Q → ℝ)
    (hab : ∀ q, 0 ≤ aQ q ∧ aQ q < bQ q)
    (hdisj : ∀ q₁ q₂, q₁ ≠ q₂ → eQ q₁ = eQ q₂ → bQ q₁ ≤ aQ q₂ ∨ bQ q₂ ≤ aQ q₁) :
    (ν {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)}).toReal ≤
      (∑ q : Fin Q, (bQ q - aQ q)) ^ 2 := by
  set Λ : ℝ := ∑ q : Fin Q, (bQ q - aQ q)
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun q _ => by linarith [(hab q).2]
  let S0 : Set Ξ := {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = 0}
  let S1 : Fin Q → Set Ξ := fun q0 =>
    {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = if q = q0 then 1 else 0}
  let S2 : Set Ξ := {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)}
  have hm_cell : ∀ k : Fin Q → ℕ, MeasurableSet {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} :=
    fun k => by
      have hrew : {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} =
          ⋂ q : Fin Q, {ξ | N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} := by ext ξ; simp
      rw [hrew]; exact MeasurableSet.iInter fun q =>
        ((hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))) (MeasurableSet.singleton _)
  have hP0 : (ν S0).toReal = Real.exp (-Λ) := by
    have h := hPois Q eQ aQ bQ (fun _ => 0) hab hdisj
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ← Real.exp_sum, Finset.sum_neg_distrib] at h
    exact h
  have hP1 : ∀ q0 : Fin Q, (ν (S1 q0)).toReal = (bQ q0 - aQ q0) * Real.exp (-Λ) := fun q0 => by
    have h := hPois Q eQ aQ bQ (fun q => if q = q0 then 1 else 0) hab hdisj
    rw [h]
    have hfac : ∀ q : Fin Q,
        Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ (if q = q0 then 1 else 0) /
          (Nat.factorial (if q = q0 then 1 else 0) : ℝ) =
        Real.exp (-(bQ q - aQ q)) * (if q = q0 then (bQ q - aQ q) else 1) := fun q => by
      split_ifs <;> simp
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdisj1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin Q)) S1 := by
    intro q1 _ q2 _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    have e1 := h1 q1; have e2 := h2 q1
    simp only [↓reduceIte, eq_false hne] at e1 e2; omega
  have hdisj01 : Disjoint S0 (⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) := by
    rw [Set.disjoint_left]; intro ξ h0 h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨q0, _, hq0⟩
    have e0 := h0 q0; have e1 := hq0 q0; simp only [↓reduceIte] at e1; omega
  have hdisj_all : Disjoint (S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) S2 := by
    rw [Set.disjoint_left]; intro ξ h01 h2
    change 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ) at h2
    rcases h01 with h0 | h1
    · have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) = 0 :=
        Finset.sum_eq_zero fun q _ => h0 q
      omega
    · rcases Set.mem_iUnion₂.mp h1 with ⟨q0, _, hq0⟩
      have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) = 1 := by
        rw [Finset.sum_congr rfl fun q _ => hq0 q]; simp
      omega
  have hmU1 : MeasurableSet (⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) :=
    MeasurableSet.biUnion (Finset.countable_toSet (Finset.univ : Finset (Fin Q))) fun q0 _ => hm_cell _
  have hmS2 : MeasurableSet S2 := by
    have hm : Measurable (fun ξ => ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) :=
      Finset.measurable_sum _ fun q _ => (hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))
    exact measurableSet_le measurable_const hm
  have hle1 : (ν S0).toReal + (∑ q0 : Fin Q, (ν (S1 q0)).toReal) + (ν S2).toReal ≤ 1 := by
    have hmu : ν ((S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) ∪ S2) =
        ν S0 + (∑ q0 : Fin Q, ν (S1 q0)) + ν S2 := by
      rw [measure_union hdisj_all hmS2, measure_union hdisj01 hmU1,
        measure_biUnion_finset hdisj1 fun q0 _ => hm_cell _]
    have hle : ν ((S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) ∪ S2) ≤ 1 := by
      rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    rw [hmu] at hle
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_one, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩)
      (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htr
    exact htr
  rw [hP0, Finset.sum_congr rfl fun q0 _ => hP1 q0, ← Finset.sum_mul] at hle1
  have hS2_le : (ν S2).toReal ≤ 1 - (1 + Λ) * Real.exp (-Λ) := by linarith
  have hexp_ge : 1 - Λ ^ 2 ≤ (1 + Λ) * Real.exp (-Λ) := by
    have h1 := Real.add_one_le_exp (-Λ)
    have h2 : (1 + Λ) * (1 - Λ) = 1 - Λ ^ 2 := by ring
    nlinarith only [h1, h2, hΛ_nn, Real.exp_pos (-Λ)]
  linarith

/-- Exact lattice edge traversed from `v` in direction `dir : RwDir d`. -/
def dirEdge {d : ℕ} (v : Lat d) (dir : RwDir d) : LatEdge d :=
  if dir.2 then (v, dir.1) else (v + rwDirVec dir, dir.1)

lemma dirEdge_endpoints {d : ℕ} (v : Lat d) (dir : RwDir d) :
    (v = (dirEdge v dir).1 ∧ v + rwDirVec dir = frozenTip (dirEdge v dir)) ∨
    (v = frozenTip (dirEdge v dir) ∧ v + rwDirVec dir = (dirEdge v dir).1) := by
  rcases dir with ⟨i, b⟩
  cases b
  · right
    refine ⟨?_, rfl⟩
    funext j; simp only [dirEdge, frozenTip, rwDirVec, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> ring
  · left
    refine ⟨rfl, ?_⟩
    funext j; simp only [dirEdge, frozenTip, rwDirVec, Pi.add_apply, ↓reduceIte]

lemma dirEdge_touches_start {d : ℕ} (v : Lat d) (dir : RwDir d) :
    frozenTouches (dirEdge v dir) v := by
  rcases dirEdge_endpoints v dir with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

lemma dirEdge_touches_end {d : ℕ} (v : Lat d) (dir : RwDir d) :
    frozenTouches (dirEdge v dir) (v + rwDirVec dir) := by
  rcases dirEdge_endpoints v dir with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Or.inr h2
  · exact Or.inl h2

lemma dirEdge_injective {d : ℕ} (v : Lat d) : Function.Injective (dirEdge v) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq
  have hi : i₁ = i₂ := by
    have h2 := congr_arg Prod.snd hEq
    cases b₁ <;> cases b₂ <;> simpa [dirEdge] using h2
  subst hi
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have h1 := congr_fun (congr_arg Prod.fst hEq) i₁
    simp [dirEdge, rwDirVec] at h1
  · exfalso
    have h1 := congr_fun (congr_arg Prod.fst hEq) i₁
    simp [dirEdge, rwDirVec] at h1
  · rfl

/-- All `2 * d` lattice edges incident to `v : Lat d`. -/
def incidentEdges {d : ℕ} (v : Lat d) : Finset (LatEdge d) :=
  Finset.univ.image (dirEdge v)

lemma mem_incidentEdges_iff {d : ℕ} (v : Lat d) (e : LatEdge d) :
    e ∈ incidentEdges v ↔ frozenTouches e v := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨dir, _, rfl⟩
    exact dirEdge_touches_start v dir
  · rintro (rfl | hv)
    · exact Finset.mem_image.mpr ⟨(e.2, true), Finset.mem_univ _, rfl⟩
    · refine Finset.mem_image.mpr ⟨(e.2, false), Finset.mem_univ _, ?_⟩
      ext j
      · rw [hv]; simp only [dirEdge, frozenTip, rwDirVec, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> ring
      · rfl

lemma card_incidentEdges {d : ℕ} (v : Lat d) : (incidentEdges v).card = 2 * d := by
  unfold incidentEdges
  rw [Finset.card_image_of_injective _ (dirEdge_injective v), Finset.card_univ]
  simp [RwDir, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

lemma not_touches_of_l1Dist_ge_two {d : ℕ} {v w : Lat d} {dir : RwDir d}
    (h1 : 2 ≤ l1Dist v w) (h2 : 2 ≤ l1Dist (v + rwDirVec dir) w) :
    ¬ frozenTouches (dirEdge v dir) w := by
  intro ht
  rcases dirEdge_endpoints v dir with ⟨he1, he2⟩ | ⟨he1, he2⟩
  · rcases ht with h | h
    · rw [← he1] at h; subst h; simp [l1Dist] at h1
    · rw [← he2] at h; subst h; simp [l1Dist] at h2
  · rcases ht with h | h
    · rw [← he2] at h; subst h; simp [l1Dist] at h2
    · rw [← he1] at h; subst h; simp [l1Dist] at h1

/-- Position along a discrete `j`-strand trajectory `τ : Fin j → Fin K → Option (RwDir d)`
starting from `x : Lat d`, at strand `a` (`0 ≤ a ≤ j`) and slice boundary `s` (`0 ≤ s ≤ K`). -/
def trajPos {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) :
    ℕ → ℕ → Lat d
  | 0, 0 => x
  | 0, s + 1 =>
    let prev := trajPos x τ 0 s
    if h : 0 < j ∧ s < K then
      match τ ⟨0, h.1⟩ ⟨s, h.2⟩ with
      | none => prev
      | some dir => prev + rwDirVec dir
    else prev
  | a + 1, 0 => trajPos x τ a K
  | a + 1, s + 1 =>
    let prev := trajPos x τ (a + 1) s
    if h : a + 1 < j ∧ s < K then
      match τ ⟨a + 1, h.1⟩ ⟨s, h.2⟩ with
      | none => prev
      | some dir => prev + rwDirVec dir
    else prev

lemma trajPos_succ_slice {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d))
    (a : Fin j) (s : Fin K) :
    trajPos x τ a.val (s.val + 1) =
      match τ a s with
      | none => trajPos x τ a.val s.val
      | some dir => trajPos x τ a.val s.val + rwDirVec dir := by
  rcases a with ⟨a, ha⟩
  cases a with
  | zero =>
    simp only [trajPos, ha, s.isLt, and_self, ↓reduceDIte]
  | succ a =>
    simp only [trajPos, ha, s.isLt, and_self, ↓reduceDIte]

lemma trajPos_next_strand {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) (a : ℕ) :
    trajPos x τ (a + 1) 0 = trajPos x τ a K := by
  simp [trajPos]

/-- Total number of jumps in `τ`. -/
def trajJumpCount {d j K : ℕ} (τ : Fin j → Fin K → Option (RwDir d)) : ℕ :=
  ∑ a : Fin j, ∑ s : Fin K, if (τ a s).isSome then 1 else 0

/-- Quiet-edge set constrained by `τ` in slice `s : Fin K`. -/
def trajQuietEdges {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) (s : Fin K) :
    Finset (LatEdge d) :=
  let allInc : Finset (LatEdge d) :=
    Finset.univ.biUnion fun a : Fin j =>
      match τ a s with
      | none => incidentEdges (trajPos x τ a.val s.val)
      | some dir => incidentEdges (trajPos x τ a.val s.val) ∪
          incidentEdges (trajPos x τ a.val s.val + rwDirVec dir)
  let ringSet : Finset (LatEdge d) :=
    Finset.univ.biUnion fun a : Fin j =>
      match τ a s with
      | none => ∅
      | some dir => {dirEdge (trajPos x τ a.val s.val) dir}
  allInc \ ringSet

/-- Ringing-edge set (size `0` or `1`) constrained by `τ` in slice `s : Fin K`. -/
def trajRingEdges {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) (s : Fin K) :
    Finset (LatEdge d) :=
  Finset.univ.biUnion fun a : Fin j =>
    match τ a s with
    | none => ∅
    | some dir => {dirEdge (trajPos x τ a.val s.val) dir}

/-- All lattice edges constrained by `τ` in slice `s : Fin K` (disjoint union of quiet and ringing). -/
def trajAllEdges {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) (s : Fin K) :
    Finset (LatEdge d) :=
  trajQuietEdges x τ s ∪ trajRingEdges x τ s

lemma card_trajAllEdges_le {d j K : ℕ} (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) (s : Fin K) :
    (trajAllEdges x τ s).card ≤
      2 * d * j + 2 * d * (∑ a : Fin j, if (τ a s).isSome then 1 else 0) := by
  have hsub : trajAllEdges x τ s ⊆ Finset.univ.biUnion fun a : Fin j =>
      match τ a s with
      | none => incidentEdges (trajPos x τ a.val s.val)
      | some dir => incidentEdges (trajPos x τ a.val s.val) ∪
          incidentEdges (trajPos x τ a.val s.val + rwDirVec dir) := by
    intro e he
    rcases Finset.mem_union.mp he with hq | hr
    · exact (Finset.mem_sdiff.mp hq).1
    · rcases Finset.mem_biUnion.mp hr with ⟨a, _, ha⟩
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
      cases hτ : τ a s with
      | none => simp [hτ] at ha
      | some dir =>
        simp only [hτ, Finset.mem_singleton] at ha; subst ha
        exact Finset.mem_union_left _ ((mem_incidentEdges_iff _ _).mpr (dirEdge_touches_start _ _))
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have heach : ∀ a : Fin j,
      (match τ a s with
        | none => incidentEdges (trajPos x τ a.val s.val)
        | some dir => incidentEdges (trajPos x τ a.val s.val) ∪
            incidentEdges (trajPos x τ a.val s.val + rwDirVec dir)).card ≤
      2 * d + 2 * d * (if (τ a s).isSome then 1 else 0) := fun a => by
    cases hτ : τ a s with
    | none => simp [card_incidentEdges]
    | some dir =>
      simp only [Option.isSome_some, ↓reduceIte, mul_one]
      exact (Finset.card_union_le _ _).trans (by rw [card_incidentEdges, card_incidentEdges])
  calc _ ≤ ∑ a : Fin j, (2 * d + 2 * d * (if (τ a s).isSome then 1 else 0)) :=
        Finset.sum_le_sum fun a _ => heach a
    _ = (∑ _a : Fin j, 2 * d) + 2 * d * ∑ a : Fin j, (if (τ a s).isSome then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * d * j + 2 * d * ∑ a : Fin j, (if (τ a s).isSome then 1 else 0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm j (2 * d)]

/-! ## Section 2: `BellsFollow` Probability, Disjointness, and Deterministic Tracing -/

/-- Direct continuous-time clock event on `Ω` matching discrete trajectory `τ`. -/
def BellsFollow {d j K : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d)) : Set Ω :=
  let Δ := β / (K : ℝ)
  {ω | ∀ s : Fin K, ∀ e ∈ trajAllEdges x τ s,
    clockCount bells e ((s.val : ℝ) * Δ) (((s.val + 1 : ℕ) : ℝ) * Δ) ω =
      if e ∈ trajRingEdges x τ s then 1 else 0}

lemma BellsFollow_prob_ge {d j K : ℕ} {β : ℝ} (hβ : 0 < β) (hK : 0 < K)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d))
    (hAtMostOne : ∀ s : Fin K, (Finset.univ.filter (fun a : Fin j => (τ a s).isSome)).card ≤ 1) :
    let Δ := β / (K : ℝ)
    Real.exp (-2 * (d : ℝ) * (trajJumpCount τ : ℝ) * Δ) *
      (Real.exp (-2 * (d : ℝ) * (j : ℝ) * β) * Δ ^ (trajJumpCount τ)) ≤
      (μ (BellsFollow bells β x τ)).toReal := by
  intro Δ
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hΔ_pos : 0 < Δ := div_pos hβ hKrpos
  let S : Finset (Fin K × LatEdge d) :=
    Finset.univ.biUnion fun s : Fin K => (trajAllEdges x τ s).image (fun e => (s, e))
  let eqS : Fin S.card ≃ {p : Fin K × LatEdge d // p ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eS : Fin S.card → LatEdge d := fun i => (eqS i).1.2
  let aS : Fin S.card → ℝ := fun i => ((eqS i).1.1.val : ℝ) * Δ
  let bS : Fin S.card → ℝ := fun i => (((eqS i).1.1.val + 1 : ℕ) : ℝ) * Δ
  let kS : Fin S.card → ℕ := fun i => if (eqS i).1.2 ∈ trajRingEdges x τ (eqS i).1.1 then 1 else 0
  have hSetEq : BellsFollow bells β x τ =
      {ω | ∀ i : Fin S.card, clockCount bells (eS i) (aS i) (bS i) ω = kS i} := by
    ext ω; simp only [BellsFollow, Set.mem_ofPred_eq]
    constructor
    · intro h i
      have hmem := (eqS i).2
      rcases Finset.mem_biUnion.mp hmem with ⟨s, _, hs⟩
      rcases Finset.mem_image.mp hs with ⟨e, he, hEq⟩
      have hsEq : (eqS i).1.1 = s := congr_arg Prod.fst hEq.symm
      have heEq : (eqS i).1.2 = e := congr_arg Prod.snd hEq.symm
      dsimp only [eS, aS, bS, kS]; rw [hsEq, heEq]; exact h s e he
    · intro h s e he
      have hp : (s, e) ∈ S := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
      simpa [eS, aS, bS, kS] using h (eqS.symm ⟨(s, e), hp⟩)
  rw [hSetEq]
  have hP := hPois S.card eS aS bS kS
    (fun i => by
      dsimp only [aS, bS]
      refine ⟨by positivity, mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hΔ_pos, ?_⟩
      have h1 : (((eqS i).1.1.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (eqS i).1.1.isLt
      dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hKrpos]; nlinarith)
    (fun i₁ i₂ hne heEq => by
      have hpne : (eqS i₁).1 ≠ (eqS i₂).1 := fun h => hne (eqS.injective (Subtype.ext h))
      have hsne : (eqS i₁).1.1 ≠ (eqS i₂).1.1 := fun hs => hpne (Prod.ext hs heEq)
      have hvne : (eqS i₁).1.1.val ≠ (eqS i₂).1.1.val := fun h => hsne (Fin.ext h)
      dsimp only [aS, bS]
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hΔ_pos.le
      · right; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hΔ_pos.le)
  rw [hP]
  have hlen : ∀ i : Fin S.card, bS i - aS i = Δ := fun i => by dsimp only [aS, bS]; push_cast; ring
  simp_rw [hlen]
  have hprod_eq : (∏ i : Fin S.card, Real.exp (-Δ) * Δ ^ kS i / (Nat.factorial (kS i) : ℝ)) =
      Real.exp (-(S.card : ℝ) * Δ) * Δ ^ (∑ i : Fin S.card, kS i) := by
    have hfac : ∀ i : Fin S.card,
        Real.exp (-Δ) * Δ ^ kS i / (Nat.factorial (kS i) : ℝ) = Real.exp (-Δ) * Δ ^ kS i := fun i => by
      dsimp only [kS]; split_ifs <;> simp
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum]
    congr 2; ring
  rw [hprod_eq]
  have hS_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin K))
      (fun s : Fin K => (trajAllEdges x τ s).image (fun e => (s, e))) := by
    intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, _, hEq⟩
    exact hne (congr_arg Prod.fst hEq).symm
  have hS_card : S.card = ∑ s : Fin K, (trajAllEdges x τ s).card := by
    dsimp only [S]
    rw [Finset.card_biUnion (fun s₁ _ s₂ _ h => hS_disj (Set.mem_univ s₁) (Set.mem_univ s₂) h)]
    refine Finset.sum_congr rfl fun s _ =>
      Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.snd h)
  have hS_le : S.card ≤ 2 * d * j * K + 2 * d * trajJumpCount τ := by
    rw [hS_card]
    calc _ ≤ ∑ s : Fin K, (2 * d * j + 2 * d * ∑ a : Fin j, if (τ a s).isSome then 1 else 0) :=
          Finset.sum_le_sum fun s _ => card_trajAllEdges_le x τ s
      _ = (∑ _s : Fin K, 2 * d * j) + 2 * d * ∑ s : Fin K, ∑ a : Fin j, if (τ a s).isSome then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * d * j * K + 2 * d * trajJumpCount τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_comm]
          unfold trajJumpCount; ring
  have hRing_card : ∀ s : Fin K, (trajRingEdges x τ s).card =
      ∑ a : Fin j, if (τ a s).isSome then 1 else 0 := fun s => by
    have hle1 := hAtMostOne s
    by_cases hex : ∃ a : Fin j, (τ a s).isSome
    · rcases hex with ⟨a0, ha0⟩
      have huniq : ∀ a : Fin j, (τ a s).isSome → a = a0 := fun a ha => by
        by_contra hne
        have h2 : 2 ≤ (Finset.univ.filter (fun a' : Fin j => (τ a' s).isSome)).card := by
          have hsub : ({a, a0} : Finset (Fin j)) ⊆ Finset.univ.filter (fun a' : Fin j => (τ a' s).isSome) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩
          exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
        omega
      cases hτ : τ a0 s with
      | none => simp [hτ] at ha0
      | some dir =>
        have hset : trajRingEdges x τ s = {dirEdge (trajPos x τ a0.val s.val) dir} := by
          ext e; simp only [trajRingEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨a, ha⟩
            have hsome : (τ a s).isSome := by cases h' : τ a s <;> simp [h'] at ha ⊢
            have haeq := huniq a hsome; subst haeq; simpa [hτ] using ha
          · intro rfl; exact ⟨a0, by simp [hτ]⟩
        have hsum : (∑ a : Fin j, if (τ a s).isSome then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single a0]
          · simp [ha0]
          · intro a _ hne
            have hns : ¬ (τ a s).isSome := fun hs => hne (huniq a hs)
            simp [hns]
          · intro h; exact absurd (Finset.mem_univ a0) h
        rw [hset, Finset.card_singleton, hsum]
    · push Not at hex
      have hset : trajRingEdges x τ s = ∅ := by
        ext e; simp only [trajRingEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, ha⟩
        have hns := hex a
        cases hτ : τ a s with
        | none => simp [hτ] at ha
        | some dir => simp [hτ] at hns
      have hsum : (∑ a : Fin j, if (τ a s).isSome then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [hex a]
      rw [hset, Finset.card_empty, hsum]
  have hk_sum : (∑ i : Fin S.card, kS i) = trajJumpCount τ := by
    have h1 : (∑ i : Fin S.card, kS i) = ∑ p ∈ S, if p.2 ∈ trajRingEdges x τ p.1 then 1 else 0 := by
      rw [Fintype.sum_equiv eqS _ (fun p : {p // p ∈ S} => if p.1.2 ∈ trajRingEdges x τ p.1.1 then 1 else 0)
        (fun _ => rfl)]
      exact Finset.sum_coe_sort S (fun p => if p.2 ∈ trajRingEdges x τ p.1 then 1 else 0)
    rw [h1]
    dsimp only [S]
    rw [Finset.sum_biUnion (fun s₁ _ s₂ _ h => hS_disj (Set.mem_univ s₁) (Set.mem_univ s₂) h)]
    have h2 : ∀ s : Fin K, (∑ p ∈ (trajAllEdges x τ s).image (fun e => (s, e)),
          if p.2 ∈ trajRingEdges x τ p.1 then 1 else 0) = (trajRingEdges x τ s).card := fun s => by
      rw [Finset.sum_image (fun _ _ _ _ h => congr_arg Prod.snd h)]
      dsimp only; rw [← Finset.card_filter]
      congr 1; ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro he; exact Finset.mem_union_right _ he
    simp_rw [h2, hRing_card]; rw [Finset.sum_comm]; rfl
  rw [hk_sum]
  have hexp_ge : Real.exp (-2 * (d : ℝ) * (trajJumpCount τ : ℝ) * Δ) * Real.exp (-2 * (d : ℝ) * (j : ℝ) * β) ≤
      Real.exp (-(S.card : ℝ) * Δ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hKΔ : (K : ℝ) * Δ = β := mul_div_cancel₀ β hKrpos.ne'
    have hScast : (S.card : ℝ) ≤ 2 * (d : ℝ) * (j : ℝ) * (K : ℝ) + 2 * (d : ℝ) * (trajJumpCount τ : ℝ) := by
      exact_mod_cast hS_le
    have hmul := mul_le_mul_of_nonneg_right hScast hΔ_pos.le
    have hrhs : (2 * (d : ℝ) * (j : ℝ) * (K : ℝ) + 2 * (d : ℝ) * (trajJumpCount τ : ℝ)) * Δ =
        2 * (d : ℝ) * (j : ℝ) * β + 2 * (d : ℝ) * (trajJumpCount τ : ℝ) * Δ := by
      rw [add_mul, mul_assoc (2 * (d : ℝ) * (j : ℝ)), hKΔ]
    linarith
  have hre : Real.exp (-2 * (d : ℝ) * (trajJumpCount τ : ℝ) * Δ) *
        (Real.exp (-2 * (d : ℝ) * (j : ℝ) * β) * Δ ^ trajJumpCount τ) =
      (Real.exp (-2 * (d : ℝ) * (trajJumpCount τ : ℝ) * Δ) * Real.exp (-2 * (d : ℝ) * (j : ℝ) * β)) *
        Δ ^ trajJumpCount τ := by ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right hexp_ge (pow_nonneg hΔ_pos.le _)

/-- Pairwise disjointness of `BellsFollow τ` over valid non-colliding trajectories `τ`. -/
lemma BellsFollow_pairwiseDisjoint {d j K : ℕ} {β : ℝ} {Ω : Type}
    (bells : LatEdge d → Ω → Finset ℝ) (x : Lat d)
    (τ₁ τ₂ : Fin j → Fin K → Option (RwDir d))
    (h1_one : ∀ s : Fin K, (Finset.univ.filter (fun a : Fin j => (τ₁ a s).isSome)).card ≤ 1)
    (h1_sep : ∀ a b : Fin j, a ≠ b → ∀ s : Fin (K + 1),
      2 ≤ l1Dist (trajPos x τ₁ a.val s.val) (trajPos x τ₁ b.val s.val))
    (h2_one : ∀ s : Fin K, (Finset.univ.filter (fun a : Fin j => (τ₂ a s).isSome)).card ≤ 1)
    (h2_sep : ∀ a b : Fin j, a ≠ b → ∀ s : Fin (K + 1),
      2 ≤ l1Dist (trajPos x τ₂ a.val s.val) (trajPos x τ₂ b.val s.val))
    (hne : τ₁ ≠ τ₂) :
    Disjoint (BellsFollow bells β x τ₁) (BellsFollow bells β x τ₂) := by
  have hcount_inc : ∀ (τ : Fin j → Fin K → Option (RwDir d)),
      (∀ s : Fin K, (Finset.univ.filter (fun a : Fin j => (τ a s).isSome)).card ≤ 1) →
      (∀ a b : Fin j, a ≠ b → ∀ s : Fin (K + 1), 2 ≤ l1Dist (trajPos x τ a.val s.val) (trajPos x τ b.val s.val)) →
      ∀ ω ∈ BellsFollow bells β x τ, ∀ (a : Fin j) (s : Fin K) (e : LatEdge d),
        frozenTouches e (trajPos x τ a.val s.val) →
        clockCount bells e ((s.val : ℝ) * (β / (K : ℝ))) (((s.val + 1 : ℕ) : ℝ) * (β / (K : ℝ))) ω =
          match τ a s with
          | none => 0
          | some dir => if e = dirEdge (trajPos x τ a.val s.val) dir then 1 else 0 := by
    intro τ hone hsep ω hω a s e hte
    have he_all : e ∈ trajAllEdges x τ s := by
      by_cases hr : e ∈ trajRingEdges x τ s
      · exact Finset.mem_union_right _ hr
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩, hr⟩)
        cases τ a s
        · exact (mem_incidentEdges_iff _ _).mpr hte
        · exact Finset.mem_union_left _ ((mem_incidentEdges_iff _ _).mpr hte)
    have hc := hω s e he_all
    rw [hc]
    cases hτ : τ a s with
    | none =>
      have hnotR : e ∉ trajRingEdges x τ s := by
        intro hr
        rcases Finset.mem_biUnion.mp hr with ⟨b, _, hb⟩
        cases hτb : τ b s with
        | none => simp [hτb] at hb
        | some dir =>
          simp only [hτb, Finset.mem_singleton] at hb; subst hb
          have hba : b ≠ a := fun heq => by subst heq; rw [hτ] at hτb; cases hτb
          have hd1 := hsep b a hba ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
          have hd2 := hsep b a hba ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩
          rw [trajPos_succ_slice x τ b s, hτb, trajPos_succ_slice x τ a s, hτ] at hd2
          exact not_touches_of_l1Dist_ge_two hd1 hd2 hte
      simp [hnotR]
    | some dir =>
      by_cases heq : e = dirEdge (trajPos x τ a.val s.val) dir
      · subst heq
        have hmemR : dirEdge (trajPos x τ a.val s.val) dir ∈ trajRingEdges x τ s :=
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by simp [hτ]⟩
        simp [hmemR]
      · have hnotR : e ∉ trajRingEdges x τ s := by
          intro hr
          rcases Finset.mem_biUnion.mp hr with ⟨b, _, hb⟩
          cases hτb : τ b s with
          | none => simp [hτb] at hb
          | some dir' =>
            simp only [hτb, Finset.mem_singleton] at hb
            have hba : b = a := by
              by_contra hba_ne
              have h2 : 2 ≤ (Finset.univ.filter (fun a' : Fin j => (τ a' s).isSome)).card := by
                have hsub : ({a, b} : Finset (Fin j)) ⊆ Finset.univ.filter (fun a' : Fin j => (τ a' s).isSome) := by
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτ]⟩
                  · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτb]⟩
                exact (Finset.card_pair (Ne.symm hba_ne)).symm.le.trans (Finset.card_le_card hsub)
              linarith [hone s]
            subst hba; rw [hτ] at hτb; cases hτb; exact heq hb
        simp [heq, hnotR]
  rw [Set.disjoint_left]
  intro ω hω1 hω2
  apply hne
  have hstep_strand : ∀ (a : Fin j), trajPos x τ₁ a.val 0 = trajPos x τ₂ a.val 0 →
      ∀ s : ℕ, s ≤ K → trajPos x τ₁ a.val s = trajPos x τ₂ a.val s ∧
        ∀ s' : Fin K, s'.val < s → τ₁ a s' = τ₂ a s' := fun a hpos0 => by
    intro s; induction s with
    | zero => intro _; exact ⟨hpos0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ s ih =>
      intro hsK
      obtain ⟨hpos, hprev⟩ := ih (Nat.le_of_succ_le hsK)
      set sf : Fin K := ⟨s, Nat.lt_of_succ_le hsK⟩
      have hτeq : τ₁ a sf = τ₂ a sf := by
        have c1 := fun e hte => hcount_inc τ₁ h1_one h1_sep ω hω1 a sf e hte
        have c2 := fun e hte => hcount_inc τ₂ h2_one h2_sep ω hω2 a sf e (hpos ▸ hte)
        cases h1 : τ₁ a sf with
        | none =>
          cases h2 : τ₂ a sf with
          | none => rfl
          | some dir2 =>
            have e0 := c1 (dirEdge (trajPos x τ₁ a.val s) dir2) (dirEdge_touches_start _ _)
            have e1 := c2 (dirEdge (trajPos x τ₁ a.val s) dir2) (dirEdge_touches_start _ _)
            rw [h1] at e0; rw [h2, ← hpos] at e1; dsimp only at e0 e1; simp only [↓reduceIte] at e1; omega
        | some dir1 =>
          cases h2 : τ₂ a sf with
          | none =>
            have e0 := c1 (dirEdge (trajPos x τ₁ a.val s) dir1) (dirEdge_touches_start _ _)
            have e1 := c2 (dirEdge (trajPos x τ₁ a.val s) dir1) (dirEdge_touches_start _ _)
            rw [h1] at e0; rw [h2] at e1; dsimp only [sf] at e0 e1; simp only [↓reduceIte] at e0; omega
          | some dir2 =>
            have e0 := c1 (dirEdge (trajPos x τ₁ a.val s) dir1) (dirEdge_touches_start _ _)
            have e1 := c2 (dirEdge (trajPos x τ₁ a.val s) dir1) (dirEdge_touches_start _ _)
            rw [h1] at e0; rw [h2, ← hpos] at e1; dsimp only [sf] at e0 e1; simp only [↓reduceIte] at e0
            by_cases heq : dirEdge (trajPos x τ₁ a.val s) dir1 = dirEdge (trajPos x τ₁ a.val s) dir2
            · exact congr_arg some (dirEdge_injective _ heq)
            · simp only [eq_false heq, ite_false] at e1; omega
      refine ⟨?_, fun s' hs' => ?_⟩
      · rw [trajPos_succ_slice x τ₁ a sf, trajPos_succ_slice x τ₂ a sf, hτeq, hpos]
      · by_cases hlt : s'.val < s
        · exact hprev s' hlt
        · have heq : s' = sf := Fin.ext (by dsimp only [sf]; omega)
          rw [heq]; exact hτeq
  have hall : ∀ (a : ℕ) (ha : a < j),
      trajPos x τ₁ a 0 = trajPos x τ₂ a 0 ∧
      ∀ s : Fin K, τ₁ ⟨a, ha⟩ s = τ₂ ⟨a, ha⟩ s := by
    intro a
    induction a with
    | zero =>
      intro h0
      have h0eq : trajPos x τ₁ 0 0 = trajPos x τ₂ 0 0 := by simp [trajPos]
      exact ⟨h0eq, fun s => (hstep_strand ⟨0, h0⟩ h0eq K le_rfl).2 s s.isLt⟩
    | succ a ih =>
      intro ha
      obtain ⟨hpos_a, _⟩ := ih (Nat.lt_of_succ_lt ha)
      have hK_eq : trajPos x τ₁ a K = trajPos x τ₂ a K :=
        (hstep_strand ⟨a, Nat.lt_of_succ_lt ha⟩ hpos_a K le_rfl).1
      have hpos_next : trajPos x τ₁ (a + 1) 0 = trajPos x τ₂ (a + 1) 0 := by
        rw [trajPos_next_strand, trajPos_next_strand]; exact hK_eq
      exact ⟨hpos_next, fun s => (hstep_strand ⟨a + 1, ha⟩ hpos_next K le_rfl).2 s s.isLt⟩
  funext a s
  exact (hall a.val a.isLt).2 s

/-- Deterministic trajectory tracing: if `ω ∈ BellsFollow τ`, then along every strand `a : Fin j`
and up to every slice boundary `s ≤ K`, `frozenStep` connects `(0, trajPos x τ a 0)` to
`(t_last, trajPos x τ a s)` with no bell touching `trajPos x τ a s` in `(t_last, s * Δ]`. -/
lemma BellsFollow_strand_witness {d j K : ℕ} {β : ℝ} (hβ : 0 < β) (hK : 0 < K)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (x : Lat d) (τ : Fin j → Fin K → Option (RwDir d))
    (hAtMostOne : ∀ s : Fin K, (Finset.univ.filter (fun a : Fin j => (τ a s).isSome)).card ≤ 1)
    (hSep : ∀ a b : Fin j, a ≠ b → ∀ s : Fin (K + 1),
      2 ≤ l1Dist (trajPos x τ a.val s.val) (trajPos x τ b.val s.val))
    {ω : Ω} (hω : ω ∈ BellsFollow bells β x τ) (a : Fin j) :
    let Δ := β / (K : ℝ)
    ∀ s : ℕ, s ≤ K →
      ∃ t_last : ℝ, t_last ≤ (s : ℝ) * Δ ∧
        Relation.ReflTransGen (frozenStep bells ω) (0, trajPos x τ a.val 0) (t_last, trajPos x τ a.val s) ∧
        ∀ e, frozenTouches e (trajPos x τ a.val s) → ∀ u ∈ bells e ω, u ≤ (s : ℝ) * Δ → u ≤ t_last := by
  intro Δ
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hΔ_pos : 0 < Δ := div_pos hβ hKrpos
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨0, by simp, Relation.ReflTransGen.refl, fun _ _ _ _ hu0 => ?_⟩
    simpa only [Nat.cast_zero, zero_mul] using hu0
  | succ s ih =>
    intro hsK
    obtain ⟨t_last, ht_le, hpath, hquiet_prev⟩ := ih (Nat.le_of_succ_le hsK)
    set sf : Fin K := ⟨s, Nat.lt_of_succ_le hsK⟩
    set v := trajPos x τ a.val s
    have hcount_inc : ∀ e : LatEdge d, frozenTouches e v →
        clockCount bells e ((s : ℝ) * Δ) (((s + 1 : ℕ) : ℝ) * Δ) ω =
          match τ a sf with
          | none => 0
          | some dir => if e = dirEdge v dir then 1 else 0 := fun e hte => by
      have he_all : e ∈ trajAllEdges x τ sf := by
        by_cases hr : e ∈ trajRingEdges x τ sf
        · exact Finset.mem_union_right _ hr
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩, hr⟩)
          cases τ a sf
          · exact (mem_incidentEdges_iff _ _).mpr hte
          · exact Finset.mem_union_left _ ((mem_incidentEdges_iff _ _).mpr hte)
      rw [hω sf e he_all]
      cases hτ : τ a sf with
      | none =>
        have hnotR : e ∉ trajRingEdges x τ sf := by
          intro hr; rcases Finset.mem_biUnion.mp hr with ⟨b, _, hb⟩
          cases hτb : τ b sf with
          | none => simp [hτb] at hb
          | some dir =>
            simp only [hτb, Finset.mem_singleton] at hb; subst hb
            have hba : b ≠ a := fun heq => by subst heq; rw [hτ] at hτb; cases hτb
            have hd1 := hSep b a hba ⟨s, Nat.lt_succ_of_lt sf.isLt⟩
            have hd2 := hSep b a hba ⟨s + 1, Nat.succ_lt_succ sf.isLt⟩
            rw [trajPos_succ_slice x τ b sf, hτb, trajPos_succ_slice x τ a sf, hτ] at hd2
            exact not_touches_of_l1Dist_ge_two hd1 hd2 hte
        simp [hnotR]
      | some dir =>
        by_cases heq : e = dirEdge v dir
        · subst heq
          have hmemR : dirEdge v dir ∈ trajRingEdges x τ sf :=
            Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by simp [hτ, v, sf]⟩
          simp [hmemR]
        · have hnotR : e ∉ trajRingEdges x τ sf := by
            intro hr; rcases Finset.mem_biUnion.mp hr with ⟨b, _, hb⟩
            cases hτb : τ b sf with
            | none => simp [hτb] at hb
            | some dir' =>
              simp only [hτb, Finset.mem_singleton] at hb
              have hba : b = a := by
                by_contra hne
                have h2 : 2 ≤ (Finset.univ.filter (fun a' : Fin j => (τ a' sf).isSome)).card := by
                  have hsub : ({a, b} : Finset (Fin j)) ⊆ Finset.univ.filter (fun a' : Fin j => (τ a' sf).isSome) := by
                    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτ]⟩
                    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτb]⟩
                  exact (Finset.card_pair (Ne.symm hne)).symm.le.trans (Finset.card_le_card hsub)
                linarith [hAtMostOne sf]
              subst hba; rw [hτ] at hτb; cases hτb; exact heq hb
          simp [heq, hnotR]
    rw [trajPos_succ_slice x τ a sf]
    cases hτ : τ a sf with
    | none =>
      refine ⟨t_last, ht_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ s) hΔ_pos.le),
        hpath, fun e hte u hu hu_le => ?_⟩
      by_cases hus : u ≤ (s : ℝ) * Δ
      · exact hquiet_prev e hte u hu hus
      · push Not at hus
        have hc0 := hcount_inc e hte
        rw [hτ] at hc0; dsimp only at hc0
        have hmem : u ∈ (bells e ω).filter (fun w => (s : ℝ) * Δ < w ∧ w ≤ ((s + 1 : ℕ) : ℝ) * Δ) :=
          Finset.mem_filter.mpr ⟨hu, hus, hu_le⟩
        have hpos : 0 < clockCount bells e ((s : ℝ) * Δ) (((s + 1 : ℕ) : ℝ) * Δ) ω :=
          Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    | some dir =>
      set v' := v + rwDirVec dir
      set eStar := dirEdge v dir
      have hcount_star : clockCount bells eStar ((s : ℝ) * Δ) (((s + 1 : ℕ) : ℝ) * Δ) ω = 1 := by
        have h := hcount_inc eStar (dirEdge_touches_start v dir)
        rw [hτ] at h; dsimp only [eStar] at h ⊢; simp only [↓reduceIte] at h; exact h
      obtain ⟨uStar, huStar_eq⟩ := Finset.card_eq_one.mp hcount_star
      have huStar_mem : uStar ∈ (bells eStar ω).filter (fun w => (s : ℝ) * Δ < w ∧ w ≤ ((s + 1 : ℕ) : ℝ) * Δ) := by
        rw [huStar_eq]; exact Finset.mem_singleton_self uStar
      rcases Finset.mem_filter.mp huStar_mem with ⟨huStar_bell, huStar_gt, huStar_le⟩
      have huniq_star : ∀ u ∈ bells eStar ω, (s : ℝ) * Δ < u → u ≤ ((s + 1 : ℕ) : ℝ) * Δ → u = uStar := fun u hu h1 h2 => by
        have hm : u ∈ (bells eStar ω).filter (fun w => (s : ℝ) * Δ < w ∧ w ≤ ((s + 1 : ℕ) : ℝ) * Δ) :=
          Finset.mem_filter.mpr ⟨hu, h1, h2⟩
        rw [huStar_eq] at hm; exact Finset.mem_singleton.mp hm
      have hquiet_step : frozenQuiet bells ω v t_last uStar := by
        intro e hte u hu hu_gt hu_lt
        by_cases hus : u ≤ (s : ℝ) * Δ
        · exact not_le.mpr hu_gt (hquiet_prev e hte u hu hus)
        · push Not at hus
          by_cases he : e = eStar
          · subst he
            have := huniq_star u hu hus (hu_lt.le.trans huStar_le)
            linarith
          · have hc0 := hcount_inc e hte
            rw [hτ] at hc0; dsimp only at hc0
            have hne_dir : e ≠ dirEdge v dir := he
            simp only [eq_false hne_dir, ite_false] at hc0
            have hpos : 0 < clockCount bells e ((s : ℝ) * Δ) (((s + 1 : ℕ) : ℝ) * Δ) ω :=
              Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hus, hu_lt.le.trans huStar_le⟩⟩
            omega
      have hstep : frozenStep bells ω (t_last, v) (uStar, v') :=
        ⟨lt_of_le_of_lt ht_le huStar_gt, hquiet_step, eStar, huStar_bell, dirEdge_endpoints v dir⟩
      have hcount_v' : ∀ e : LatEdge d, frozenTouches e v' → e ≠ eStar →
          clockCount bells e ((s : ℝ) * Δ) (((s + 1 : ℕ) : ℝ) * Δ) ω = 0 := fun e hte hne => by
        have hnotR : e ∉ trajRingEdges x τ sf := by
          intro hr; rcases Finset.mem_biUnion.mp hr with ⟨b, _, hb⟩
          cases hτb : τ b sf with
          | none => simp [hτb] at hb
          | some dir' =>
            simp only [hτb, Finset.mem_singleton] at hb
            have hba : b = a := by
              by_contra hba_ne
              have h2 : 2 ≤ (Finset.univ.filter (fun a' : Fin j => (τ a' sf).isSome)).card := by
                have hsub : ({a, b} : Finset (Fin j)) ⊆ Finset.univ.filter (fun a' : Fin j => (τ a' sf).isSome) := by
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτ]⟩
                  · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτb]⟩
                exact (Finset.card_pair (Ne.symm hba_ne)).symm.le.trans (Finset.card_le_card hsub)
              linarith [hAtMostOne sf]
            subst hba; rw [hτ] at hτb; cases hτb; exact hne hb
        have he_all : e ∈ trajAllEdges x τ sf :=
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by
            simp only [hτ]; exact Finset.mem_union_right _ ((mem_incidentEdges_iff _ _).mpr hte)⟩, hnotR⟩)
        rw [hω sf e he_all]; simp [hnotR]
      refine ⟨uStar, huStar_le, Relation.ReflTransGen.tail hpath hstep, fun e hte u hu hu_le => ?_⟩
      by_contra hgt; push Not at hgt
      have hus : (s : ℝ) * Δ < u := lt_trans huStar_gt hgt
      by_cases he : e = eStar
      · subst he; exact absurd (huniq_star u hu hus hu_le) hgt.ne'
      · have hc0 := hcount_v' e hte he
        have hpos : 0 < clockCount bells e ((s : ℝ) * Δ) (((s + 1 : ℕ) : ℝ) * Δ) ω :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hus, hu_le⟩⟩
        omega

/-- Exact recording map `recX` from `proof.lean`. -/
def recX {d : ℕ} {Ω : Type} (π : ℝ → Ω → Equiv.Perm (Lat d)) (β : ℝ)
    (ω : Ω) (x : Lat d) (j : ℕ) : ℕ × (ℚ → Lat d) :=
  (j, fun u : ℚ =>
    let t := min (j : ℝ) (max 0 (u : ℝ))
    π ((t - (⌊t⌋₊ : ℝ)) * β) ω (Nat.iterate (π β ω : Lat d → Lat d) ⌊t⌋₊ x))

/-- Exact recording map `recY` from `proof.lean`. -/
def recY {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (β : ℝ)
    (ξ : Ξ) (x : Lat d) (j : ℕ) : ℕ × (ℚ → Lat d) :=
  (j, fun u : ℚ => rwPos N x ξ (min (j : ℝ) (max 0 (u : ℝ)) * β))

end RefWalkTrajectories

end TothCapstone

end

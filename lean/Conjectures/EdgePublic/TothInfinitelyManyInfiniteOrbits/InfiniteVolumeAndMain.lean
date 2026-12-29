import Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits.ClockCoupling
import Conjectures.EdgePublic.TothJointSoftPinLimit
import Conjectures.EdgePublic.TothLastTestsAndOrbitCount

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section InfiniteVolumeAndMain

/-! ## Section 1: Frozen Clock-Model Trajectory Predicates & Lattice Walks -/

/-- Exact edge-tip definition matching the frozen statement verbatim. -/
def frozenTip {d : ℕ} (e : LatEdge d) : Lat d :=
  fun j => e.1 j + (if j = e.2 then 1 else 0)

lemma frozenTip_eq_latTip {d : ℕ} (e : LatEdge d) : frozenTip e = latTip e := by
  funext j
  by_cases hj : j = e.2
  · subst hj; simp [frozenTip, latTip]
  · simp [frozenTip, latTip, hj]

lemma frozenTip_ne {d : ℕ} (e : LatEdge d) : e.1 ≠ frozenTip e := by
  intro h
  have h1 := congr_fun h e.2
  simp [frozenTip] at h1

def frozenTouches {d : ℕ} (e : LatEdge d) (x : Lat d) : Prop :=
  x = e.1 ∨ x = frozenTip e

def frozenQuiet {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (ω : Ω) (x : Lat d) (s t : ℝ) : Prop :=
  ∀ e, frozenTouches e x → ∀ u ∈ bells e ω, s < u → u < t → False

def frozenStep {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (ω : Ω) (p r : ℝ × Lat d) : Prop :=
  p.1 < r.1 ∧ frozenQuiet bells ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = frozenTip e) ∨ (p.2 = frozenTip e ∧ r.2 = e.1))

def frozenEndsAt {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (ω : Ω) (x y : Lat d) : Prop :=
  ∃ t : ℝ, Relation.ReflTransGen (frozenStep bells ω) (0, x) (t, y) ∧
    (∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t)

/-- One lattice step from `x` in signed coordinate direction `(j, b)`. -/
def latStep {d : ℕ} (x : Lat d) (dir : Fin d × Bool) : Lat d :=
  Function.update x dir.1 (if dir.2 then x dir.1 + 1 else x dir.1 - 1)

/-- The lattice edge traversed by `latStep x dir`. -/
def latStepEdge {d : ℕ} (x : Lat d) (dir : Fin d × Bool) : LatEdge d :=
  if dir.2 then (x, dir.1) else (Function.update x dir.1 (x dir.1 - 1), dir.1)

lemma latStepEdge_endpoints {d : ℕ} (x : Lat d) (dir : Fin d × Bool) :
    ((latStepEdge x dir).1 = x ∧ frozenTip (latStepEdge x dir) = latStep x dir) ∨
    (frozenTip (latStepEdge x dir) = x ∧ (latStepEdge x dir).1 = latStep x dir) := by
  cases hb : dir.2
  · right
    simp only [latStepEdge, latStep, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, trivial⟩
    funext j
    by_cases hj : j = dir.1
    · subst hj; simp [frozenTip]
    · simp [frozenTip, hj]
  · left
    simp only [latStepEdge, latStep, hb, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    funext j
    by_cases hj : j = dir.1
    · subst hj; simp [frozenTip]
    · simp [frozenTip, hj]

/-- Position along a lattice walk starting at `x` with step directions `dirs : Fin m → Fin d × Bool`. -/
def walkPos {d m : ℕ} (x : Lat d) (dirs : Fin m → Fin d × Bool) : ℕ → Lat d
  | 0 => x
  | r + 1 => if h : r < m then latStep (walkPos x dirs r) (dirs ⟨r, h⟩) else walkPos x dirs r

/-- The `r`-th lattice edge traversed by the walk `(x, dirs)`. -/
def chronWalkEdge {d m : ℕ} (x : Lat d) (dirs : Fin m → Fin d × Bool) (r : Fin m) : LatEdge d :=
  latStepEdge (walkPos x dirs r.val) (dirs r)

/-! ## Section 2: Dyadic Chronological Path Bounds (Forward & Backward) and `GoodInf` -/

abbrev MonoSeq (n m : ℕ) := {s : Fin m → Fin (2 ^ n) // StrictMono s}
abbrev AntiSeq (n m : ℕ) := {s : Fin m → Fin (2 ^ n) // StrictAnti s}

private lemma strictMono_eq_of_range_eq {m N : ℕ} {f g : Fin m → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  by_contra hne
  have hex : ∃ i : Fin m, f i ≠ g i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hexNat : ∃ k : ℕ, ∃ hk : k < m, f ⟨k, hk⟩ ≠ g ⟨k, hk⟩ := by
    rcases hex with ⟨i, hi⟩; exact ⟨i.val, i.isLt, hi⟩
  set k0 := Nat.find hexNat
  obtain ⟨hk0, hne0⟩ := Nat.find_spec hexNat
  have hprev : ∀ j : Fin m, j.val < k0 → f j = g j := fun j hj => by
    by_contra hjne
    have := Nat.find_min' hexNat ⟨j.isLt, hjne⟩
    omega
  have hcase : ∀ {f₁ g₁ : Fin m → Fin N}, StrictMono f₁ → StrictMono g₁ →
      Set.range f₁ = Set.range g₁ →
      (∀ j : Fin m, j.val < k0 → f₁ j = g₁ j) →
      f₁ ⟨k0, hk0⟩ < g₁ ⟨k0, hk0⟩ → False := by
    intro f₁ g₁ hf₁ hg₁ hrg hp hlt
    have hmem : f₁ ⟨k0, hk0⟩ ∈ Set.range g₁ := hrg ▸ ⟨⟨k0, hk0⟩, rfl⟩
    rcases hmem with ⟨j, hj⟩
    by_cases hjk : j.val < k0
    · have h1 : f₁ j = g₁ j := hp j hjk
      have h2 : f₁ j < f₁ ⟨k0, hk0⟩ := hf₁ (show j < ⟨k0, hk0⟩ from hjk)
      rw [h1, hj] at h2; exact lt_irrefl _ h2
    · have hge : (⟨k0, hk0⟩ : Fin m) ≤ j := by show k0 ≤ j.val; omega
      have h2 : g₁ ⟨k0, hk0⟩ ≤ g₁ j := hg₁.monotone hge
      rw [hj] at h2; exact not_lt_of_ge h2 hlt
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · exact hcase hf hg hrange hprev hlt
  · exact hcase hg hf hrange.symm (fun j hj => (hprev j hj).symm) hgt

lemma card_MonoSeq_le (n m : ℕ) :
    (Fintype.card (MonoSeq n m) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ) := by
  let Φ : MonoSeq n m × Equiv.Perm (Fin m) → (Fin m → Fin (2 ^ n)) := fun p => p.1.1 ∘ p.2
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨s₁, hs₁⟩, σ₁⟩ ⟨⟨s₂, hs₂⟩, σ₂⟩ h
    have hrg : Set.range s₁ = Set.range s₂ := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨σ₂ (σ₁.symm i), ?_⟩
        have h1 := congr_fun h (σ₁.symm i)
        simpa [Φ] using h1.symm
      · rintro ⟨i, rfl⟩
        refine ⟨σ₁ (σ₂.symm i), ?_⟩
        have h1 := congr_fun h (σ₂.symm i)
        simpa [Φ] using h1
    have hs_eq : s₁ = s₂ := strictMono_eq_of_range_eq hs₁ hs₂ hrg
    subst hs_eq
    have hσ : σ₁ = σ₂ := Equiv.ext fun i => hs₁.injective (congr_fun h i)
    subst hσ; rfl
  have hcard : Fintype.card (MonoSeq n m) * Nat.factorial m ≤ (2 ^ n) ^ m := by
    have h1 := Fintype.card_le_of_injective Φ hinj
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [le_div_iff₀ hfac_pos]
  exact_mod_cast hcard

lemma card_AntiSeq_eq (n m : ℕ) : Fintype.card (AntiSeq n m) = Fintype.card (MonoSeq n m) := by
  let e : AntiSeq n m ≃ MonoSeq n m :=
    { toFun := fun s => ⟨fun i => s.1 i.rev, fun i j hij => s.2 (Fin.rev_lt_rev.mpr hij)⟩
      invFun := fun s => ⟨fun i => s.1 i.rev, fun i j hij => s.2 (Fin.rev_lt_rev.mpr hij)⟩
      left_inv := fun s => Subtype.ext (funext fun i => by simp)
      right_inv := fun s => Subtype.ext (funext fun i => by simp) }
  exact Fintype.card_congr e

lemma card_AntiSeq_le (n m : ℕ) :
    (Fintype.card (AntiSeq n m) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ) := by
  rw [card_AntiSeq_eq]; exact card_MonoSeq_le n m

/-- Measurable event that there is a strictly increasing dyadic chronological walk of length `m`
from `x` at dyadic resolution `2^n`. -/
def FwdPathDyadic {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (x : Lat d) (m n : ℕ) : Set Ω :=
  ⋃ dirs : Fin m → Fin d × Bool, ⋃ s : MonoSeq n m,
    {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
      (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
      ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}

/-- Measurable event that there is a strictly decreasing dyadic chronological walk of length `m`
from `x` at dyadic resolution `2^n`. -/
def BwdPathDyadic {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (x : Lat d) (m n : ℕ) : Set Ω :=
  ⋃ dirs : Fin m → Fin d × Bool, ⋃ s : AntiSeq n m,
    {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
      (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
      ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}

lemma measurableSet_FwdPathDyadic {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (β : ℝ) (x : Lat d) (m n : ℕ) :
    MeasurableSet (FwdPathDyadic bells β x m n) :=
  MeasurableSet.iUnion fun dirs => MeasurableSet.iUnion fun s => by
    have hrew : {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} =
        ⋂ r : Fin m, {ω | 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} := by ext ω; simp
    rw [hrew]
    exact MeasurableSet.iInter fun _ => measurableSet_clockCount_ge hMeas _ _ _ 1

lemma measurableSet_BwdPathDyadic {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (β : ℝ) (x : Lat d) (m n : ℕ) :
    MeasurableSet (BwdPathDyadic bells β x m n) :=
  MeasurableSet.iUnion fun dirs => MeasurableSet.iUnion fun s => by
    have hrew : {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} =
        ⋂ r : Fin m, {ω | 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} := by ext ω; simp
    rw [hrew]
    exact MeasurableSet.iInter fun _ => measurableSet_clockCount_ge hMeas _ _ _ 1

private lemma split_dyadic_subinterval {d : ℕ} {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    {β : ℝ} {e : LatEdge d} {n : ℕ} {k : Fin (2 ^ n)} {ω : Ω}
    (h1 : 1 ≤ clockCount bells e ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
      (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω) :
    ∃ j : Fin (2 ^ (n + 1)), (j.val = 2 * k.val ∨ j.val = 2 * k.val + 1) ∧
      1 ≤ clockCount bells e ((j.val : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ))
        (((j.val + 1 : ℕ) : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ)) ω := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  obtain ⟨hu_bell, hu_lo, hu_hi⟩ := Finset.mem_filter.mp hu
  set mid : ℝ := ((2 * k.val + 1 : ℕ) : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ)
  have hlo_eq : (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) =
      ((2 * k.val : ℕ) : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ) := by
    have h2 : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    rw [h2]; push_cast; ring
  have hhi_eq : ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) =
      (((2 * k.val + 1) + 1 : ℕ) : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ) := by
    have h2 : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    rw [h2]; push_cast; ring
  by_cases hmid : u ≤ mid
  · refine ⟨⟨2 * k.val, by have := k.isLt; rw [pow_succ]; omega⟩, Or.inl rfl, ?_⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_bell, hlo_eq ▸ hu_lo, hmid⟩⟩
  · push Not at hmid
    refine ⟨⟨2 * k.val + 1, by have := k.isLt; rw [pow_succ]; omega⟩, Or.inr rfl, ?_⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_bell, hmid, hhi_eq ▸ hu_hi⟩⟩

lemma FwdPathDyadic_mono {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (x : Lat d) (m : ℕ) : Monotone (FwdPathDyadic bells β x m) := by
  refine monotone_nat_of_le_succ fun n ω hω => ?_
  rcases Set.mem_iUnion.mp hω with ⟨dirs, h1⟩
  rcases Set.mem_iUnion.mp h1 with ⟨s, hs⟩
  have hchoice : ∀ r : Fin m, ∃ j : Fin (2 ^ (n + 1)),
      (j.val = 2 * (s.1 r).val ∨ j.val = 2 * (s.1 r).val + 1) ∧
      1 ≤ clockCount bells (chronWalkEdge x dirs r) ((j.val : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ))
        (((j.val + 1 : ℕ) : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ)) ω :=
    fun r => split_dyadic_subinterval (hs r)
  let s' : Fin m → Fin (2 ^ (n + 1)) := fun r => Classical.choose (hchoice r)
  have hs'_spec : ∀ r, (s' r).val = 2 * (s.1 r).val ∨ (s' r).val = 2 * (s.1 r).val + 1 :=
    fun r => (Classical.choose_spec (hchoice r)).1
  have hs'_mono : StrictMono s' := fun r₁ r₂ hlt => by
    have hlt_s : (s.1 r₁).val < (s.1 r₂).val := s.2 hlt
    show (s' r₁).val < (s' r₂).val
    rcases hs'_spec r₁ with h1 | h1 <;> rcases hs'_spec r₂ with h2 | h2 <;> omega
  exact Set.mem_iUnion.mpr ⟨dirs, Set.mem_iUnion.mpr ⟨⟨s', hs'_mono⟩,
    fun r => (Classical.choose_spec (hchoice r)).2⟩⟩

lemma BwdPathDyadic_mono {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (x : Lat d) (m : ℕ) : Monotone (BwdPathDyadic bells β x m) := by
  refine monotone_nat_of_le_succ fun n ω hω => ?_
  rcases Set.mem_iUnion.mp hω with ⟨dirs, h1⟩
  rcases Set.mem_iUnion.mp h1 with ⟨s, hs⟩
  have hchoice : ∀ r : Fin m, ∃ j : Fin (2 ^ (n + 1)),
      (j.val = 2 * (s.1 r).val ∨ j.val = 2 * (s.1 r).val + 1) ∧
      1 ≤ clockCount bells (chronWalkEdge x dirs r) ((j.val : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ))
        (((j.val + 1 : ℕ) : ℝ) * β / ((2 ^ (n + 1) : ℕ) : ℝ)) ω :=
    fun r => split_dyadic_subinterval (hs r)
  let s' : Fin m → Fin (2 ^ (n + 1)) := fun r => Classical.choose (hchoice r)
  have hs'_spec : ∀ r, (s' r).val = 2 * (s.1 r).val ∨ (s' r).val = 2 * (s.1 r).val + 1 :=
    fun r => (Classical.choose_spec (hchoice r)).1
  have hs'_anti : StrictAnti s' := fun r₁ r₂ hlt => by
    have hgt_s : (s.1 r₂).val < (s.1 r₁).val := s.2 hlt
    show (s' r₂).val < (s' r₁).val
    rcases hs'_spec r₁ with h1 | h1 <;> rcases hs'_spec r₂ with h2 | h2 <;> omega
  exact Set.mem_iUnion.mpr ⟨dirs, Set.mem_iUnion.mpr ⟨⟨s', hs'_anti⟩,
    fun r => (Classical.choose_spec (hchoice r)).2⟩⟩

private lemma measure_single_chron_chain_le {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {m n : ℕ} (edge : Fin m → LatEdge d) (s : Fin m → Fin (2 ^ n)) (hs_inj : Function.Injective s) :
    (μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (edge r)
      (((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
      ((((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}).toReal ≤
    (β / ((2 ^ n : ℕ) : ℝ)) ^ m := by
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hset : {ω | ∀ r : Fin m, 1 ≤ clockCount bells (edge r)
      (((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
      ((((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} =
      {ω | ∀ r : Fin m, decide (1 ≤ clockCount bells (edge r)
        (((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
        ((((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω) = true} := by
    ext ω; simp
  rw [hset, clockCount_joint_indicator μ bells hMeas hPois]
  · calc (∏ r : Fin m, (1 - Real.exp (-((((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
            ((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ)))))
        ≤ ∏ _r : Fin m, (β / ((2 ^ n : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
          · have hdiff : (((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
                ((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
            rw [hdiff]
            have : Real.exp (-(β / ((2 ^ n : ℕ) : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [div_pos hβ h2n_pos])
            linarith
          · have hdiff : (((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
                ((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
            rw [hdiff]
            have := Real.add_one_le_exp (-(β / ((2 ^ n : ℕ) : ℝ))); linarith
      _ = (β / ((2 ^ n : ℕ) : ℝ)) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro r
    refine ⟨by positivity, ?_, ?_⟩
    · apply div_lt_div_of_pos_right _ h2n_pos
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hβ
    · rw [div_le_iff₀ h2n_pos]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (s r).isLt) hβ.le).trans_eq (mul_comm _ _)
  · intro r₁ r₂ hne _
    have hsne : (s r₁).val ≠ (s r₂).val := fun h => hne (hs_inj (Fin.ext h))
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · left; apply div_le_div_of_nonneg_right _ h2n_pos.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hβ.le
    · right; apply div_le_div_of_nonneg_right _ h2n_pos.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hβ.le

lemma measure_iUnion_FwdPathDyadic_le {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (x : Lat d) (m : ℕ) :
    μ (⋃ n : ℕ, FwdPathDyadic bells β x m n) ≤
      ENNReal.ofReal ((2 * (d : ℝ) * β) ^ m / (Nat.factorial m : ℝ)) := by
  rw [(FwdPathDyadic_mono bells β x m).measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hm1 : μ (FwdPathDyadic bells β x m n) ≤
      ∑ dirs : Fin m → Fin d × Bool, ∑ s : MonoSeq n m,
        μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} := by
    refine (measure_iUnion_fintype_le μ _).trans ?_
    exact Finset.sum_le_sum fun dirs _ => measure_iUnion_fintype_le μ _
  have htr : (μ (FwdPathDyadic bells β x m n)).toReal ≤
      ∑ dirs : Fin m → Fin d × Bool, ∑ s : MonoSeq n m,
        (μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}).toReal := by
    have hnt : (∑ dirs : Fin m → Fin d × Bool, ∑ s : MonoSeq n m,
        μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
    refine (ENNReal.toReal_mono hnt hm1).trans_eq ?_
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => measure_ne_top _ _
  have hcard_dirs : (Fintype.card (Fin m → Fin d × Bool) : ℝ) = (2 * (d : ℝ)) ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  calc (μ (FwdPathDyadic bells β x m n)).toReal
      ≤ ∑ _dirs : Fin m → Fin d × Bool, ∑ _s : MonoSeq n m, (β / ((2 ^ n : ℕ) : ℝ)) ^ m :=
        htr.trans (Finset.sum_le_sum fun dirs _ => Finset.sum_le_sum fun s _ =>
          measure_single_chron_chain_le hβ μ bells hMeas hPois (chronWalkEdge x dirs) s.1 s.2.injective)
    _ = (Fintype.card (Fin m → Fin d × Bool) : ℝ) *
          ((Fintype.card (MonoSeq n m) : ℝ) * (β / ((2 ^ n : ℕ) : ℝ)) ^ m) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ)) ^ m * ((((2 ^ n : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ)) * (β / ((2 ^ n : ℕ) : ℝ)) ^ m) := by
        rw [hcard_dirs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (card_MonoSeq_le n m) (by positivity)) (by positivity)
    _ = (2 * (d : ℝ) * β) ^ m / (Nat.factorial m : ℝ) := by
        rw [div_pow]; field_simp [h2n_pos.ne']; ring

lemma measure_iUnion_BwdPathDyadic_le {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (x : Lat d) (m : ℕ) :
    μ (⋃ n : ℕ, BwdPathDyadic bells β x m n) ≤
      ENNReal.ofReal ((2 * (d : ℝ) * β) ^ m / (Nat.factorial m : ℝ)) := by
  rw [(BwdPathDyadic_mono bells β x m).measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hm1 : μ (BwdPathDyadic bells β x m n) ≤
      ∑ dirs : Fin m → Fin d × Bool, ∑ s : AntiSeq n m,
        μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} := by
    refine (measure_iUnion_fintype_le μ _).trans ?_
    exact Finset.sum_le_sum fun dirs _ => measure_iUnion_fintype_le μ _
  have htr : (μ (BwdPathDyadic bells β x m n)).toReal ≤
      ∑ dirs : Fin m → Fin d × Bool, ∑ s : AntiSeq n m,
        (μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}).toReal := by
    have hnt : (∑ dirs : Fin m → Fin d × Bool, ∑ s : AntiSeq n m,
        μ {ω | ∀ r : Fin m, 1 ≤ clockCount bells (chronWalkEdge x dirs r)
          (((s.1 r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
          ((((s.1 r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
    refine (ENNReal.toReal_mono hnt hm1).trans_eq ?_
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => measure_ne_top _ _
  have hcard_dirs : (Fintype.card (Fin m → Fin d × Bool) : ℝ) = (2 * (d : ℝ)) ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  calc (μ (BwdPathDyadic bells β x m n)).toReal
      ≤ ∑ _dirs : Fin m → Fin d × Bool, ∑ _s : AntiSeq n m, (β / ((2 ^ n : ℕ) : ℝ)) ^ m :=
        htr.trans (Finset.sum_le_sum fun dirs _ => Finset.sum_le_sum fun s _ =>
          measure_single_chron_chain_le hβ μ bells hMeas hPois (chronWalkEdge x dirs) s.1 s.2.injective)
    _ = (Fintype.card (Fin m → Fin d × Bool) : ℝ) *
          ((Fintype.card (AntiSeq n m) : ℝ) * (β / ((2 ^ n : ℕ) : ℝ)) ^ m) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ)) ^ m * ((((2 ^ n : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ)) * (β / ((2 ^ n : ℕ) : ℝ)) ^ m) := by
        rw [hcard_dirs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (card_AntiSeq_le n m) (by positivity)) (by positivity)
    _ = (2 * (d : ℝ) * β) ^ m / (Nat.factorial m : ℝ) := by
        rw [div_pow]; field_simp [h2n_pos.ne']; ring

private lemma exists_pow_div_factorial_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ m : ℕ, C ^ m / (Nat.factorial m : ℝ) ≤ ε := by
  set N : ℕ := Nat.ceil (2 * C) + 1
  have h2C : 2 * C ≤ (N : ℝ) := (Nat.le_ceil (2 * C)).trans (by exact_mod_cast Nat.le_succ _)
  have hind : ∀ k : ℕ, C ^ (N + k) / (Nat.factorial (N + k) : ℝ) ≤
      (C ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfac_eq : (Nat.factorial (N + (k + 1)) : ℝ) =
          ((N + k + 1 : ℕ) : ℝ) * (Nat.factorial (N + k) : ℝ) := by
        have : N + (k + 1) = (N + k) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hstep : C / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        have hge : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + k + 1)
        linarith
      calc C ^ (N + (k + 1)) / (Nat.factorial (N + (k + 1)) : ℝ)
          = (C ^ (N + k) / (Nat.factorial (N + k) : ℝ)) * (C / ((N + k + 1 : ℕ) : ℝ)) := by
            rw [hfac_eq, show N + (k + 1) = (N + k) + 1 by omega, pow_succ]; ring
        _ ≤ ((C ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (C ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  set A : ℝ := C ^ N / (Nat.factorial N : ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt (A / ε)
  refine ⟨N + k, (hind k).trans ?_⟩
  have h2k_ge : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h12 : (1 / 2 : ℝ) ^ k = (((2 ^ k : ℕ) : ℝ))⁻¹ := by
    rw [one_div, inv_pow]; push_cast; rfl
  rw [h12, ← div_eq_mul_inv, div_le_iff₀ h2k_pos]
  have h1 : A < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
  have h2 : ε * (k : ℝ) ≤ ε * ((2 ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2k_ge hε.le
  linarith

/-- Measurable null set of realizations admitting arbitrarily long forward or backward chronological walks. -/
def InfPathSet {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ) : Set Ω :=
  (⋃ x : Lat d, ⋂ m : ℕ, ⋃ n : ℕ, FwdPathDyadic bells β x m n) ∪
  (⋃ x : Lat d, ⋂ m : ℕ, ⋃ n : ℕ, BwdPathDyadic bells β x m n)

/-- Measurable full-measure set of well-behaved infinite-volume clock realizations. -/
def GoodInf {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ) : Set Ω :=
  (SimulSet bells β)ᶜ ∩ (InfPathSet bells β)ᶜ

lemma measurableSet_InfPathSet {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (β : ℝ) :
    MeasurableSet (InfPathSet bells β) :=
  (MeasurableSet.iUnion fun x => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    measurableSet_FwdPathDyadic hMeas β x m n).union
  (MeasurableSet.iUnion fun x => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    measurableSet_BwdPathDyadic hMeas β x m n)

lemma measurableSet_GoodInf {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (β : ℝ) :
    MeasurableSet (GoodInf bells β) :=
  (measurableSet_SimulSet hMeas β).compl.inter (measurableSet_InfPathSet hMeas β).compl

lemma measure_InfPathSet_eq_zero {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) :
    μ (InfPathSet bells β) = 0 := by
  have hzero_of_bound : ∀ S : Set Ω,
      (∀ m : ℕ, μ S ≤ ENNReal.ofReal ((2 * (d : ℝ) * β) ^ m / (Nat.factorial m : ℝ))) →
      μ S = 0 := fun S hS => by
    have htr : (μ S).toReal ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨m, hm⟩ := exists_pow_div_factorial_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) * β) hε
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS m)).trans
        ((ENNReal.toReal_ofReal (by positivity)).le.trans hm)
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm htr ENNReal.toReal_nonneg) |>.resolve_right
      (measure_ne_top _ _)
  unfold InfPathSet
  refine measure_union_null ?_ ?_
  · rw [measure_iUnion_null_iff]; intro x
    refine hzero_of_bound _ fun m =>
      (measure_mono (Set.iInter_subset _ m)).trans (measure_iUnion_FwdPathDyadic_le hβ μ bells hMeas hPois x m)
  · rw [measure_iUnion_null_iff]; intro x
    refine hzero_of_bound _ fun m =>
      (measure_mono (Set.iInter_subset _ m)).trans (measure_iUnion_BwdPathDyadic_le hβ μ bells hMeas hPois x m)

lemma measure_GoodInf_compl_eq_zero {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) :
    μ (GoodInf bells β)ᶜ = 0 := by
  unfold GoodInf
  rw [Set.compl_inter, compl_compl, compl_compl]
  exact measure_union_null (measure_SimulSet_eq_zero hβ μ bells hMeas hPois)
    (measure_InfPathSet_eq_zero hβ μ bells hMeas hPois)

/-- Any strictly increasing continuous chronological walk of length `m` witnesses `⋃ n, FwdPathDyadic`. -/
lemma mem_iUnion_FwdPathDyadic_of_chain {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} {x : Lat d} {m : ℕ} (dirs : Fin m → Fin d × Bool) (t : Fin m → ℝ)
    (hStrict : StrictMono t) (hBell : ∀ r : Fin m, t r ∈ bells (chronWalkEdge x dirs r) ω) :
    ω ∈ ⋃ n : ℕ, FwdPathDyadic bells β x m n := by
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  let δ : ℝ := if h : pairs.Nonempty then (pairs.image (fun p => t p.2 - t p.1)).min' (h.image _) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · rcases Finset.mem_image.mp (Finset.min'_mem (pairs.image (fun p => t p.2 - t p.1)) (h.image _)) with ⟨p, hp, heq⟩
      have hlt : t p.1 < t p.2 := hStrict (Finset.mem_filter.mp hp).2
      linarith
    · norm_num
  have hδ_le : ∀ r₁ r₂ : Fin m, r₁ < r₂ → δ ≤ t r₂ - t r₁ := fun r₁ r₂ hlt => by
    have hp : (r₁, r₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hne : pairs.Nonempty := ⟨(r₁, r₂), hp⟩
    dsimp only [δ]; simp only [eq_true hne, dite_true]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(r₁, r₂), hp, rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (β / δ)
  have hstep_lt : β / ((2 ^ n : ℕ) : ℝ) < δ := by
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    rw [div_lt_iff₀ h2n_pos]
    have h1 : β < δ * (n : ℝ) := by have := (div_lt_iff₀ hδ_pos).mp hn; linarith
    have h2 : δ * (n : ℝ) ≤ δ * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2n_ge hδ_pos.le
    linarith
  have hsub : ∀ r : Fin m, ∃ k : Fin (2 ^ n),
      (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) < t r ∧ t r ≤ ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) :=
    fun r => exists_subinterval_of_mem_Ioc hβ (hRange _ ω _ (hBell r)).1 (hRange _ ω _ (hBell r)).2
      (Nat.two_pow_pos n)
  let s : Fin m → Fin (2 ^ n) := fun r => Classical.choose (hsub r)
  have hs_lo : ∀ r, ((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) < t r := fun r => (Classical.choose_spec (hsub r)).1
  have hs_hi : ∀ r, t r ≤ (((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) := fun r => (Classical.choose_spec (hsub r)).2
  have hs_mono : StrictMono s := fun r₁ r₂ hlt => by
    by_contra hge
    have hle : (s r₂).val ≤ (s r₁).val := Nat.le_of_not_lt hge
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hupper : t r₂ ≤ (((s r₁).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) :=
      (hs_hi r₂).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hle) hβ.le) h2n_pos.le)
    have hdiff : (((s r₁).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
        ((s r₁).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    linarith [hδ_le r₁ r₂ hlt, hs_lo r₁]
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨dirs, Set.mem_iUnion.mpr ⟨⟨s, hs_mono⟩, fun r => ?_⟩⟩⟩
  exact Finset.card_pos.mpr ⟨t r, Finset.mem_filter.mpr ⟨hBell r, hs_lo r, hs_hi r⟩⟩

/-- Any strictly decreasing continuous chronological walk of length `m` witnesses `⋃ n, BwdPathDyadic`. -/
lemma mem_iUnion_BwdPathDyadic_of_chain {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} {x : Lat d} {m : ℕ} (dirs : Fin m → Fin d × Bool) (t : Fin m → ℝ)
    (hStrict : StrictAnti t) (hBell : ∀ r : Fin m, t r ∈ bells (chronWalkEdge x dirs r) ω) :
    ω ∈ ⋃ n : ℕ, BwdPathDyadic bells β x m n := by
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  let δ : ℝ := if h : pairs.Nonempty then (pairs.image (fun p => t p.1 - t p.2)).min' (h.image _) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · rcases Finset.mem_image.mp (Finset.min'_mem (pairs.image (fun p => t p.1 - t p.2)) (h.image _)) with ⟨p, hp, heq⟩
      have hgt : t p.2 < t p.1 := hStrict (Finset.mem_filter.mp hp).2
      linarith
    · norm_num
  have hδ_le : ∀ r₁ r₂ : Fin m, r₁ < r₂ → δ ≤ t r₁ - t r₂ := fun r₁ r₂ hlt => by
    have hp : (r₁, r₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hne : pairs.Nonempty := ⟨(r₁, r₂), hp⟩
    dsimp only [δ]; simp only [eq_true hne, dite_true]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(r₁, r₂), hp, rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (β / δ)
  have hstep_lt : β / ((2 ^ n : ℕ) : ℝ) < δ := by
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    rw [div_lt_iff₀ h2n_pos]
    have h1 : β < δ * (n : ℝ) := by have := (div_lt_iff₀ hδ_pos).mp hn; linarith
    have h2 : δ * (n : ℝ) ≤ δ * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2n_ge hδ_pos.le
    linarith
  have hsub : ∀ r : Fin m, ∃ k : Fin (2 ^ n),
      (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) < t r ∧ t r ≤ ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) :=
    fun r => exists_subinterval_of_mem_Ioc hβ (hRange _ ω _ (hBell r)).1 (hRange _ ω _ (hBell r)).2
      (Nat.two_pow_pos n)
  let s : Fin m → Fin (2 ^ n) := fun r => Classical.choose (hsub r)
  have hs_lo : ∀ r, ((s r).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) < t r := fun r => (Classical.choose_spec (hsub r)).1
  have hs_hi : ∀ r, t r ≤ (((s r).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) := fun r => (Classical.choose_spec (hsub r)).2
  have hs_anti : StrictAnti s := fun r₁ r₂ hlt => by
    by_contra hge
    have hle : (s r₁).val ≤ (s r₂).val := Nat.le_of_not_lt hge
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hupper : t r₁ ≤ (((s r₂).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) :=
      (hs_hi r₁).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hle) hβ.le) h2n_pos.le)
    have hdiff : (((s r₂).val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
        ((s r₂).val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    linarith [hδ_le r₁ r₂ hlt, hs_lo r₂]
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨dirs, Set.mem_iUnion.mpr ⟨⟨s, hs_anti⟩, fun r => ?_⟩⟩⟩
  exact Finset.card_pos.mpr ⟨t r, Finset.mem_filter.mpr ⟨hBell r, hs_lo r, hs_hi r⟩⟩

/-! ## Section 3: Interior Torus Trajectories, Exact Agreement with `frozenEndsAt`, and `πInf` -/

/-- Partial trajectory of `v₀ : Tor d L` along the first `i` chronological bell times on `Tor d L`. -/
def torTraj {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (L : ℕ) [NeZero L]
    (ω : Ω) (v₀ : Tor d L) (i : ℕ) : Tor d L :=
  ((((allTorTimes bells L ω).sort (· ≤ ·)).take i).foldl (fun σ t => timeSwap bells L ω t * σ) 1) v₀

lemma torTraj_zero {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (L : ℕ) [NeZero L]
    (ω : Ω) (v₀ : Tor d L) : torTraj bells L ω v₀ 0 = v₀ := rfl

lemma torTraj_end {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (L : ℕ) [NeZero L]
    (ω : Ω) (v₀ : Tor d L) :
    torTraj bells L ω v₀ ((allTorTimes bells L ω).sort (· ≤ ·)).length =
      sortedTorusPerm bells L ω v₀ := by
  unfold torTraj sortedTorusPerm
  rw [List.take_length]

lemma torTraj_succ {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (L : ℕ) [NeZero L]
    (ω : Ω) (v₀ : Tor d L) {i : ℕ} (hi : i < ((allTorTimes bells L ω).sort (· ≤ ·)).length) :
    torTraj bells L ω v₀ (i + 1) =
      timeSwap bells L ω (((allTorTimes bells L ω).sort (· ≤ ·))[i]'hi) (torTraj bells L ω v₀ i) := by
  unfold torTraj
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  simp [Equiv.Perm.mul_apply]

/-- Interior vertex geometry: every incident lattice edge lifts cleanly to a torus edge. -/
lemma interior_emb_red_step {d L : ℕ} [NeZero L] {x : Lat d}
    (hInt : ∀ j : Fin d, (x j).natAbs + 1 < L / 2) :
    emb (red L x) = x ∧
    (∀ dir : Fin d × Bool, emb (red L (latStep x dir)) = latStep x dir) ∧
    (∀ e_lat : LatEdge d, frozenTouches e_lat x → embEdge (red L e_lat.1, e_lat.2) = e_lat) := by
  have hx : emb (red L x) = x := emb_red_of_natAbs_lt fun j => by have := hInt j; omega
  have hstep : ∀ dir : Fin d × Bool, emb (red L (latStep x dir)) = latStep x dir := fun dir => by
    apply emb_red_of_natAbs_lt; intro j
    have hj := hInt j
    unfold latStep
    by_cases h : j = dir.1
    · subst h; simp only [Function.update_self]; cases dir.2 <;> simp <;> omega
    · simp only [Function.update_of_ne h]; omega
  refine ⟨hx, hstep, fun e_lat ht => ?_⟩
  have he1 : emb (red L e_lat.1) = e_lat.1 := by
    rcases ht with rfl | htip
    · exact hx
    · apply emb_red_of_natAbs_lt; intro j
      have hj := hInt j
      have hcoord := congr_fun htip j
      simp only [frozenTip] at hcoord
      split_ifs at hcoord <;> omega
  exact Prod.ext he1 rfl

/-- If `x` is strictly interior and `red L x` is an endpoint of torus edge `e`, then `embEdge e`
touches `x` and its other endpoint is `latStep x (e.2, true/false)`. -/
lemma interior_torEdge_swap {d L : ℕ} [NeZero L] {x : Lat d}
    (hInt : ∀ j : Fin d, (x j).natAbs + 1 < L / 2) {e : TorEdge d L} :
    (red L x = e.1 →
      embEdge e = latStepEdge x (e.2, true) ∧
      emb (torTip e) = latStep x (e.2, true) ∧
      torTip e = red L (latStep x (e.2, true))) ∧
    (red L x = torTip e →
      embEdge e = latStepEdge x (e.2, false) ∧
      emb e.1 = latStep x (e.2, false) ∧
      e.1 = red L (latStep x (e.2, false))) := by
  have ⟨hx, hstep, _⟩ := interior_emb_red_step hInt
  constructor
  · intro h1
    have he1 : emb e.1 = x := by rw [← h1, hx]
    have htip_red : torTip e = red L (latStep x (e.2, true)) := by
      funext j
      unfold torTip red latStep
      rw [← h1]; unfold red
      by_cases hj : j = e.2
      · subst hj; simp
      · simp [hj]
    refine ⟨Prod.ext he1 rfl, ?_, htip_red⟩
    rw [htip_red]; exact hstep (e.2, true)
  · intro h2
    have he1_red : e.1 = red L (latStep x (e.2, false)) := by
      funext j
      unfold red latStep
      have hj2 := congr_fun h2 j
      unfold torTip red at hj2
      by_cases hj : j = e.2
      · subst hj; simp only [Function.update_self] at hj2 ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_one]
        rw [hj2]; ring
      · simp only [Function.update_of_ne hj] at hj2 ⊢; exact hj2.symm
    have he1_emb : emb e.1 = latStep x (e.2, false) := by
      rw [he1_red]; exact hstep (e.2, false)
    refine ⟨Prod.ext he1_emb rfl, he1_emb, he1_red⟩

/-- **Forward Interior Torus Trajectory Lemma**:
If `ω ∉ SimulSet` and the torus trajectory of `v₀` stays strictly interior for all steps,
then `frozenEndsAt bells ω (emb v₀) (emb (sortedTorusPerm bells L ω v₀))`. -/
lemma endsAt_of_interior_torus_traj {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L : ℕ} [NeZero L] (_hL2 : 2 ≤ L) {ω : Ω} (hω : ω ∉ SimulSet bells β)
    (v₀ : Tor d L)
    (hInt : ∀ i ≤ ((allTorTimes bells L ω).sort (· ≤ ·)).length,
      ∀ j : Fin d, (emb (torTraj bells L ω v₀ i) j).natAbs + 1 < L / 2) :
    frozenEndsAt bells ω (emb v₀) (emb (sortedTorusPerm bells L ω v₀)) := by
  set ts := (allTorTimes bells L ω).sort (· ≤ ·)
  have hts_lt : ts.Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length), a < b → ts[a]'ha < ts[b]'hb :=
    fun ha hb hab => List.pairwise_iff_getElem.mp hts_lt _ _ ha hb hab
  have hts_mem : ∀ u : ℝ, u ∈ ts ↔ u ∈ allTorTimes bells L ω := fun u => Finset.mem_sort (· ≤ ·)
  have hind : ∀ i : ℕ, (hi : i ≤ ts.length) →
      ∃ t : ℝ, 0 ≤ t ∧ (i = 0 → t = 0) ∧
        (∀ h0 : 0 < i, t ≤ ts[i - 1]'(by omega)) ∧
        Relation.ReflTransGen (frozenStep bells ω) (0, emb v₀) (t, emb (torTraj bells L ω v₀ i)) ∧
        (∀ e, frozenTouches e (emb (torTraj bells L ω v₀ i)) → ∀ u ∈ bells e ω, t < u →
          ∀ h0 : 0 < i, ts[i - 1]'(by omega) < u) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, le_rfl, fun _ => rfl, fun h0 => absurd h0 (lt_irrefl 0),
        by rw [torTraj_zero],
        fun _ _ _ _ _ h0 => absurd h0 (lt_irrefl 0)⟩
    | succ i ih =>
      intro hi_le
      have hi : i < ts.length := Nat.lt_of_succ_le hi_le
      obtain ⟨t, ht0, ht_zero, ht_le_prev, hpath, hno_between⟩ := ih (Nat.le_of_succ_le hi_le)
      set t_cur : ℝ := ts[i]'hi
      have ht_cur_mem : t_cur ∈ allTorTimes bells L ω := (hts_mem t_cur).mp (List.getElem_mem hi)
      rcases Finset.mem_biUnion.mp ht_cur_mem with ⟨e₀, _, he₀_bell⟩
      have he₀_uniq : ∀ e : TorEdge d L, t_cur ∈ bells (embEdge e) ω → e = e₀ := fun e hte => by
        by_contra hne
        exact Finset.disjoint_left.mp
          (disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne (embEdge_injective h)))
          hte he₀_bell
      have hswap_eq : timeSwap bells L ω t_cur = Equiv.swap e₀.1 (torTip e₀) :=
        timeSwap_eq_of_unique he₀_bell he₀_uniq
      have ht_lt_cur : t < t_cur := by
        cases i with
        | zero => rw [ht_zero rfl]; exact (hRange _ ω t_cur he₀_bell).1
        | succ i' =>
          have h1 := ht_le_prev (Nat.succ_pos i')
          have h2 := hts_mono (by omega : i' < ts.length) hi (Nat.lt_succ_self i')
          exact lt_of_le_of_lt h1 h2
      set x_cur : Lat d := emb (torTraj bells L ω v₀ i)
      have hx_int : ∀ j : Fin d, (x_cur j).natAbs + 1 < L / 2 := hInt i (Nat.le_of_succ_le hi_le)
      have hx_red : red L x_cur = torTraj bells L ω v₀ i := red_emb _
      -- Quiet between `t` and `t_cur` at `x_cur`:
      have hquiet : frozenQuiet bells ω x_cur t t_cur := by
        intro e het u hu htu hut
        have he_emb := (interior_emb_red_step hx_int).2.2 e het
        have hu_ts : u ∈ ts := (hts_mem u).mpr
          (Finset.mem_biUnion.mpr ⟨(red L e.1, e.2), Finset.mem_univ _, he_emb.symm ▸ hu⟩)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hu_ts
        have hidx_lt_i : idx < i := by
          by_contra hge
          have hle : i ≤ idx := by omega
          rcases eq_or_lt_of_le hle with rfl | hgt
          · dsimp only [t_cur] at hut; rw [hidx_eq] at hut; exact lt_irrefl _ hut
          · have := hts_mono hi hidx_lt hgt; rw [hidx_eq] at this; linarith
        cases i with
        | zero => omega
        | succ i' =>
          have hprev_lt : ts[i']'(by omega) < u := hno_between e het u hu htu (Nat.succ_pos i')
          have hle_i' : idx ≤ i' := by omega
          rcases eq_or_lt_of_le hle_i' with rfl | hlt'
          · rw [hidx_eq] at hprev_lt; exact lt_irrefl _ hprev_lt
          · have := hts_mono hidx_lt (by omega : i' < ts.length) hlt'; rw [hidx_eq] at this; linarith
      have hstep_pos : torTraj bells L ω v₀ (i + 1) = Equiv.swap e₀.1 (torTip e₀) (torTraj bells L ω v₀ i) := by
        rw [torTraj_succ bells L ω v₀ hi, hswap_eq]
      have hsw_pair := interior_torEdge_swap hx_int (e := e₀)
      by_cases h1 : torTraj bells L ω v₀ i = e₀.1
      · -- Jump from `e₀.1` to `torTip e₀`:
        have hnext : torTraj bells L ω v₀ (i + 1) = torTip e₀ := by
          rw [hstep_pos, h1, Equiv.swap_apply_left]
        have h1' : red L x_cur = e₀.1 := hx_red.trans h1
        have ⟨hemb_eq, htip_emb, _⟩ := hsw_pair.1 h1'
        have hstep_ok : frozenStep bells ω (t, x_cur) (t_cur, emb (torTraj bells L ω v₀ (i + 1))) := by
          refine ⟨ht_lt_cur, hquiet, embEdge e₀, he₀_bell, Or.inl ⟨?_, ?_⟩⟩
          · exact (congr_arg Prod.fst hemb_eq).symm
          · rw [hnext, htip_emb, hemb_eq]
            rcases latStepEdge_endpoints x_cur (e₀.2, true) with ⟨_, hfr⟩ | ⟨_, _⟩
            · exact hfr.symm
            · simp [latStepEdge, latStep] at *
        refine ⟨t_cur, (hRange _ ω t_cur he₀_bell).1.le, fun h => absurd h (Nat.succ_ne_zero i),
          fun _ => le_rfl, Relation.ReflTransGen.tail hpath hstep_ok, fun _ _ _ _ hlt _ => hlt⟩
      · by_cases h2 : torTraj bells L ω v₀ i = torTip e₀
        · -- Jump from `torTip e₀` to `e₀.1`:
          have hnext : torTraj bells L ω v₀ (i + 1) = e₀.1 := by
            rw [hstep_pos, h2, Equiv.swap_apply_right]
          have h2' : red L x_cur = torTip e₀ := hx_red.trans h2
          have ⟨hemb_eq, he1_emb, _⟩ := hsw_pair.2 h2'
          have hstep_ok : frozenStep bells ω (t, x_cur) (t_cur, emb (torTraj bells L ω v₀ (i + 1))) := by
            refine ⟨ht_lt_cur, hquiet, embEdge e₀, he₀_bell, Or.inr ⟨?_, ?_⟩⟩
            · rw [hemb_eq]
              rcases latStepEdge_endpoints x_cur (e₀.2, false) with ⟨h11, _⟩ | ⟨hfr, _⟩
              · exfalso; simp [latStepEdge] at h11
              · exact hfr.symm
            · rw [hnext]; rfl
          refine ⟨t_cur, (hRange _ ω t_cur he₀_bell).1.le, fun h => absurd h (Nat.succ_ne_zero i),
            fun _ => le_rfl, Relation.ReflTransGen.tail hpath hstep_ok, fun _ _ _ _ hlt _ => hlt⟩
        · -- Stays put at `x_cur`:
          have hstay : torTraj bells L ω v₀ (i + 1) = torTraj bells L ω v₀ i := by
            rw [hstep_pos, Equiv.swap_apply_of_ne_of_ne h1 h2]
          refine ⟨t, ht0, fun h => absurd h (Nat.succ_ne_zero i), fun _ => ht_lt_cur.le,
            by rw [hstay]; exact hpath, fun e het u hu htu _ => ?_⟩
          rw [hstay] at het
          by_contra hle_u; push Not at hle_u
          rcases lt_or_eq_of_le hle_u with hlt_u | rfl
          · exact hquiet e het u hu htu hlt_u
          · -- `t_cur ∈ bells e ω` and `t_cur ∈ bells (embEdge e₀) ω`, so `e = embEdge e₀`:
            have he_eq : e = embEdge e₀ := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (disjoint_bells_of_not_mem_SimulSet hβ hRange hω hne) hu he₀_bell
            subst he_eq
            rcases het with hxe | hxtip
            · apply h1; change x_cur = (embEdge e₀).1 at hxe; rw [← hx_red, hxe]; exact red_emb e₀.1
            · apply h2
              have hred_tip : red L (frozenTip (embEdge e₀)) = torTip e₀ := by
                funext j; unfold red frozenTip torTip embEdge emb
                by_cases hj : j = e₀.2
                · subst hj; simp only [↓reduceIte, Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs, Function.update_self]
                · rw [Function.update_of_ne hj]; simp only [hj, ↓reduceIte, add_zero, ZMod.coe_valMinAbs]
              change x_cur = frozenTip (embEdge e₀) at hxtip
              rw [← hx_red, hxtip, hred_tip]
  obtain ⟨t, _, _, _, hpath, hno_after⟩ := hind ts.length le_rfl
  rw [torTraj_end] at hpath hno_after
  refine ⟨t, hpath, fun e het u hu => ?_⟩
  by_contra hgt; push Not at hgt
  have hy_int : ∀ j : Fin d, (emb (sortedTorusPerm bells L ω v₀) j).natAbs + 1 < L / 2 := by
    have h := hInt ts.length le_rfl
    rwa [show torTraj bells L ω v₀ ts.length = sortedTorusPerm bells L ω v₀ from torTraj_end bells L ω v₀] at h
  have he_emb := (interior_emb_red_step hy_int).2.2 e het
  have hu_ts : u ∈ ts := (hts_mem u).mpr
    (Finset.mem_biUnion.mpr ⟨(red L e.1, e.2), Finset.mem_univ _, he_emb.symm ▸ hu⟩)
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hu_ts
  have hlen_pos : 0 < ts.length := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx_lt
  have hgt_last : ts[ts.length - 1]'(by omega) < u := hno_after e het u hu hgt hlen_pos
  have hle_last : idx ≤ ts.length - 1 := by omega
  rcases eq_or_lt_of_le hle_last with rfl | hlt_last
  · rw [hidx_eq] at hgt_last; exact lt_irrefl _ hgt_last
  · have := hts_mono hidx_lt (by omega : ts.length - 1 < ts.length) hlt_last
    rw [hidx_eq] at this; linarith

/-- **Eventual Torus Agreement Lemma**:
If `ω ∉ SimulSet` and `frozenEndsAt bells ω x₀ y`, then for all sufficiently large `L`,
`fTor bells β hd L ω x₀ = y`. -/
lemma eventually_fTor_eq_of_endsAt {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hω : ω ∉ SimulSet bells β) {x₀ y : Lat d}
    (hend : frozenEndsAt bells ω x₀ y) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → fTor bells β hd L ω x₀ = y := by
  rcases hend with ⟨t_end, hpath, hno_after⟩
  -- Bound the max coordinate along the `ReflTransGen` chain by induction on `hpath`:
  have hbox_chain : ∀ {p : ℝ × Lat d}, Relation.ReflTransGen (frozenStep bells ω) (0, x₀) p →
      ∃ M : ℕ, ∀ L : ℕ, (hL : 2 * M + 6 ≤ L) →
        let _ : NeZero L := ⟨by omega⟩
        let ts := (allTorTimes bells L ω).sort (· ≤ ·)
        (∀ j : Fin d, (p.2 j).natAbs + 1 < L / 2) ∧
        ∀ (i : ℕ) (hi : i ≤ ts.length),
          (∀ h0 : 0 < i, ts[i - 1]'(by omega) ≤ p.1) →
          (∀ hi' : i < ts.length, p.1 < ts[i]'hi') →
          torTraj bells L ω (red L x₀) i = red L p.2 := by
    intro p hp
    induction hp with
    | refl =>
      refine ⟨Finset.univ.sup (fun j : Fin d => (x₀ j).natAbs), fun L hL => ?_⟩
      let _ : NeZero L := ⟨by omega⟩
      have hx_int : ∀ j : Fin d, (x₀ j).natAbs + 1 < L / 2 := fun j => by
        have := Finset.le_sup (f := fun j : Fin d => (x₀ j).natAbs) (Finset.mem_univ j); omega
      refine ⟨hx_int, fun i hi hle _ => ?_⟩
      cases i with
      | zero => exact torTraj_zero _ _ _ _
      | succ i' =>
        exfalso
        have hmem : ((allTorTimes bells L ω).sort (· ≤ ·))[i']'(by omega) ∈ allTorTimes bells L ω :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega))
        rcases Finset.mem_biUnion.mp hmem with ⟨e, _, he⟩
        have hpos := (hRange _ ω _ he).1
        have hle0 := hle (Nat.succ_pos i')
        dsimp only at hle0
        simp only [Nat.add_sub_cancel] at hle0
        linarith
    | @tail p₁ p₂ _ hstep ih =>
      obtain ⟨M₁, hM₁⟩ := ih
      let M₂ := max M₁ (Finset.univ.sup (fun j : Fin d => (p₂.2 j).natAbs))
      refine ⟨M₂, fun L hL => ?_⟩
      let _ : NeZero L := ⟨by omega⟩
      have hL1 : 2 * M₁ + 6 ≤ L := by have : M₁ ≤ M₂ := le_max_left _ _; omega
      have ⟨hp1_int, hp1_traj⟩ := hM₁ L hL1
      have hp2_int : ∀ j : Fin d, (p₂.2 j).natAbs + 1 < L / 2 := fun j => by
        have h1 := Finset.le_sup (f := fun j : Fin d => (p₂.2 j).natAbs) (Finset.mem_univ j)
        have h2 : Finset.univ.sup (fun j : Fin d => (p₂.2 j).natAbs) ≤ M₂ := le_max_right _ _
        omega
      refine ⟨hp2_int, fun i₂ hi₂ hle₂ hgt₂ => ?_⟩
      set ts := (allTorTimes bells L ω).sort (· ≤ ·)
      have hts_lt : ts.Pairwise (· < ·) := finset_sort_pairwise_lt _
      have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length), a < b → ts[a]'ha < ts[b]'hb :=
        fun ha hb hab => List.pairwise_iff_getElem.mp hts_lt _ _ ha hb hab
      obtain ⟨hlt12, hquiet12, e_lat, he_bell, hend_cases⟩ := hstep
      have het : frozenTouches e_lat p₁.2 := by
        rcases hend_cases with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have he_emb := (interior_emb_red_step hp1_int).2.2 e_lat het
      let e_T : TorEdge d L := (red L e_lat.1, e_lat.2)
      have hp2_mem : p₂.1 ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_biUnion.mpr ⟨e_T, Finset.mem_univ _, he_emb.symm ▸ he_bell⟩)
      obtain ⟨j₂, hj₂_lt, hj₂_eq⟩ := List.mem_iff_getElem.mp hp2_mem
      have hi₂_eq : i₂ = j₂ + 1 := by
        have hle_j : j₂ < i₂ := by
          by_contra hge; have hle : i₂ ≤ j₂ := by omega
          have hgt := hgt₂ (lt_of_le_of_lt hle hj₂_lt)
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [hj₂_eq] at hgt; exact lt_irrefl _ hgt
          · have := hts_mono (lt_of_lt_of_le hlt (Nat.le_of_lt hj₂_lt)) hj₂_lt hlt
            rw [hj₂_eq] at this; linarith
        have hle_j' : i₂ - 1 ≤ j₂ := by
          by_contra hgt; push Not at hgt
          have h1 := hts_mono hj₂_lt (by omega : i₂ - 1 < ts.length) hgt
          have h2 := hle₂ (by omega)
          rw [hj₂_eq] at h1; linarith
        omega
      -- Let `i₁` be the number of elements of `ts` that are `≤ p₁.1`:
      let prevIdx := (Finset.range ts.length).filter (fun idx => ∃ h : idx < ts.length, ts[idx]'h ≤ p₁.1)
      set i₁ := prevIdx.card
      have hpref : prevIdx = Finset.range i₁ := by
        have hdown : ∀ a b : ℕ, a < b → b ∈ prevIdx → a ∈ prevIdx := fun a b hab hb => by
          obtain ⟨_, hb_lt, hb_le⟩ := Finset.mem_filter.mp hb
          have ha_lt : a < ts.length := lt_trans hab hb_lt
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_lt,
            (hts_mono ha_lt hb_lt hab).le.trans hb_le⟩
        have hcard_lt : ∀ k ∈ prevIdx, k < i₁ := fun k hk => by
          have hsub : Finset.range (k + 1) ⊆ prevIdx := fun a ha => by
            have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rcases eq_or_lt_of_le hak with rfl | hlt
            · exact hk
            · exact hdown a k hlt hk
          have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
        apply Finset.eq_of_subset_of_card_le
        · intro k hk; exact Finset.mem_range.mpr (hcard_lt k hk)
        · rw [Finset.card_range]
      have hi₁_le_j₂ : i₁ ≤ j₂ := by
        by_contra hgt; push Not at hgt
        have hj₂_in : j₂ ∈ prevIdx := by rw [hpref]; exact Finset.mem_range.mpr hgt
        obtain ⟨_, _, hle⟩ := Finset.mem_filter.mp hj₂_in
        rw [hj₂_eq] at hle; linarith
      have hi₁_prev : ∀ h0 : 0 < i₁, ts[i₁ - 1]'(by omega) ≤ p₁.1 := fun h0 => by
        have hmem : i₁ - 1 ∈ prevIdx := by rw [hpref]; exact Finset.mem_range.mpr (by omega)
        obtain ⟨_, _, hle⟩ := Finset.mem_filter.mp hmem; exact hle
      have hi₁_next : ∀ hi1 : i₁ < ts.length, p₁.1 < ts[i₁]'hi1 := fun hi1 => by
        by_contra hle; push Not at hle
        have hmem : i₁ ∈ prevIdx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, hi1, hle⟩
        rw [hpref] at hmem; exact lt_irrefl i₁ (Finset.mem_range.mp hmem)
      have htraj_i₁ : torTraj bells L ω (red L x₀) i₁ = red L p₁.2 :=
        hp1_traj i₁ (le_trans hi₁_le_j₂ (Nat.le_of_lt hj₂_lt)) hi₁_prev hi₁_next
      -- Between `i₁` and `j₂`, `torTraj` stays fixed at `red L p₁.2`:
      have hstay : ∀ r : ℕ, i₁ ≤ r → r ≤ j₂ → torTraj bells L ω (red L x₀) r = red L p₁.2 := by
        intro r hr1 hr2
        induction r with
        | zero =>
          have hi0 : i₁ = 0 := by omega
          rw [← hi0]; exact htraj_i₁
        | succ r ih =>
          by_cases hreq : r + 1 = i₁
          · rw [hreq]; exact htraj_i₁
          · have hr_ge : i₁ ≤ r := by omega
            have hr_lt : r < j₂ := by omega
            have hr_ts : r < ts.length := lt_trans hr_lt hj₂_lt
            rw [torTraj_succ bells L ω (red L x₀) hr_ts, ih hr_ge hr_lt.le]
            set tr := ts[r]'hr_ts
            have htr_gt : p₁.1 < tr := by
              have h1 := hi₁_next (lt_of_le_of_lt hr_ge hr_ts)
              rcases eq_or_lt_of_le hr_ge with rfl | hlt
              · exact h1
              · exact lt_trans h1 (hts_mono (lt_of_lt_of_le hlt hr_ts.le) hr_ts hlt)
            have htr_lt : tr < p₂.1 := by rw [← hj₂_eq]; exact hts_mono hr_ts hj₂_lt hr_lt
            have htr_mem : tr ∈ allTorTimes bells L ω := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr_ts)
            rcases Finset.mem_biUnion.mp htr_mem with ⟨er, _, her_bell⟩
            have her_uniq : ∀ e : TorEdge d L, tr ∈ bells (embEdge e) ω → e = er := fun e hte => by
              by_contra hne
              exact Finset.disjoint_left.mp
                (disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne (embEdge_injective h)))
                hte her_bell
            rw [timeSwap_eq_of_unique her_bell her_uniq]
            apply Equiv.swap_apply_of_ne_of_ne
            · intro hEq
              have ⟨hemb_er, _, _⟩ := (interior_torEdge_swap hp1_int (e := er)).1 hEq
              have htouch : frozenTouches (embEdge er) p₁.2 := Or.inl (congr_arg Prod.fst hemb_er).symm
              exact hquiet12 (embEdge er) htouch tr her_bell htr_gt htr_lt
            · intro hEq
              have ⟨hemb_er, _, _⟩ := (interior_torEdge_swap hp1_int (e := er)).2 hEq
              have htouch : frozenTouches (embEdge er) p₁.2 := by
                right; rw [hemb_er]
                rcases latStepEdge_endpoints p₁.2 (er.2, false) with ⟨h11, _⟩ | ⟨hfr, _⟩
                · exfalso; simp [latStepEdge] at h11
                · exact hfr.symm
              exact hquiet12 (embEdge er) htouch tr her_bell htr_gt htr_lt
      -- At step `j₂ → j₂ + 1 = i₂`, `timeSwap` swaps `red L p₁.2` to `red L p₂.2`:
      rw [hi₂_eq, torTraj_succ bells L ω (red L x₀) hj₂_lt, hstay j₂ hi₁_le_j₂ le_rfl, hj₂_eq]
      have heT_bell : p₂.1 ∈ bells (embEdge e_T) ω := by rwa [he_emb]
      have heT_uniq : ∀ e : TorEdge d L, p₂.1 ∈ bells (embEdge e) ω → e = e_T := fun e hte => by
        by_contra hne
        exact Finset.disjoint_left.mp
          (disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne (embEdge_injective h)))
          hte heT_bell
      rw [timeSwap_eq_of_unique heT_bell heT_uniq]
      have htip_red : torTip e_T = red L (frozenTip e_lat) := by
        funext j; dsimp only [e_T]; unfold torTip red frozenTip
        by_cases hj : j = e_lat.2
        · subst hj; simp
        · simp [hj]
      rcases hend_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ← htip_red]; exact Equiv.swap_apply_left _ _
      · rw [h1, h2, ← htip_red]; exact Equiv.swap_apply_right _ _
  obtain ⟨M, hM⟩ := hbox_chain hpath
  let M₀ : ℕ := max M (Finset.univ.sup (fun j : Fin d => (x₀ j).natAbs))
  refine ⟨2 * M₀ + 6, fun L hL => ?_⟩
  let _ : NeZero L := ⟨by omega⟩
  have hL2 : 2 ≤ L := by omega
  have hLM : 2 * M + 6 ≤ L := by have : M ≤ M₀ := le_max_left _ _; omega
  have ⟨hy_int, htraj_end⟩ := hM L hLM
  set ts := (allTorTimes bells L ω).sort (· ≤ ·)
  have hts_lt : ts.Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length), a < b → ts[a]'ha < ts[b]'hb :=
    fun ha hb hab => List.pairwise_iff_getElem.mp hts_lt _ _ ha hb hab
  -- Find `i_end` = number of elements of `ts` that are `≤ t_end`:
  let prevIdx := (Finset.range ts.length).filter (fun idx => ∃ h : idx < ts.length, ts[idx]'h ≤ t_end)
  set i_end := prevIdx.card
  have hpref : prevIdx = Finset.range i_end := by
    have hdown : ∀ a b : ℕ, a < b → b ∈ prevIdx → a ∈ prevIdx := fun a b hab hb => by
      obtain ⟨_, hb_lt, hb_le⟩ := Finset.mem_filter.mp hb
      have ha_lt : a < ts.length := lt_trans hab hb_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_lt,
        (hts_mono ha_lt hb_lt hab).le.trans hb_le⟩
    have hcard_lt : ∀ k ∈ prevIdx, k < i_end := fun k hk => by
      have hsub : Finset.range (k + 1) ⊆ prevIdx := fun a ha => by
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rcases eq_or_lt_of_le hak with rfl | hlt
        · exact hk
        · exact hdown a k hlt hk
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    apply Finset.eq_of_subset_of_card_le
    · intro k hk; exact Finset.mem_range.mpr (hcard_lt k hk)
    · rw [Finset.card_range]
  have hi_le : i_end ≤ ts.length :=
    (Finset.card_filter_le (Finset.range ts.length) _).trans_eq (Finset.card_range _)
  have hi_prev : ∀ h0 : 0 < i_end, ts[i_end - 1]'(by omega) ≤ t_end := fun h0 => by
    have hmem : i_end - 1 ∈ prevIdx := by rw [hpref]; exact Finset.mem_range.mpr (by omega)
    obtain ⟨_, _, hle⟩ := Finset.mem_filter.mp hmem; exact hle
  have hi_next : ∀ hi : i_end < ts.length, t_end < ts[i_end]'hi := fun hi => by
    by_contra hle; push Not at hle
    have hmem : i_end ∈ prevIdx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hle⟩
    rw [hpref] at hmem; exact lt_irrefl i_end (Finset.mem_range.mp hmem)
  have hstay_after : ∀ r : ℕ, i_end ≤ r → r ≤ ts.length → torTraj bells L ω (red L x₀) r = red L y := by
    intro r hr1 hr2
    induction r with
    | zero =>
      have hi0 : i_end = 0 := by omega
      rw [← hi0]; exact htraj_end i_end hi_le hi_prev hi_next
    | succ r ih =>
      by_cases hreq : r + 1 = i_end
      · rw [hreq]; exact htraj_end i_end hi_le hi_prev hi_next
      · have hr_ge : i_end ≤ r := by omega
        have hr_lt : r < ts.length := Nat.lt_of_succ_le hr2
        rw [torTraj_succ bells L ω (red L x₀) hr_lt, ih hr_ge hr_lt.le]
        set tr := ts[r]'hr_lt
        have htr_gt : t_end < tr := by
          have h1 := hi_next (lt_of_le_of_lt hr_ge hr_lt)
          rcases eq_or_lt_of_le hr_ge with rfl | hlt
          · exact h1
          · exact lt_trans h1 (hts_mono (lt_of_lt_of_le hlt hr_lt.le) hr_lt hlt)
        have htr_mem : tr ∈ allTorTimes bells L ω := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr_lt)
        rcases Finset.mem_biUnion.mp htr_mem with ⟨er, _, her_bell⟩
        have her_uniq : ∀ e : TorEdge d L, tr ∈ bells (embEdge e) ω → e = er := fun e hte => by
          by_contra hne
          exact Finset.disjoint_left.mp
            (disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne (embEdge_injective h)))
            hte her_bell
        rw [timeSwap_eq_of_unique her_bell her_uniq]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hEq
          have ⟨hemb_er, _, _⟩ := (interior_torEdge_swap hy_int (e := er)).1 hEq
          have htouch : frozenTouches (embEdge er) y := Or.inl (congr_arg Prod.fst hemb_er).symm
          linarith [hno_after (embEdge er) htouch tr her_bell]
        · intro hEq
          have ⟨hemb_er, _, _⟩ := (interior_torEdge_swap hy_int (e := er)).2 hEq
          have htouch : frozenTouches (embEdge er) y := by
            right; rw [hemb_er]
            rcases latStepEdge_endpoints y (er.2, false) with ⟨h11, _⟩ | ⟨hfr, _⟩
            · exfalso; simp [latStepEdge] at h11
            · exact hfr.symm
          linarith [hno_after (embEdge er) htouch tr her_bell]
  have hfinal_tor : sortedTorusPerm bells L ω (red L x₀) = red L y := by
    rw [← torTraj_end]; exact hstay_after ts.length hi_le le_rfl
  have hx₀_emb : emb (red L x₀) = x₀ := by
    apply emb_red_of_natAbs_lt; intro j
    have h1 := Finset.le_sup (f := fun j : Fin d => (x₀ j).natAbs) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun j : Fin d => (x₀ j).natAbs) ≤ M₀ := le_max_right _ _
    omega
  rw [fTor_eq_lift bells β hd hL2, contTorusPerm_eq_sorted_of_not_Simul hβ hRange hd hω]
  unfold liftTorPerm
  simp only [Equiv.coe_fn_mk, hx₀_emb, ↓reduceIte, hfinal_tor]
  exact (interior_emb_red_step hy_int).1

/-- Helper: extracting the lattice step direction at a jump index of an interior torus trajectory. -/
private lemma interior_jump_dir {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L : ℕ} [NeZero L] {ω : Ω} (hω : ω ∉ SimulSet bells β)
    {v₁ v₂ : Tor d L} {t : ℝ} (ht_mem : t ∈ allTorTimes bells L ω)
    (hstep : v₂ = timeSwap bells L ω t v₁) (hne : v₂ ≠ v₁)
    (hInt : ∀ j : Fin d, (emb v₁ j).natAbs + 1 < L / 2) :
    ∃ dir : Fin d × Bool,
      emb v₂ = latStep (emb v₁) dir ∧
      t ∈ bells (latStepEdge (emb v₁) dir) ω := by
  rcases Finset.mem_biUnion.mp ht_mem with ⟨e₀, _, he₀_bell⟩
  have he₀_uniq : ∀ e : TorEdge d L, t ∈ bells (embEdge e) ω → e = e₀ := fun e hte => by
    by_contra hne_e
    exact Finset.disjoint_left.mp
      (disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne_e (embEdge_injective h)))
      hte he₀_bell
  rw [timeSwap_eq_of_unique he₀_bell he₀_uniq] at hstep
  have hsw := interior_torEdge_swap hInt (e := e₀)
  by_cases h1 : v₁ = e₀.1
  · have h2 : v₂ = torTip e₀ := by rw [hstep, h1, Equiv.swap_apply_left]
    have h1' : red L (emb v₁) = e₀.1 := (red_emb v₁).trans h1
    have ⟨hemb, htip, _⟩ := hsw.1 h1'
    refine ⟨(e₀.2, true), by rw [h2, htip], by rwa [← hemb]⟩
  · by_cases h2 : v₁ = torTip e₀
    · have h3 : v₂ = e₀.1 := by rw [hstep, h2, Equiv.swap_apply_right]
      have h2' : red L (emb v₁) = torTip e₀ := (red_emb v₁).trans h2
      have ⟨hemb, he1, _⟩ := hsw.2 h2'
      refine ⟨(e₀.2, false), by rw [h3, he1], by rwa [← hemb]⟩
    · exfalso; apply hne; rw [hstep, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma interior_jump_dir_rev {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L : ℕ} [NeZero L] {ω : Ω} (hω : ω ∉ SimulSet bells β)
    {v₁ v₂ : Tor d L} {t : ℝ} (ht_mem : t ∈ allTorTimes bells L ω)
    (hstep : v₂ = timeSwap bells L ω t v₁) (hne : v₂ ≠ v₁)
    (hInt : ∀ j : Fin d, (emb v₂ j).natAbs + 1 < L / 2) :
    ∃ dir : Fin d × Bool,
      emb v₁ = latStep (emb v₂) dir ∧
      t ∈ bells (latStepEdge (emb v₂) dir) ω := by
  rcases Finset.mem_biUnion.mp ht_mem with ⟨e₀, _, he₀_bell⟩
  have he₀_uniq : ∀ e : TorEdge d L, t ∈ bells (embEdge e) ω → e = e₀ := fun e hte => by
    by_contra hne_e
    exact Finset.disjoint_left.mp
      (disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne_e (embEdge_injective h)))
      hte he₀_bell
  have htsw : timeSwap bells L ω t = Equiv.swap e₀.1 (torTip e₀) :=
    timeSwap_eq_of_unique he₀_bell he₀_uniq
  have hstep_rev : v₁ = timeSwap bells L ω t v₂ := by
    rw [htsw, hstep, htsw, Equiv.swap_apply_self]
  exact interior_jump_dir hβ hRange hω ht_mem hstep_rev hne.symm hInt

private lemma latStep_coord_diff_le {d : ℕ} (x y : Lat d) (dir : Fin d × Bool) (j : Fin d) :
    (latStep y dir j - x j).natAbs ≤ (y j - x j).natAbs + 1 := by
  unfold latStep
  by_cases hj : j = dir.1
  · subst hj; simp only [Function.update_self]; cases dir.2 <;> simp <;> omega
  · simp only [Function.update_of_ne hj]; omega

/-- **Forward Termination on `GoodInf`**:
For every `ω ∈ GoodInf bells β` and every `x : Lat d`, there exists `y : Lat d` with `frozenEndsAt bells ω x y`. -/
lemma exists_endsAt_of_GoodInf {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (x : Lat d) :
    ∃ y : Lat d, frozenEndsAt bells ω x y := by
  have hNotSimul : ω ∉ SimulSet bells β := hGood.1
  have hNotInfFwd : ω ∉ ⋂ m : ℕ, ⋃ n : ℕ, FwdPathDyadic bells β x m n := fun h =>
    hGood.2 (Or.inl (Set.mem_iUnion.mpr ⟨x, h⟩))
  obtain ⟨m, hNoFwd⟩ : ∃ m : ℕ, ω ∉ ⋃ n : ℕ, FwdPathDyadic bells β x m n := by
    by_contra hall; push Not at hall; exact hNotInfFwd (Set.mem_iInter.mpr hall)
  set Rx : ℕ := Finset.univ.sup (fun j : Fin d => (x j).natAbs)
  set L : ℕ := 2 * (Rx + m + 3)
  let _ : NeZero L := ⟨by omega⟩
  have hL2 : 2 ≤ L := by omega
  have hx_emb : emb (red L x) = x := emb_red_of_natAbs_lt fun j => by
    have := Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ j); omega
  set ts := (allTorTimes bells L ω).sort (· ≤ ·)
  have hts_lt : ts.Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length), a < b → ts[a]'ha < ts[b]'hb :=
    fun ha hb hab => List.pairwise_iff_getElem.mp hts_lt _ _ ha hb hab
  let traj : ℕ → Tor d L := torTraj bells L ω (red L x)
  let J : Finset (Fin ts.length) := Finset.univ.filter (fun idx => traj (idx.val + 1) ≠ traj idx.val)
  let cnt : ℕ → ℕ := fun i => (J.filter (fun idx => idx.val < i)).card
  -- Prefix interior bound:
  have hpref : ∀ i : ℕ, i ≤ ts.length → cnt i ≤ m →
      ∀ j : Fin d, (emb (traj i) j - x j).natAbs ≤ cnt i := by
    intro i
    induction i with
    | zero => intro _ _ j; simp [traj, torTraj_zero, hx_emb]
    | succ i ih =>
      intro hi_le hcnt_le
      have hi : i < ts.length := Nat.lt_of_succ_le hi_le
      let idx0 : Fin ts.length := ⟨i, hi⟩
      by_cases hj : idx0 ∈ J
      · have hfilt : J.filter (fun idx => idx.val < i + 1) =
            insert idx0 (J.filter (fun idx => idx.val < i)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, idx0]
          constructor
          · rintro ⟨huJ, hult⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hult) with heq | hlt
            · left; exact Fin.ext heq
            · right; exact ⟨huJ, hlt⟩
          · rintro (rfl | ⟨huJ, hlt⟩)
            · exact ⟨hj, Nat.lt_succ_self i⟩
            · exact ⟨huJ, Nat.lt_succ_of_lt hlt⟩
        have hnotmem : idx0 ∉ J.filter (fun idx => idx.val < i) := by
          simp [idx0]
        have hcnt_succ : cnt (i + 1) = cnt i + 1 := by
          dsimp only [cnt]; rw [hfilt, Finset.card_insert_of_notMem hnotmem]
        have hcnt_i_lt : cnt i < m := by omega
        have hprev := ih (Nat.le_of_succ_le hi_le) (by omega)
        have hInt_i : ∀ j : Fin d, (emb (traj i) j).natAbs + 1 < L / 2 := fun j => by
          have h1 := hprev j
          have h2 := Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ j)
          omega
        have ht_mem : ts[i]'hi ∈ allTorTimes bells L ω := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        have hstep_i : traj (i + 1) = timeSwap bells L ω (ts[i]'hi) (traj i) := torTraj_succ _ _ _ _ hi
        have hne_i : traj (i + 1) ≠ traj i := (Finset.mem_filter.mp hj).2
        obtain ⟨dir, hdir_emb, _⟩ := interior_jump_dir hβ hRange hNotSimul ht_mem hstep_i hne_i hInt_i
        intro j
        rw [hdir_emb, hcnt_succ]
        exact (latStep_coord_diff_le x (emb (traj i)) dir j).trans (Nat.add_le_add_right (hprev j) 1)
      · have hstay : traj (i + 1) = traj i := by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hfilt : J.filter (fun idx => idx.val < i + 1) = J.filter (fun idx => idx.val < i) := by
          ext u; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨huJ, hult⟩
            refine ⟨huJ, ?_⟩
            by_contra hge
            have heq : u = idx0 := Fin.ext (by show u.val = i; omega)
            exact hj (heq ▸ huJ)
          · rintro ⟨huJ, hlt⟩; exact ⟨huJ, Nat.lt_succ_of_lt hlt⟩
        have hcnt_eq : cnt (i + 1) = cnt i := by dsimp only [cnt]; rw [hfilt]
        rw [hstay, hcnt_eq]
        exact ih (Nat.le_of_succ_le hi_le) (hcnt_eq ▸ hcnt_le)
  -- Show `J.card < m` by contradiction with `hNoFwd`:
  have hJ_lt : J.card < m := by
    by_contra hge; push Not at hge
    let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
    let idx : Fin m → Fin ts.length := fun r => (eJ ⟨r.val, lt_of_lt_of_le r.isLt hge⟩).1
    have hidx_mono : StrictMono idx := fun r₁ r₂ hlt => by
      have : (⟨r₁.val, lt_of_lt_of_le r₁.isLt hge⟩ : Fin J.card) < ⟨r₂.val, lt_of_lt_of_le r₂.isLt hge⟩ := hlt
      exact eJ.strictMono this
    have hcnt_idx : ∀ r : Fin m, cnt (idx r).val = r.val := fun r => by
      let r' : Fin J.card := ⟨r.val, lt_of_lt_of_le r.isLt hge⟩
      have himg : (Finset.univ.filter (fun k : Fin J.card => k < r')).image (fun k => (eJ k).1) =
          J.filter (fun u => u.val < (idx r).val) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hkr, rfl⟩
          exact ⟨(eJ k).2, eJ.strictMono hkr⟩
        · rintro ⟨huJ, hult⟩
          refine ⟨eJ.symm ⟨u, huJ⟩, ?_, by simp⟩
          rw [← eJ.lt_iff_lt, OrderIso.apply_symm_apply]
          exact hult
      dsimp only [cnt]
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => eJ.injective (Subtype.ext h))]
      have hfilt_fin : (Finset.univ.filter (fun k : Fin J.card => k < r')).card = r.val := by
        have hinj : (Finset.range r.val).card = (Finset.univ.filter (fun k : Fin J.card => k < r')).card := by
          refine Finset.card_bij (fun a ha => ⟨a, lt_trans (Finset.mem_range.mp ha) r'.isLt⟩) ?_ ?_ ?_
          · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩
          · intro a1 _ a2 _ h; exact congr_arg Fin.val h
          · intro k hk; exact ⟨k.val, Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, Fin.ext rfl⟩
        rw [← hinj, Finset.card_range]
      exact hfilt_fin
    have hInt_idx : ∀ r : Fin m, ∀ j : Fin d, (emb (traj (idx r).val) j).natAbs + 1 < L / 2 := fun r j => by
      have h1 := hpref (idx r).val (Nat.le_of_lt (idx r).isLt) (by rw [hcnt_idx r]; exact Nat.le_of_lt r.isLt) j
      rw [hcnt_idx r] at h1
      have h2 := Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ j)
      have := r.isLt; omega
    have hjump_r : ∀ r : Fin m, ∃ dir : Fin d × Bool,
        emb (traj ((idx r).val + 1)) = latStep (emb (traj (idx r).val)) dir ∧
        ts[(idx r).val]'(idx r).isLt ∈ bells (latStepEdge (emb (traj (idx r).val)) dir) ω := fun r =>
      interior_jump_dir hβ hRange hNotSimul
        ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (idx r).isLt))
        (torTraj_succ _ _ _ _ (idx r).isLt)
        (Finset.mem_filter.mp (eJ ⟨r.val, lt_of_lt_of_le r.isLt hge⟩).2).2
        (hInt_idx r)
    let dirs : Fin m → Fin d × Bool := fun r => Classical.choose (hjump_r r)
    -- No jump occurs strictly between consecutive `idx` values:
    have hconst : ∀ {a b : ℕ}, a ≤ b → b ≤ ts.length →
        (∀ u ∈ J, ¬ (a ≤ u.val ∧ u.val < b)) → traj b = traj a := by
      intro a b hab hb hno
      induction b with
      | zero => rw [show a = 0 by omega]
      | succ b ih =>
        by_cases heq : a = b + 1
        · rw [heq]
        · have hab' : a ≤ b := by omega
          have hblt : b < ts.length := Nat.lt_of_succ_le hb
          have hnotJ : (⟨b, hblt⟩ : Fin ts.length) ∉ J := fun hmem =>
            hno ⟨b, hblt⟩ hmem ⟨hab', Nat.lt_succ_self b⟩
          have hstay : traj (b + 1) = traj b := by
            by_contra hne; exact hnotJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [hstay]
          exact ih hab' (Nat.le_of_succ_le hb) fun u hu ⟨h1, h2⟩ => hno u hu ⟨h1, Nat.lt_succ_of_lt h2⟩
    have hwalk_eq : ∀ r : Fin m, walkPos x dirs r.val = emb (traj (idx r).val) := by
      intro r
      rcases r with ⟨r, hr⟩
      induction r with
      | zero =>
        change x = emb (traj (idx ⟨0, hr⟩).val)
        have htr0 : traj (idx ⟨0, hr⟩).val = traj 0 := by
          refine hconst (Nat.zero_le _) (Nat.le_of_lt (idx ⟨0, hr⟩).isLt) fun u hu ⟨_, hult⟩ => ?_
          have h0 := hcnt_idx ⟨0, hr⟩
          dsimp only at h0
          have hpos : 0 < cnt (idx ⟨0, hr⟩).val :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hult⟩⟩
          omega
        rw [htr0]; dsimp only [traj]; rw [torTraj_zero, hx_emb]
      | succ r ih =>
        have hr' : r < m := Nat.lt_of_succ_lt hr
        have hstep_walk : walkPos x dirs (r + 1) = latStep (walkPos x dirs r) (dirs ⟨r, hr'⟩) := by
          simp [walkPos, hr']
        rw [hstep_walk, ih hr', ← (Classical.choose_spec (hjump_r ⟨r, hr'⟩)).1]
        congr 1
        symm
        refine hconst (hidx_mono (show (⟨r, hr'⟩ : Fin m) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r))
          (Nat.le_of_lt (idx ⟨r + 1, hr⟩).isLt) fun u hu ⟨h1, h2⟩ => ?_
        let k := eJ.symm ⟨u, hu⟩
        have hk_eq : (eJ k).1 = u := congr_arg Subtype.val (eJ.apply_symm_apply ⟨u, hu⟩)
        have hgt_r : r < k.val := by
          have hlt1 : (idx ⟨r, hr'⟩).val < (eJ k).1.val := by rw [hk_eq]; omega
          exact eJ.lt_iff_lt.mp hlt1
        have hlt_r1 : k.val < r + 1 := by
          have hlt2 : (eJ k).1.val < (idx ⟨r + 1, hr⟩).val := by rw [hk_eq]; exact h2
          exact eJ.lt_iff_lt.mp hlt2
        omega
    have ht_strict : StrictMono (fun r : Fin m => ts[(idx r).val]'(idx r).isLt) :=
      fun r₁ r₂ hlt => hts_mono (idx r₁).isLt (idx r₂).isLt (hidx_mono hlt)
    have hbell_r : ∀ r : Fin m, ts[(idx r).val]'(idx r).isLt ∈ bells (chronWalkEdge x dirs r) ω := fun r => by
      unfold chronWalkEdge; rw [hwalk_eq r]; exact (Classical.choose_spec (hjump_r r)).2
    exact hNoFwd (mem_iUnion_FwdPathDyadic_of_chain hβ hRange dirs _ ht_strict hbell_r)
  -- Since `J.card < m`, EVERY vertex along `traj` is strictly interior!
  have hall_int : ∀ i ≤ ts.length, ∀ j : Fin d, (emb (traj i) j).natAbs + 1 < L / 2 := fun i hi j => by
    have hcnt_le : cnt i ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h1 := hpref i hi (le_trans hcnt_le (Nat.le_of_lt hJ_lt)) j
    have h2 := Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ j)
    omega
  refine ⟨emb (sortedTorusPerm bells L ω (red L x)), ?_⟩
  have hres := endsAt_of_interior_torus_traj hβ hRange hL2 hNotSimul (red L x) hall_int
  rwa [hx_emb] at hres

/-- **Backward Surjectivity on `GoodInf`**:
For every `ω ∈ GoodInf bells β` and every `y : Lat d`, there exists `x : Lat d` with `frozenEndsAt bells ω x y`. -/
lemma exists_preimage_endsAt_of_GoodInf {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (y : Lat d) :
    ∃ x : Lat d, frozenEndsAt bells ω x y := by
  have hNotSimul : ω ∉ SimulSet bells β := hGood.1
  have hNotInfBwd : ω ∉ ⋂ m : ℕ, ⋃ n : ℕ, BwdPathDyadic bells β y m n := fun h =>
    hGood.2 (Or.inr (Set.mem_iUnion.mpr ⟨y, h⟩))
  obtain ⟨m, hNoBwd⟩ : ∃ m : ℕ, ω ∉ ⋃ n : ℕ, BwdPathDyadic bells β y m n := by
    by_contra hall; push Not at hall; exact hNotInfBwd (Set.mem_iInter.mpr hall)
  set Ry : ℕ := Finset.univ.sup (fun j : Fin d => (y j).natAbs)
  set L : ℕ := 2 * (Ry + m + 3)
  let _ : NeZero L := ⟨by omega⟩
  have hL2 : 2 ≤ L := by omega
  have hy_emb : emb (red L y) = y := emb_red_of_natAbs_lt fun j => by
    have := Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ j); omega
  let v₀ : Tor d L := (sortedTorusPerm bells L ω).symm (red L y)
  set ts := (allTorTimes bells L ω).sort (· ≤ ·)
  have hts_lt : ts.Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length), a < b → ts[a]'ha < ts[b]'hb :=
    fun ha hb hab => List.pairwise_iff_getElem.mp hts_lt _ _ ha hb hab
  let traj : ℕ → Tor d L := torTraj bells L ω v₀
  have htraj_last : traj ts.length = red L y := by
    dsimp only [traj]; rw [torTraj_end]; exact (sortedTorusPerm bells L ω).apply_symm_apply _
  let J : Finset (Fin ts.length) := Finset.univ.filter (fun idx => traj (idx.val + 1) ≠ traj idx.val)
  let cntB : ℕ → ℕ := fun i => (J.filter (fun idx => i ≤ idx.val)).card
  -- Suffix interior bound (induction on `k := ts.length - i`):
  have hsuff : ∀ k : ℕ, k ≤ ts.length → cntB (ts.length - k) ≤ m →
      ∀ j : Fin d, (emb (traj (ts.length - k)) j - y j).natAbs ≤ cntB (ts.length - k) := by
    intro k
    induction k with
    | zero => intro _ _ j; simp [htraj_last, hy_emb]
    | succ k ih =>
      intro hk_le hcnt_le
      set i := ts.length - (k + 1)
      have hi : i < ts.length := by omega
      have hi_succ : i + 1 = ts.length - k := by omega
      let idx0 : Fin ts.length := ⟨i, hi⟩
      by_cases hj : idx0 ∈ J
      · have hfilt : J.filter (fun idx => i ≤ idx.val) =
            insert idx0 (J.filter (fun idx => i + 1 ≤ idx.val)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, idx0]
          constructor
          · rintro ⟨huJ, huge⟩
            rcases eq_or_lt_of_le huge with heq | hgt
            · left; exact Fin.ext heq.symm
            · right; exact ⟨huJ, hgt⟩
          · rintro (rfl | ⟨huJ, hgt⟩)
            · exact ⟨hj, le_rfl⟩
            · exact ⟨huJ, Nat.le_of_succ_le hgt⟩
        have hnotmem : idx0 ∉ J.filter (fun idx => i + 1 ≤ idx.val) := by
          simp [idx0]
        have hcnt_succ : cntB i = cntB (i + 1) + 1 := by
          dsimp only [cntB]; rw [hfilt, Finset.card_insert_of_notMem hnotmem]
        have hcnt_i1_lt : cntB (ts.length - k) < m := by rw [← hi_succ]; omega
        have hnext := ih (Nat.le_of_succ_le hk_le) (by omega)
        rw [← hi_succ] at hnext hcnt_i1_lt
        have hInt_i1 : ∀ j : Fin d, (emb (traj (i + 1)) j).natAbs + 1 < L / 2 := fun j => by
          have h1 := hnext j
          have h2 := Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ j)
          omega
        have ht_mem : ts[i]'hi ∈ allTorTimes bells L ω := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        have hstep_i : traj (i + 1) = timeSwap bells L ω (ts[i]'hi) (traj i) := torTraj_succ _ _ _ _ hi
        have hne_i : traj (i + 1) ≠ traj i := (Finset.mem_filter.mp hj).2
        obtain ⟨dir, hdir_emb, _⟩ := interior_jump_dir_rev hβ hRange hNotSimul ht_mem hstep_i hne_i hInt_i1
        intro j
        rw [hdir_emb, hcnt_succ]
        exact (latStep_coord_diff_le y (emb (traj (i + 1))) dir j).trans (Nat.add_le_add_right (hnext j) 1)
      · have hstay : traj (i + 1) = traj i := by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hfilt : J.filter (fun idx => i ≤ idx.val) = J.filter (fun idx => i + 1 ≤ idx.val) := by
          ext u; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨huJ, huge⟩
            refine ⟨huJ, ?_⟩
            by_contra hlt
            have heq : u = idx0 := Fin.ext (by show u.val = i; omega)
            exact hj (heq ▸ huJ)
          · rintro ⟨huJ, hgt⟩; exact ⟨huJ, Nat.le_of_succ_le hgt⟩
        have hcnt_eq : cntB i = cntB (i + 1) := by dsimp only [cntB]; rw [hfilt]
        have hnext := ih (Nat.le_of_succ_le hk_le) (by rw [← hi_succ, ← hcnt_eq]; exact hcnt_le)
        rw [← hi_succ] at hnext
        intro j
        rw [← hstay, hcnt_eq]; exact hnext j
  -- Show `J.card < m` by contradiction with `hNoBwd`:
  have hJ_lt : J.card < m := by
    by_contra hge; push Not at hge
    let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
    let idxB : Fin m → Fin ts.length := fun r => (eJ ⟨J.card - 1 - r.val, by have := r.isLt; omega⟩).1
    have hidxB_anti : StrictAnti idxB := fun r₁ r₂ hlt => by
      have : (⟨J.card - 1 - r₂.val, by have := r₂.isLt; omega⟩ : Fin J.card) <
          ⟨J.card - 1 - r₁.val, by have := r₁.isLt; omega⟩ := by show J.card - 1 - r₂.val < J.card - 1 - r₁.val; omega
      exact eJ.strictMono this
    have hcntB_idx : ∀ r : Fin m, cntB ((idxB r).val + 1) = r.val := fun r => by
      let r' : Fin J.card := ⟨J.card - 1 - r.val, by have := r.isLt; omega⟩
      have himg : (Finset.univ.filter (fun k : Fin J.card => r' < k)).image (fun k => (eJ k).1) =
          J.filter (fun u => (idxB r).val + 1 ≤ u.val) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hrk, rfl⟩
          exact ⟨(eJ k).2, eJ.strictMono hrk⟩
        · rintro ⟨huJ, huge⟩
          refine ⟨eJ.symm ⟨u, huJ⟩, ?_, by simp⟩
          rw [← eJ.lt_iff_lt, OrderIso.apply_symm_apply]
          exact huge
      dsimp only [cntB]
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => eJ.injective (Subtype.ext h))]
      have hcard_gt : (Finset.range r.val).card = (Finset.univ.filter (fun k : Fin J.card => r' < k)).card := by
        refine Finset.card_bij (fun a ha => ⟨J.card - 1 - a, by have := Finset.mem_range.mp ha; omega⟩) ?_ ?_ ?_
        · intro a ha
          have ha' := Finset.mem_range.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show r'.val < J.card - 1 - a by dsimp [r']; omega⟩
        · intro a1 ha1 a2 ha2 h
          have h1 := Finset.mem_range.mp ha1; have h2 := Finset.mem_range.mp ha2
          have hv := congr_arg Fin.val h; dsimp at hv; omega
        · intro k hk
          have hk' : r'.val < k.val := (Finset.mem_filter.mp hk).2
          have hklt := k.isLt
          refine ⟨J.card - 1 - k.val, Finset.mem_range.mpr (by dsimp [r'] at hk'; omega),
            Fin.ext (by dsimp; omega)⟩
      rw [← hcard_gt, Finset.card_range]
    have hInt_idxB : ∀ r : Fin m, ∀ j : Fin d, (emb (traj ((idxB r).val + 1)) j).natAbs + 1 < L / 2 := fun r j => by
      have hk_eq : ts.length - (ts.length - ((idxB r).val + 1)) = (idxB r).val + 1 := by
        have := (idxB r).isLt; omega
      have h1 := hsuff (ts.length - ((idxB r).val + 1)) (Nat.sub_le _ _)
        (by rw [hk_eq, hcntB_idx r]; exact Nat.le_of_lt r.isLt) j
      rw [hk_eq, hcntB_idx r] at h1
      have h2 := Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ j)
      have := r.isLt; omega
    have hjump_r : ∀ r : Fin m, ∃ dir : Fin d × Bool,
        emb (traj (idxB r).val) = latStep (emb (traj ((idxB r).val + 1))) dir ∧
        ts[(idxB r).val]'(idxB r).isLt ∈ bells (latStepEdge (emb (traj ((idxB r).val + 1))) dir) ω := fun r =>
      interior_jump_dir_rev hβ hRange hNotSimul
        ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (idxB r).isLt))
        (torTraj_succ _ _ _ _ (idxB r).isLt)
        (Finset.mem_filter.mp (eJ ⟨J.card - 1 - r.val, by have := r.isLt; omega⟩).2).2
        (hInt_idxB r)
    let dirs : Fin m → Fin d × Bool := fun r => Classical.choose (hjump_r r)
    have hconst : ∀ {a b : ℕ}, a ≤ b → b ≤ ts.length →
        (∀ u ∈ J, ¬ (a ≤ u.val ∧ u.val < b)) → traj b = traj a := by
      intro a b hab hb hno
      induction b with
      | zero => rw [show a = 0 by omega]
      | succ b ih =>
        by_cases heq : a = b + 1
        · rw [heq]
        · have hab' : a ≤ b := by omega
          have hblt : b < ts.length := Nat.lt_of_succ_le hb
          have hnotJ : (⟨b, hblt⟩ : Fin ts.length) ∉ J := fun hmem =>
            hno ⟨b, hblt⟩ hmem ⟨hab', Nat.lt_succ_self b⟩
          have hstay : traj (b + 1) = traj b := by
            by_contra hne; exact hnotJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [hstay]
          exact ih hab' (Nat.le_of_succ_le hb) fun u hu ⟨h1, h2⟩ => hno u hu ⟨h1, Nat.lt_succ_of_lt h2⟩
    have hwalk_eq : ∀ r : Fin m, walkPos y dirs r.val = emb (traj ((idxB r).val + 1)) := by
      intro r
      rcases r with ⟨r, hr⟩
      induction r with
      | zero =>
        change y = emb (traj ((idxB ⟨0, hr⟩).val + 1))
        have htr_last : traj ts.length = traj ((idxB ⟨0, hr⟩).val + 1) := by
          refine hconst (idxB ⟨0, hr⟩).isLt le_rfl fun u hu ⟨huge, _⟩ => ?_
          have h0 := hcntB_idx ⟨0, hr⟩
          dsimp only at h0
          have hpos : 0 < cntB ((idxB ⟨0, hr⟩).val + 1) :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huge⟩⟩
          omega
        rw [← htr_last, htraj_last, hy_emb]
      | succ r ih =>
        have hr' : r < m := Nat.lt_of_succ_lt hr
        have hstep_walk : walkPos y dirs (r + 1) = latStep (walkPos y dirs r) (dirs ⟨r, hr'⟩) := by
          simp [walkPos, hr']
        rw [hstep_walk, ih hr', ← (Classical.choose_spec (hjump_r ⟨r, hr'⟩)).1]
        congr 1
        refine hconst (hidxB_anti (show (⟨r, hr'⟩ : Fin m) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r))
          (Nat.le_of_lt (idxB ⟨r, hr'⟩).isLt) fun u hu ⟨h1, h2⟩ => ?_
        let k := eJ.symm ⟨u, hu⟩
        have hk_eq : (eJ k).1 = u := congr_arg Subtype.val (eJ.apply_symm_apply ⟨u, hu⟩)
        have hgt1 : J.card - 1 - (r + 1) < k.val := by
          have hlt1 : (idxB ⟨r + 1, hr⟩).val < (eJ k).1.val := by rw [hk_eq]; omega
          exact eJ.lt_iff_lt.mp hlt1
        have hlt2 : k.val < J.card - 1 - r := by
          have hlt2' : (eJ k).1.val < (idxB ⟨r, hr'⟩).val := by rw [hk_eq]; exact h2
          exact eJ.lt_iff_lt.mp hlt2'
        omega
    have ht_anti : StrictAnti (fun r : Fin m => ts[(idxB r).val]'(idxB r).isLt) :=
      fun r₁ r₂ hlt => hts_mono (idxB r₂).isLt (idxB r₁).isLt (hidxB_anti hlt)
    have hbell_r : ∀ r : Fin m, ts[(idxB r).val]'(idxB r).isLt ∈ bells (chronWalkEdge y dirs r) ω := fun r => by
      unfold chronWalkEdge; rw [hwalk_eq r]; exact (Classical.choose_spec (hjump_r r)).2
    exact hNoBwd (mem_iUnion_BwdPathDyadic_of_chain hβ hRange dirs _ ht_anti hbell_r)
  -- Since `J.card < m`, EVERY vertex along `traj` is strictly interior!
  have hall_int : ∀ i ≤ ts.length, ∀ j : Fin d, (emb (traj i) j).natAbs + 1 < L / 2 := fun i hi j => by
    have hk_eq : ts.length - (ts.length - i) = i := by omega
    have hcnt_le : cntB i ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h1 := hsuff (ts.length - i) (Nat.sub_le _ _) (by rw [hk_eq]; exact le_trans hcnt_le (Nat.le_of_lt hJ_lt)) j
    rw [hk_eq] at h1
    have h2 := Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ j)
    omega
  refine ⟨emb v₀, ?_⟩
  have hres := endsAt_of_interior_torus_traj hβ hRange hL2 hNotSimul v₀ hall_int
  have hsr : sortedTorusPerm bells L ω v₀ = red L y := (sortedTorusPerm bells L ω).apply_symm_apply _
  rwa [hsr, hy_emb] at hres

/-- Uniqueness & injectivity of `frozenEndsAt` on `ω ∉ SimulSet` via large-`L` torus agreement. -/
lemma endsAt_unique_and_inj {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hω : ω ∉ SimulSet bells β) :
    (∀ x y₁ y₂, frozenEndsAt bells ω x y₁ → frozenEndsAt bells ω x y₂ → y₁ = y₂) ∧
    (∀ x₁ x₂ y, frozenEndsAt bells ω x₁ y → frozenEndsAt bells ω x₂ y → x₁ = x₂) := by
  constructor
  · intro x y₁ y₂ h1 h2
    obtain ⟨L₁, hL₁⟩ := eventually_fTor_eq_of_endsAt hβ hd hRange hω h1
    obtain ⟨L₂, hL₂⟩ := eventually_fTor_eq_of_endsAt hβ hd hRange hω h2
    have e1 := hL₁ (max L₁ L₂) (le_max_left _ _)
    have e2 := hL₂ (max L₁ L₂) (le_max_right _ _)
    rw [← e1, e2]
  · intro x₁ x₂ y h1 h2
    obtain ⟨L₁, hL₁⟩ := eventually_fTor_eq_of_endsAt hβ hd hRange hω h1
    obtain ⟨L₂, hL₂⟩ := eventually_fTor_eq_of_endsAt hβ hd hRange hω h2
    have e1 := hL₁ (max L₁ L₂) (le_max_left _ _)
    have e2 := hL₂ (max L₁ L₂) (le_max_right _ _)
    exact (fTor bells β hd (max L₁ L₂) ω).injective (e1.trans e2.symm)

/-! ## Section 4: Infinite-Volume Permutation `πInf`, Measurability, Local Convergence, and Main Theorem -/

/-- Exact infinite-volume permutation `πInf ω : Equiv.Perm (Lat d)` realizing `frozenEndsAt` on `GoodInf`. -/
def πInf {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (hβ : 0 < β) (hd : 0 < d) (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (ω : Ω) : Equiv.Perm (Lat d) :=
  if h : ω ∈ GoodInf bells β then
    Equiv.ofBijective (fun x => Classical.choose (exists_endsAt_of_GoodInf hβ hRange h x))
      ⟨fun x₁ x₂ heq => by
        dsimp only at heq
        exact (endsAt_unique_and_inj hβ hd hRange h.1).2 x₁ x₂ _
          (Classical.choose_spec (exists_endsAt_of_GoodInf hβ hRange h x₁))
          (by rw [heq]; exact Classical.choose_spec (exists_endsAt_of_GoodInf hβ hRange h x₂)),
       fun y => by
        obtain ⟨x, hx⟩ := exists_preimage_endsAt_of_GoodInf hβ hRange h y
        exact ⟨x, (endsAt_unique_and_inj hβ hd hRange h.1).1 x _ y
          (Classical.choose_spec (exists_endsAt_of_GoodInf hβ hRange h x)) hx⟩⟩
  else 1

lemma πInf_iff_endsAt_of_GoodInf {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (x y : Lat d) :
    πInf bells β hβ hd hRange ω x = y ↔ frozenEndsAt bells ω x y := by
  have hval : πInf bells β hβ hd hRange ω x =
      Classical.choose (exists_endsAt_of_GoodInf hβ hRange hGood x) := by
    unfold πInf; simp only [eq_true hGood, dite_true]; rfl
  rw [hval]
  constructor
  · rintro rfl; exact Classical.choose_spec (exists_endsAt_of_GoodInf hβ hRange hGood x)
  · intro hend
    exact (endsAt_unique_and_inj hβ hd hRange hGood.1).1 x _ y
      (Classical.choose_spec (exists_endsAt_of_GoodInf hβ hRange hGood x)) hend

lemma eventually_fTor_eq_πInf {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (x : Lat d) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → fTor bells β hd L ω x = πInf bells β hβ hd hRange ω x :=
  eventually_fTor_eq_of_endsAt hβ hd hRange hGood.1
    ((πInf_iff_endsAt_of_GoodInf hβ hd hRange hGood x _).mp rfl)

lemma measurableSet_πInf_apply_eq {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (x y : Lat d) :
    MeasurableSet {ω | πInf bells β hβ hd hRange ω x = y} := by
  have hrew : {ω | πInf bells β hβ hd hRange ω x = y} =
      (GoodInf bells β ∩ ⋃ L₀ : ℕ, ⋂ k : ℕ, {ω | fTor bells β hd (L₀ + k) ω x = y}) ∪
      ((GoodInf bells β)ᶜ ∩ {ω | x = y}) := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
    by_cases hGood : ω ∈ GoodInf bells β
    · simp only [eq_true hGood, true_and, not_true_eq_false, false_and, or_false]
      obtain ⟨L₀, hL₀⟩ := eventually_fTor_eq_πInf hβ hd hRange hGood x
      constructor
      · intro heq
        exact ⟨L₀, fun k => (hL₀ (L₀ + k) (Nat.le_add_right L₀ k)).trans heq⟩
      · rintro ⟨L₁, hL₁⟩
        have h1 := hL₀ (L₀ + L₁) (Nat.le_add_right L₀ L₁)
        have h2 := hL₁ L₀
        rw [Nat.add_comm] at h2
        exact h1.symm.trans h2
    · simp only [eq_false hGood, false_and, not_false_eq_true, true_and, false_or]
      have h1 : πInf bells β hβ hd hRange ω = 1 := dite_eq_right_of_eq_false (eq_false hGood)
      change πInf bells β hβ hd hRange ω x = y ↔ x = y
      rw [h1]; rfl
  rw [hrew]
  refine ((measurableSet_GoodInf hMeas β).inter (MeasurableSet.iUnion fun L₀ =>
    MeasurableSet.iInter fun k => measurableSet_fTor_apply_eq hMeas β hd (L₀ + k) x y)).union ?_
  refine (measurableSet_GoodInf hMeas β).compl.inter ?_
  by_cases h : x = y <;> simp [h]

lemma measurable_πInf_apply {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (x : Lat d) :
    Measurable (fun ω => πInf bells β hβ hd hRange ω x) := by
  intro s _
  have hpre : (fun ω => πInf bells β hβ hd hRange ω x) ⁻¹' s =
      ⋃ y : {y : Lat d // y ∈ s}, {ω | πInf bells β hβ hd hRange ω x = y.1} := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun y => measurableSet_πInf_apply_eq hβ hd hRange hMeas x y.1

lemma measurableSet_iterate_apply_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (g : Ω → Equiv.Perm (Lat d)) (hg : ∀ x y, MeasurableSet {ω | g ω x = y}) :
    ∀ (r : ℕ) (x y : Lat d), MeasurableSet {ω | ((g ω : Lat d → Lat d)^[r]) x = y} := by
  intro r
  induction r with
  | zero => intro x y; by_cases h : x = y <;> simp [h]
  | succ r ih =>
    intro x y
    have hrew : {ω | ((g ω : Lat d → Lat d)^[r + 1]) x = y} =
        ⋃ z : Lat d, {ω | g ω x = z} ∩ {ω | ((g ω : Lat d → Lat d)^[r]) z = y} := by
      ext ω; simp [Function.iterate_succ_apply]
    rw [hrew]
    exact MeasurableSet.iUnion fun z => (hg x z).inter (ih z y)

lemma eventually_iterate_fTor_eq_πInf {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) :
    ∀ (r : ℕ) (x : Lat d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ((fTor bells β hd L ω : Lat d → Lat d)^[r]) x =
        ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[r]) x := by
  intro r
  induction r with
  | zero => intro x; exact ⟨0, fun _ _ => rfl⟩
  | succ r ih =>
    intro x
    obtain ⟨L₁, hL₁⟩ := eventually_fTor_eq_πInf hβ hd hRange hGood x
    obtain ⟨L₂, hL₂⟩ := ih (πInf bells β hβ hd hRange ω x)
    refine ⟨max L₁ L₂, fun L hL => ?_⟩
    simp only [Function.iterate_succ_apply]
    rw [hL₁ L ((le_max_left _ _).trans hL), hL₂ L ((le_max_right _ _).trans hL)]

/-- Local path-convergence hypothesis for `TothJointSoftPinLimit`. -/
lemma local_path_convergence {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (T : Finset (Lat d)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (μProd (d := d) μ {ω' : Ω × (Lat d → ℝ) | ∃ x ∈ T, ∃ i < n,
        ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ≠
          ((πInf bells β hβ hd hRange ω'.1 : Lat d → Lat d)^[i + 1]) x}).toReal < ε := by
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  let BadL : ℕ → Set Ω := fun L =>
    {ω : Ω | ∃ x ∈ T, ∃ i < n,
      ((fTor bells β hd L ω : Lat d → Lat d)^[i + 1]) x ≠
        ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[i + 1]) x}
  let TailL : ℕ → Set Ω := fun L₀ => ⋃ L : {L : ℕ // L₀ ≤ L}, BadL L.1
  have hmBadL : ∀ L : ℕ, MeasurableSet (BadL L) := fun L => by
    have hrew : BadL L = ⋃ x : T, ⋃ i : Fin n,
        (⋃ y : Lat d, {ω | ((fTor bells β hd L ω : Lat d → Lat d)^[i.val + 1]) x.1 = y} ∩
          {ω | ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[i.val + 1]) x.1 = y})ᶜ := by
      ext ω
      simp only [BadL, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, hxT, i, hin, hne⟩
        refine ⟨⟨x, hxT⟩, ⟨i, hin⟩, ?_⟩
        rintro ⟨y, h1, h2⟩
        exact hne (h1.trans h2.symm)
      · rintro ⟨⟨x, hxT⟩, ⟨i, hin⟩, hne⟩
        exact ⟨x, hxT, i, hin, fun heq => hne ⟨_, heq, rfl⟩⟩
    rw [hrew]
    refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun i =>
      (MeasurableSet.iUnion fun y => ?_).compl
    exact (measurableSet_iterate_apply_eq (fTor bells β hd L)
        (measurableSet_fTor_apply_eq hMeas β hd L) (i.val + 1) x.1 y).inter
      (measurableSet_iterate_apply_eq (πInf bells β hβ hd hRange)
        (measurableSet_πInf_apply_eq hβ hd hRange hMeas) (i.val + 1) x.1 y)
  have hmTail : ∀ L₀ : ℕ, MeasurableSet (TailL L₀) := fun L₀ =>
    MeasurableSet.iUnion fun L => hmBadL L.1
  have hAnti : Antitone TailL := fun a b hab ω hω => by
    rcases Set.mem_iUnion.mp hω with ⟨⟨L, hLb⟩, hL⟩
    exact Set.mem_iUnion.mpr ⟨⟨L, hab.trans hLb⟩, hL⟩
  have hInter_sub : (⋂ L₀ : ℕ, TailL L₀) ⊆ (GoodInf bells β)ᶜ := fun ω hω hGood => by
    have hAll : ∀ p : T × Fin n, ∃ L_p : ℕ, ∀ L : ℕ, L_p ≤ L →
        ((fTor bells β hd L ω : Lat d → Lat d)^[p.2.val + 1]) p.1.1 =
          ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[p.2.val + 1]) p.1.1 :=
      fun p => eventually_iterate_fTor_eq_πInf hβ hd hRange hGood (p.2.val + 1) p.1.1
    let Lmax : ℕ := Finset.univ.sup (fun p : T × Fin n => Classical.choose (hAll p))
    rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hω Lmax) with ⟨⟨L, hLge⟩, x, hxT, i, hin, hne⟩
    let p : T × Fin n := (⟨x, hxT⟩, ⟨i, hin⟩)
    have hLp : Classical.choose (hAll p) ≤ L :=
      (Finset.le_sup (f := fun p : T × Fin n => Classical.choose (hAll p)) (Finset.mem_univ p)).trans hLge
    exact hne (Classical.choose_spec (hAll p) L hLp)
  have hInter_zero : μ (⋂ L₀ : ℕ, TailL L₀) = 0 :=
    measure_mono_null hInter_sub (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois)
  have hTend := tendsto_measure_iInter_atTop (μ := μ) (s := TailL)
    (fun L₀ => (hmTail L₀).nullMeasurableSet) hAnti ⟨0, measure_ne_top μ _⟩
  rw [hInter_zero] at hTend
  have hTendReal : Filter.Tendsto (fun L₀ => (μ (TailL L₀)).toReal) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
    have hcomp := hcont.tendsto.comp hTend
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp
  have hev : ∀ᶠ L₀ in Filter.atTop, (μ (TailL L₀)).toReal < ε :=
    hTendReal.eventually (gt_mem_nhds hε)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨L₀, fun L hL => ?_⟩
  have hprod_eq : (μProd (d := d) μ {ω' : Ω × (Lat d → ℝ) | ∃ x ∈ T, ∃ i < n,
        ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ≠
          ((πInf bells β hβ hd hRange ω'.1 : Lat d → Lat d)^[i + 1]) x}).toReal =
      (μ (BadL L)).toReal := by
    have hset : {ω' : Ω × (Lat d → ℝ) | ∃ x ∈ T, ∃ i < n,
          ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ≠
            ((πInf bells β hβ hd hRange ω'.1 : Lat d → Lat d)^[i + 1]) x} = BadL L ×ˢ Set.univ := by
      ext ⟨ω, u⟩; simp only [Set.mem_prod, Set.mem_univ, and_true]; rfl
    rw [hset, μProd, Measure.prod_prod, measure_univ, mul_one]
  rw [hprod_eq]
  have hsub : BadL L ⊆ TailL L₀ := fun ω hω => Set.mem_iUnion.mpr ⟨⟨L, hL⟩, hω⟩
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt (hL₀ L₀ le_rfl)

/-- **Main Capstone Theorem** (exact statement of `Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits`). -/
theorem main_theorem :
    ∀ (d : ℕ), 3 ≤ d → ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ β : ℝ, b ≤ β →
    ∃ R₀ : ℕ,
    let X := (Fin d → ℤ)
    let E := X × Fin d
    let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
    let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (bells : E → Ω → Finset ℝ),
    let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
      ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
    (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
    (∀ e s t, Measurable (count e s t)) →
    (∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
    let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
      ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
    let step := fun (ω : Ω) (p r : ℝ × X) =>
      p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
        ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))
    let endsAt := fun (ω : Ω) (x y : X) =>
      ∃ t : ℝ, Relation.ReflTransGen (step ω) (0,x) (t,y) ∧
        (∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t)
    ∃ π : Ω → Equiv.Perm X,
      (∀ x, Measurable (fun ω => π ω x)) ∧
      μ {ω | ¬ (∀ x y, π ω x = y ↔ endsAt ω x y)} = 0 ∧
      (
    let walk := fun ω n (x : X) => Nat.iterate (π ω : X → X) n x
    let free := fun ω x => ∀ n : ℕ, 0 < n → walk ω n x ≠ x
    let separate := fun (ω : Ω) (k : ℕ) (z : Fin k → X) =>
      (∀ i, free ω (z i)) ∧
      (∀ i j, i ≠ j → ∀ m n : ℕ, walk ω m (z i) ≠ walk ω n (z j))
    (∀ R : ℕ, R₀ ≤ R →
      let mass := c * β * (R : ℝ) ^ (d - 2)
      (μ {ω | ¬ (∃ k : ℕ, mass ≤ (k : ℝ) ∧ ∃ z : Fin k → X,
        (∀ i j, |z i j| ≤ (R : ℤ)) ∧ separate ω k z)}).toReal ≤ Real.exp (-mass)) ∧
    μ {ω | ¬ (∀ k : ℕ, ∃ z : Fin k → X, separate ω k z)} = 0) := by
  intro d hd3
  have hd : 0 < d := by omega
  obtain ⟨b_min, c_mesh, hb_min, hc_mesh, hCont⟩ := continuous_torus_mesh_moment_bound hd3
  obtain ⟨c, hc_pos, hLastTests⟩ := Conjectures.EdgePublic.TothLastTestsAndOrbitCount d hd3 c_mesh hc_mesh
  refine ⟨b_min, c, lt_of_lt_of_le zero_lt_one hb_min, hc_pos, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hb_min.trans hβ)
  obtain ⟨R₀, T_mesh, hT_mesh⟩ := hCont β hβ
  refine ⟨R₀, fun Ω _ μ _ bells hRange hMeas hPois => ?_⟩
  let π : Ω → Equiv.Perm (Lat d) := πInf bells β hβ_pos hd hRange
  have hπ_meas : ∀ x y : Lat d, MeasurableSet {ω | π ω x = y} :=
    measurableSet_πInf_apply_eq hβ_pos hd hRange hMeas
  have hπ_ends : μ {ω | ¬ (∀ x y : Lat d, π ω x = y ↔ frozenEndsAt bells ω x y)} = 0 := by
    refine measure_mono_null (t := (GoodInf bells β)ᶜ)
      (fun ω hω hGood => hω fun x y => πInf_iff_endsAt_of_GoodInf hβ_pos hd hRange hGood x y)
      (measure_GoodInf_compl_eq_zero hβ_pos μ bells hMeas hPois)
  -- Establish exponential-moment bound for `returned R` via `TothJointSoftPinLimit`:
  have hRet_mom : ∀ R : ℕ, R₀ ≤ R →
      (∀ x ∈ T_mesh R, ∀ i : Fin d, |x i| ≤ (R : ℤ)) ∧
      c_mesh * β * (R : ℝ) ^ (d - 2) ≤ ((T_mesh R).card : ℝ) ∧
      (∫ ω, (2 : ℝ) ^ ((T_mesh R).card -
        ((T_mesh R).filter (fun x => ∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R)).card) ∂μ) ≤
        (9 / 8 : ℝ) ^ (T_mesh R).card := by
    intro R hR
    obtain ⟨hBox, hCard, hMom_fTor⟩ := hT_mesh R hR
    refine ⟨hBox, hCard, ?_⟩
    have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
    have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
    let p' : (Ω × (Lat d → ℝ)) → Equiv.Perm (Lat d) := fun ω' => π ω'.1
    let f' : ℕ → (Ω × (Lat d → ℝ)) → Equiv.Perm (Lat d) := fun L ω' => fTor bells β hd L ω'.1
    have hfam_meas : ∀ g, (g = p' ∨ ∃ L, g = f' L) → ∀ (x y : Lat d) (i : ℕ),
        MeasurableSet {ω' : Ω × (Lat d → ℝ) | Nat.iterate (g ω' : Lat d → Lat d) (i + 1) x = y} := by
      rintro g (rfl | ⟨L, rfl⟩) x y i
      · exact measurable_fst (measurableSet_iterate_apply_eq π hπ_meas (i + 1) x y)
      · exact measurable_fst (measurableSet_iterate_apply_eq (fTor bells β hd L)
          (measurableSet_fTor_apply_eq hMeas β hd L) (i + 1) x y)
    have hfam_indep : ∀ g, (g = p' ∨ ∃ L, g = f' L) → ∀ x ∈ T_mesh R, ∀ n : ℕ,
        ∀ v : Fin n → Lat d, Function.Injective v →
        ∀ q : ℝ, 0 < q → q < 1 →
          (μProd (d := d) μ {ω' | (∀ i : Fin n, Nat.iterate (g ω' : Lat d → Lat d) (i.val + 1) x = v i) ∧
            ∀ i : Fin n, q < uPin (v i) ω'}).toReal =
          (μProd (d := d) μ {ω' | ∀ i : Fin n, Nat.iterate (g ω' : Lat d → Lat d) (i.val + 1) x = v i}).toReal *
            (1 - q) ^ n := by
      rintro g (rfl | ⟨L, rfl⟩) x _ n v hv q hq0 hq1
      · let A : Set Ω := {ω | ∀ i : Fin n, Nat.iterate (π ω : Lat d → Lat d) (i.val + 1) x = v i}
        have h1 := prob_uPin_gt_indep μ (A := A) v hv hq0 hq1
        have h2 : (μProd (d := d) μ {ω' : Ω × (Lat d → ℝ) | ω'.1 ∈ A}).toReal = (μ A).toReal := by
          have hset : {ω' : Ω × (Lat d → ℝ) | ω'.1 ∈ A} = A ×ˢ Set.univ := by
            ext ⟨ω, u⟩; simp only [Set.mem_prod, Set.mem_univ, and_true]; rfl
          rw [hset, μProd, Measure.prod_prod, measure_univ, mul_one]
        rw [← h2] at h1
        exact h1
      · let A : Set Ω := {ω | ∀ i : Fin n, Nat.iterate (fTor bells β hd L ω : Lat d → Lat d) (i.val + 1) x = v i}
        have h1 := prob_uPin_gt_indep μ (A := A) v hv hq0 hq1
        have h2 : (μProd (d := d) μ {ω' : Ω × (Lat d → ℝ) | ω'.1 ∈ A}).toReal = (μ A).toReal := by
          have hset : {ω' : Ω × (Lat d → ℝ) | ω'.1 ∈ A} = A ×ˢ Set.univ := by
            ext ⟨ω, u⟩; simp only [Set.mem_prod, Set.mem_univ, and_true]; rfl
          rw [hset, μProd, Measure.prod_prod, measure_univ, mul_one]
        rw [← h2] at h1
        exact h1
    have hSoft := (Conjectures.EdgePublic.TothJointSoftPinLimit (Lat d) (Ω × (Lat d → ℝ))
      (μProd (d := d) μ) (T_mesh R) p' f' uPin
      (fun x => ⟨measurable_uPin x, measure_uPin_le_zero μ x⟩)
      hfam_meas hfam_indep
      (fun n ε hε => local_path_convergence hβ_pos hd μ bells hRange hMeas hPois (T_mesh R) n hε)
      (fun q hq0 hq1 => hMom_fTor Ω μ bells hRange hMeas hPois q hq0 hq1)).2.2
    -- Relate `actual` on `Ω × (Lat d → ℝ)` to `returned R` on `Ω`:
    have hcard_eq : ∀ ω : Ω,
        ((T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T_mesh R)).card =
        (T_mesh R).card - ((T_mesh R).filter (fun x => ∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R)).card := by
      intro ω
      have hpred : ∀ x : Lat d,
          (∃ i : ℕ, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T_mesh R) ↔
          ¬ (∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R) := fun x => by
        constructor
        · rintro ⟨i, hi⟩ hall; exact hall (i + 1) (Nat.succ_pos i) hi
        · intro hnot; push Not at hnot
          rcases hnot with ⟨n, hn, hmem⟩
          cases n with
          | zero => omega
          | succ i => exact ⟨i, hmem⟩
      have hfilt_eq : (T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T_mesh R) =
          (T_mesh R).filter (fun x => ¬ (∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R)) :=
        Finset.filter_congr fun x _ => hpred x
      have hadd : ((T_mesh R).filter (fun x => ∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R)).card +
          ((T_mesh R).filter (fun x => ¬ (∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R))).card =
          (T_mesh R).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
          Finset.filter_union_filter_not_eq]
      rw [hfilt_eq]; omega
    have hint_ret : Integrable (fun ω' : Ω × (Lat d → ℝ) =>
        (2 : ℝ) ^ ((T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R)).card)
        (μProd (d := d) μ) := by
      have hmeas_act : Measurable (fun ω' : Ω × (Lat d → ℝ) =>
          (2 : ℝ) ^ ((T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R)).card) := by
        have heq : (fun ω' : Ω × (Lat d → ℝ) =>
            (2 : ℝ) ^ ((T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R)).card) =
            fun ω' => ∏ x ∈ T_mesh R,
              if (∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R) then (2 : ℝ) else 1 := by
          funext ω'; rw [← Finset.prod_filter]; simp
        rw [heq]
        refine Finset.measurable_fun_prod _ fun x _ => Measurable.ite ?_ measurable_const measurable_const
        have hrew : {ω' : Ω × (Lat d → ℝ) | ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R} =
            ⋃ i : ℕ, ⋃ y : T_mesh R, {ω' | Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x = y.1} := by
          ext ω'; simp
        rw [hrew]
        exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun y =>
          hfam_meas p' (Or.inl rfl) x y.1 i
      refine (integrable_const ((2 : ℝ) ^ (T_mesh R).card)).mono' hmeas_act.aestronglyMeasurable ?_
      exact ae_of_all _ fun ω' => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
    have hint_eq : (∫ ω, (2 : ℝ) ^ ((T_mesh R).card -
          ((T_mesh R).filter (fun x => ∀ n : ℕ, 0 < n → Nat.iterate (π ω : Lat d → Lat d) n x ∉ T_mesh R)).card) ∂μ) =
        ∫ ω', (2 : ℝ) ^ ((T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R)).card
          ∂(μProd (d := d) μ) := by
      have hprod := MeasureTheory.integral_prod (μ := μ) (ν := μPin d)
        (f := fun ω' : Ω × (Lat d → ℝ) =>
          (2 : ℝ) ^ ((T_mesh R).filter (fun x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T_mesh R)).card)
        hint_ret
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hprod
      unfold μProd
      rw [hprod]
      exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [hcard_eq ω])
    rw [hint_eq]
    exact hSoft
  have hLast := hLastTests β hβ_pos Ω μ π T_mesh R₀ hπ_meas hRet_mom
  exact ⟨π, measurable_πInf_apply hβ_pos hd hRange hMeas, hπ_ends,
    fun R hR => (hLast.2.1 R hR).2, hLast.2.2⟩

end InfiniteVolumeAndMain

end TothCapstone

end


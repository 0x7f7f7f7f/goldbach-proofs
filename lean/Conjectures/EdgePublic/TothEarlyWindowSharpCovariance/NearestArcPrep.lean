import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14

/-!
# Section 15.10 (Q27 & Q28): Nearest-Neighbor Directed Arc Tail via Adaptive Exploration

Pure Mathlib (finite sums + `tendsto_discAvg_avg`, zero MeasureTheory):
1. `adaptive_bern_exp_le`: exact Chernoff bound for any adaptive `B`-query Bernoulli(`p`)
   exploration rule on `ι → Bool` (`[Fintype ι] [DecidableEq ι]`).
2. `noDoubleHit`: event that no vertex has `≥ 2` active incident switches in any slice
   (failure probability `≤ 4 d^2 V β^2 / N`), giving pointwise evaluation, single-switch
   peeling, and exact vertex-translation equivariance of `slicePerm` and `permOf`.
3. Slice-level trajectory exploration in `SwitchCfg d l N` + discrete Q27 double counting
   -> continuous-time `prob_nn_firstHit_le_Q28`:
   `P(hasFirstHit x (x + e_dir) n m) ≤ (8 d + 2 / β) * P(n ≤ len 0 ≤ m) + (4 / β) * exp(-n)`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14

section AdaptiveBernoulliChernoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of active (`true`) bits discovered in up to `B` adaptive queries starting from `S`. -/
def adaptCount (choose : Finset ι → (ι → Bool) → Option ι)
    (ω : ι → Bool) : ℕ → Finset ι → ℕ
  | 0, _ => 0
  | B + 1, S =>
    match choose S ω with
    | none => 0
    | some m => (if ω m then 1 else 0) + adaptCount choose ω B (insert m S)

/-- Final set of queried indices after up to `B` adaptive queries starting from `S`. -/
def adaptSet (choose : Finset ι → (ι → Bool) → Option ι)
    (ω : ι → Bool) : ℕ → Finset ι → Finset ι
  | 0, S => S
  | B + 1, S =>
    match choose S ω with
    | none => S
    | some m => adaptSet choose ω B (insert m S)

omit [Fintype ι] in
lemma subset_adaptSet (choose : Finset ι → (ι → Bool) → Option ι) (ω : ι → Bool) :
    ∀ (B : ℕ) (S : Finset ι), S ⊆ adaptSet choose ω B S
  | 0, _ => Subset.refl _
  | B + 1, S => by
    simp only [adaptSet]
    cases choose S ω with
    | none => exact Subset.refl _
    | some m => exact (subset_insert m S).trans (subset_adaptSet choose ω B (insert m S))

lemma adaptCount_eq_card_active (choose : Finset ι → (ι → Bool) → Option ι)
    (hfresh : ∀ S ω m, choose S ω = some m → m ∉ S) (ω : ι → Bool) :
    ∀ (B : ℕ) (S : Finset ι),
      adaptCount choose ω B S = ((adaptSet choose ω B S \ S).filter (fun m => ω m = true)).card
  | 0, S => by simp [adaptCount, adaptSet]
  | B + 1, S => by
    simp only [adaptCount, adaptSet]
    cases hch : choose S ω with
    | none => simp
    | some m =>
      have hmS : m ∉ S := hfresh S ω m hch
      have ih := adaptCount_eq_card_active choose hfresh ω B (insert m S)
      have hm_in : m ∈ adaptSet choose ω B (insert m S) :=
        subset_adaptSet choose ω B (insert m S) (mem_insert_self m S)
      have hsdiff : adaptSet choose ω B (insert m S) \ S =
          insert m (adaptSet choose ω B (insert m S) \ insert m S) := by
        ext x
        simp only [mem_sdiff, mem_insert]
        constructor
        · intro ⟨hx1, hx2⟩
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨hx1, fun h => h.elim hxm hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨hm_in, hmS⟩
          · exact ⟨hx1, fun hxS => hx2 (Or.inr hxS)⟩
      have hm_not : m ∉ adaptSet choose ω B (insert m S) \ insert m S := by simp
      dsimp only
      rw [ih, hsdiff, filter_insert]
      by_cases hwm : ω m = true
      · rw [if_pos hwm, if_pos hwm, card_insert_of_notMem (fun h => hm_not (mem_filter.mp h).1)]
        omega
      · rw [if_neg hwm, if_neg hwm, zero_add]

omit [Fintype ι] in
lemma adaptSet_card_or_none (choose : Finset ι → (ι → Bool) → Option ι)
    (hfresh : ∀ S ω m, choose S ω = some m → m ∉ S) (ω : ι → Bool) :
    ∀ (B : ℕ) (S : Finset ι),
      choose (adaptSet choose ω B S) ω = none ∨
        (adaptSet choose ω B S).card = S.card + B
  | 0, S => Or.inr (by simp [adaptSet])
  | B + 1, S => by
    simp only [adaptSet]
    cases hch : choose S ω with
    | none => exact Or.inl hch
    | some m =>
      have hmS : m ∉ S := hfresh S ω m hch
      rcases adaptSet_card_or_none choose hfresh ω B (insert m S) with hnone | hcard
      · exact Or.inl hnone
      · right; rw [hcard, card_insert_of_notMem hmS]; omega

omit [Fintype ι] in
lemma adaptSet_subset_of_invariant (choose : Finset ι → (ι → Bool) → Option ι)
    (ω : ι → Bool) (T : Finset ι) (hT : ∀ S m, choose S ω = some m → m ∈ T) :
    ∀ (B : ℕ) (S : Finset ι), S ⊆ T → adaptSet choose ω B S ⊆ T
  | 0, _, hS => hS
  | B + 1, S, hS => by
    simp only [adaptSet]
    cases hch : choose S ω with
    | none => exact hS
    | some m =>
      exact adaptSet_subset_of_invariant choose ω T hT B (insert m S)
        (insert_subset (hT S m hch) hS)

private def remWeight (p : ℝ) (S : Finset ι) (ω : ι → Bool) : ℝ :=
  ∏ x ∈ univ \ S, if ω x then p else 1 - p

private lemma sum_remWeight_fiber (p : ℝ) :
    ∀ (n : ℕ) (S : Finset ι), (univ \ S).card = n → ∀ (α : ι → Bool),
      ∑ ω ∈ univ.filter (fun ω : ι → Bool => ∀ x ∈ S, ω x = α x), remWeight p S ω = 1 := by
  intro n
  induction n with
  | zero =>
    intro S hcard α
    have hS : S = univ := by
      have hemp : univ \ S = ∅ := card_eq_zero.mp hcard
      ext x; simp only [mem_univ, iff_true]
      by_contra hnx
      have : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ x, hnx⟩
      rw [hemp] at this; exact notMem_empty x this
    have hfilt : univ.filter (fun ω : ι → Bool => ∀ x ∈ S, ω x = α x) = {α} := by
      ext ω; simp [hS, funext_iff]
    rw [hfilt, sum_singleton]
    simp [remWeight, hS]
  | succ n ih =>
    intro S hcard α
    have hne : (univ \ S).Nonempty := card_pos.mp (by omega)
    rcases hne with ⟨m, hm⟩
    have hmS : m ∉ S := (mem_sdiff.mp hm).2
    have hcard' : (univ \ insert m S).card = n := by
      have h1 : univ \ S = insert m (univ \ insert m S) := by
        ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
        by_cases hxm : x = m
        · subst hxm; simp [hmS]
        · simp [hxm]
      rw [h1, card_insert_of_notMem (by simp : m ∉ univ \ insert m S)] at hcard; omega
    let fib (S' : Finset ι) (α' : ι → Bool) :=
      univ.filter (fun ω : ι → Bool => ∀ x ∈ S', ω x = α' x)
    have hsplit : fib S α =
        fib (insert m S) (Function.update α m false) ∪
        fib (insert m S) (Function.update α m true) := by
      ext ω
      simp only [fib, mem_union, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro h
        cases hwm : ω m
        · left; intro x hx
          rcases hx with rfl | hxS
          · simp [hwm]
          · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
            simp [Function.update_of_ne hxm, h x hxS]
        · right; intro x hx
          rcases hx with rfl | hxS
          · simp [hwm]
          · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
            simp [Function.update_of_ne hxm, h x hxS]
      · rintro (h | h) x hxS
        · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
          have := h x (Or.inr hxS); simpa [Function.update_of_ne hxm] using this
        · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
          have := h x (Or.inr hxS); simpa [Function.update_of_ne hxm] using this
    have hdisj : Disjoint (fib (insert m S) (Function.update α m false))
        (fib (insert m S) (Function.update α m true)) := by
      rw [disjoint_left]; intro ω h1 h2
      have hf := (mem_filter.mp h1).2 m (mem_insert_self m S)
      have ht := (mem_filter.mp h2).2 m (mem_insert_self m S)
      simp at hf ht; rw [hf] at ht; exact Bool.noConfusion ht
    have hrem : ∀ ω : ι → Bool,
        remWeight p S ω = (if ω m then p else 1 - p) * remWeight p (insert m S) ω := fun ω => by
      unfold remWeight
      have h1 : univ \ S = insert m (univ \ insert m S) := by
        ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
        by_cases hxm : x = m
        · subst hxm; simp [hmS]
        · simp [hxm]
      rw [h1, prod_insert (by simp : m ∉ univ \ insert m S)]
    change ∑ ω ∈ fib S α, remWeight p S ω = 1
    rw [hsplit, sum_union hdisj]
    have hsumF : ∑ ω ∈ fib (insert m S) (Function.update α m false), remWeight p S ω = 1 - p := by
      have heq : ∑ ω ∈ fib (insert m S) (Function.update α m false), remWeight p S ω =
          ∑ ω ∈ fib (insert m S) (Function.update α m false), (1 - p) * remWeight p (insert m S) ω := by
        apply sum_congr rfl; intro ω hω
        have hwm : ω m = false := by simpa using (mem_filter.mp hω).2 m (mem_insert_self m S)
        rw [hrem ω, hwm]; simp
      rw [heq, ← mul_sum, ih (insert m S) hcard' (Function.update α m false), mul_one]
    have hsumT : ∑ ω ∈ fib (insert m S) (Function.update α m true), remWeight p S ω = p := by
      have heq : ∑ ω ∈ fib (insert m S) (Function.update α m true), remWeight p S ω =
          ∑ ω ∈ fib (insert m S) (Function.update α m true), p * remWeight p (insert m S) ω := by
        apply sum_congr rfl; intro ω hω
        have hwm : ω m = true := by simpa using (mem_filter.mp hω).2 m (mem_insert_self m S)
        rw [hrem ω, hwm]; simp
      rw [heq, ← mul_sum, ih (insert m S) hcard' (Function.update α m true), mul_one]
    rw [hsumF, hsumT]; ring

/-- Fiberwise exponential moment bound for any adaptive `B`-query Bernoulli(`p`) exploration rule. -/
theorem adaptive_bern_exp_fiber
    (choose : Finset ι → (ι → Bool) → Option ι)
    (hfresh : ∀ S ω m, choose S ω = some m → m ∉ S)
    (hmeas : ∀ S ω₁ ω₂, (∀ x ∈ S, ω₁ x = ω₂ x) → choose S ω₁ = choose S ω₂)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    ∀ (B : ℕ) (S : Finset ι) (α : ι → Bool),
      ∑ ω ∈ univ.filter (fun ω : ι → Bool => ∀ x ∈ S, ω x = α x),
        remWeight p S ω * Real.exp (t * (adaptCount choose ω B S : ℝ)) ≤
        (1 - p + p * Real.exp t) ^ B := by
  have hbase_ge1 : 1 ≤ 1 - p + p * Real.exp t := by
    have he : 1 ≤ Real.exp t := Real.one_le_exp ht
    nlinarith
  intro B
  induction B with
  | zero =>
    intro S α
    simp only [adaptCount, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, pow_zero]
    exact le_of_eq (sum_remWeight_fiber p (univ \ S).card S rfl α)
  | succ B ih =>
    intro S α
    let fib (S' : Finset ι) (α' : ι → Bool) :=
      univ.filter (fun ω : ι → Bool => ∀ x ∈ S', ω x = α' x)
    have hch_const : ∀ ω ∈ fib S α, choose S ω = choose S α := fun ω hω =>
      hmeas S ω α (mem_filter.mp hω).2
    cases hch : choose S α with
    | none =>
      have heq : ∑ ω ∈ fib S α, remWeight p S ω * Real.exp (t * (adaptCount choose ω (B + 1) S : ℝ)) =
          ∑ ω ∈ fib S α, remWeight p S ω := by
        apply sum_congr rfl; intro ω hω
        simp only [adaptCount, hch_const ω hω, hch, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      change ∑ ω ∈ fib S α, _ ≤ _
      rw [heq, sum_remWeight_fiber p (univ \ S).card S rfl α]
      exact one_le_pow₀ hbase_ge1
    | some m =>
      have hmS : m ∉ S := hfresh S α m hch
      have hsplit : fib S α =
          fib (insert m S) (Function.update α m false) ∪
          fib (insert m S) (Function.update α m true) := by
        ext ω
        simp only [fib, mem_union, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro h
          cases hwm : ω m
          · left; intro x hx
            rcases hx with rfl | hxS
            · simp [hwm]
            · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
              simp [Function.update_of_ne hxm, h x hxS]
          · right; intro x hx
            rcases hx with rfl | hxS
            · simp [hwm]
            · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
              simp [Function.update_of_ne hxm, h x hxS]
        · rintro (h | h) x hxS
          · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
            have := h x (Or.inr hxS); simpa [Function.update_of_ne hxm] using this
          · have hxm : x ≠ m := fun h' => hmS (h' ▸ hxS)
            have := h x (Or.inr hxS); simpa [Function.update_of_ne hxm] using this
      have hdisj : Disjoint (fib (insert m S) (Function.update α m false))
          (fib (insert m S) (Function.update α m true)) := by
        rw [disjoint_left]; intro ω h1 h2
        have hf := (mem_filter.mp h1).2 m (mem_insert_self m S)
        have ht' := (mem_filter.mp h2).2 m (mem_insert_self m S)
        simp at hf ht'; rw [hf] at ht'; exact Bool.noConfusion ht'
      have hrem : ∀ ω : ι → Bool,
          remWeight p S ω = (if ω m then p else 1 - p) * remWeight p (insert m S) ω := fun ω => by
        unfold remWeight
        have h1 : univ \ S = insert m (univ \ insert m S) := by
          ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
          by_cases hxm : x = m
          · subst hxm; simp [hmS]
          · simp [hxm]
        rw [h1, prod_insert (by simp : m ∉ univ \ insert m S)]
      change ∑ ω ∈ fib S α, _ ≤ _
      rw [hsplit, sum_union hdisj]
      have hpartF : ∑ ω ∈ fib (insert m S) (Function.update α m false),
            remWeight p S ω * Real.exp (t * (adaptCount choose ω (B + 1) S : ℝ)) ≤
          (1 - p) * (1 - p + p * Real.exp t) ^ B := by
        have heq : ∑ ω ∈ fib (insert m S) (Function.update α m false),
              remWeight p S ω * Real.exp (t * (adaptCount choose ω (B + 1) S : ℝ)) =
            (1 - p) * ∑ ω ∈ fib (insert m S) (Function.update α m false),
              remWeight p (insert m S) ω * Real.exp (t * (adaptCount choose ω B (insert m S) : ℝ)) := by
          rw [mul_sum]; apply sum_congr rfl; intro ω hω
          have hωS : ω ∈ fib S α := by rw [hsplit]; exact mem_union_left _ hω
          have hwm : ω m = false := by simpa using (mem_filter.mp hω).2 m (mem_insert_self m S)
          simp only [adaptCount, hch_const ω hωS, hch, hwm, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [hrem ω, hwm]; simp [mul_assoc]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (ih (insert m S) (Function.update α m false)) (by linarith)
      have hpartT : ∑ ω ∈ fib (insert m S) (Function.update α m true),
            remWeight p S ω * Real.exp (t * (adaptCount choose ω (B + 1) S : ℝ)) ≤
          (p * Real.exp t) * (1 - p + p * Real.exp t) ^ B := by
        have heq : ∑ ω ∈ fib (insert m S) (Function.update α m true),
              remWeight p S ω * Real.exp (t * (adaptCount choose ω (B + 1) S : ℝ)) =
            (p * Real.exp t) * ∑ ω ∈ fib (insert m S) (Function.update α m true),
              remWeight p (insert m S) ω * Real.exp (t * (adaptCount choose ω B (insert m S) : ℝ)) := by
          rw [mul_sum]; apply sum_congr rfl; intro ω hω
          have hωS : ω ∈ fib S α := by rw [hsplit]; exact mem_union_right _ hω
          have hwm : ω m = true := by simpa using (mem_filter.mp hω).2 m (mem_insert_self m S)
          simp only [adaptCount, hch_const ω hωS, hch, hwm, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          rw [hrem ω, hwm]; simp only [↓reduceIte, mul_add, mul_one, Real.exp_add]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (ih (insert m S) (Function.update α m true)) (by positivity)
      calc _ ≤ (1 - p) * (1 - p + p * Real.exp t) ^ B + (p * Real.exp t) * (1 - p + p * Real.exp t) ^ B :=
            (add_le_add hpartF hpartT)
        _ = (1 - p + p * Real.exp t) ^ (B + 1) := by rw [pow_succ']; ring

/-- Unconditional Chernoff bound at `S = ∅` for adaptive `B`-query Bernoulli(`p`) exploration. -/
theorem adaptive_bern_exp_le
    (choose : Finset ι → (ι → Bool) → Option ι)
    (hfresh : ∀ S ω m, choose S ω = some m → m ∉ S)
    (hmeas : ∀ S ω₁ ω₂, (∀ x ∈ S, ω₁ x = ω₂ x) → choose S ω₁ = choose S ω₂)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) (B : ℕ) :
    ∑ ω : ι → Bool, (∏ x : ι, if ω x then p else 1 - p) *
        Real.exp (t * (adaptCount choose ω B ∅ : ℝ)) ≤
      (1 - p + p * Real.exp t) ^ B := by
  have h := adaptive_bern_exp_fiber choose hfresh hmeas hp0 hp1 ht B ∅ (fun _ => false)
  have hfilt : univ.filter (fun ω : ι → Bool => ∀ x ∈ (∅ : Finset ι), ω x = false) = univ := by
    ext ω; simp
  rw [hfilt] at h
  refine (le_of_eq ?_).trans h
  apply sum_congr rfl; intro ω _
  congr 1; unfold remWeight; rw [sdiff_empty]

end AdaptiveBernoulliChernoff

section NoDoubleHitProperties

/-- Standard basis vector in direction `dir` on `(ZMod L)^d`. -/
def eVecT (d L : ℕ) (dir : Fin d) : Fin d → ZMod L :=
  fun i => if i = dir then 1 else 0

/-- Edge `e` touches vertex `v` iff `v` is one of the two endpoints of `e`. -/
def edgeTouch (d l : ℕ) (e : E d l) (v : X d l) : Prop :=
  v = (edgePair d l e).1 ∨ v = (edgePair d l e).2

instance instDecidableEdgeTouch (d l : ℕ) (e : E d l) (v : X d l) :
    Decidable (edgeTouch d l e v) :=
  inferInstanceAs (Decidable (v = (edgePair d l e).1 ∨ v = (edgePair d l e).2))

/-- Set of edge indices touching vertex `v`. -/
noncomputable def touchSet (d l : ℕ) (v : X d l) : Finset (Fin (K_edge d l)) :=
  univ.filter (fun j => edgeTouch d l (edgeEnum d l j) v)

/-- Event that no vertex has `≥ 2` active incident switches in any single slice `s : Fin N`. -/
def noDoubleHit (d l N : ℕ) (ω : SwitchCfg d l N) : Prop :=
  ∀ (s : Fin N) (j₁ j₂ : Fin (K_edge d l)), j₁ ≠ j₂ →
    ω s j₁ = true → ω s j₂ = true →
    ∀ v : X d l, ¬ (edgeTouch d l (edgeEnum d l j₁) v ∧ edgeTouch d l (edgeEnum d l j₂) v)

lemma card_edges_touching (d l : ℕ) (v : X d l) :
    (univ.filter (fun j : Fin (K_edge d l) => edgeTouch d l (edgeEnum d l j) v)).card ≤ 2 * d := by
  let S₁ : Finset (E d l) := univ.image (fun dir : Fin d => (v, dir))
  let S₂ : Finset (E d l) := univ.image (fun dir : Fin d => (fun i : Fin d => v i - if i = dir then 1 else 0, dir))
  have hsub : (univ.filter (fun j : Fin (K_edge d l) => edgeTouch d l (edgeEnum d l j) v)).image (edgeEnum d l) ⊆
      S₁ ∪ S₂ := by
    intro e he
    rcases mem_image.mp he with ⟨j, hj, rfl⟩
    have ht := (mem_filter.mp hj).2
    rcases ht with h1 | h2
    · apply mem_union_left
      refine mem_image.mpr ⟨(edgeEnum d l j).2, mem_univ _, ?_⟩
      simp only [edgePair] at h1
      exact Prod.ext h1 rfl
    · apply mem_union_right
      refine mem_image.mpr ⟨(edgeEnum d l j).2, mem_univ _, ?_⟩
      apply Prod.ext
      · funext a
        have ha := congrFun h2 a
        simp only [edgePair] at ha
        dsimp only
        rw [ha, add_sub_cancel_right]
      · rfl
  have hcard_eq := card_image_of_injective
    (univ.filter (fun j : Fin (K_edge d l) => edgeTouch d l (edgeEnum d l j) v)) (edgeEnum d l).injective
  rw [← hcard_eq]
  calc _ ≤ (S₁ ∪ S₂).card := card_le_card hsub
    _ ≤ S₁.card + S₂.card := card_union_le S₁ S₂
    _ ≤ d + d := by
        have h1 : S₁.card ≤ d := (card_image_le).trans (by simp)
        have h2 : S₂.card ≤ d := (card_image_le).trans (by simp)
        omega
    _ = 2 * d := by omega

lemma mem_touchSet {d l : ℕ} {v : X d l} {j : Fin (K_edge d l)} :
    j ∈ touchSet d l v ↔ edgeTouch d l (edgeEnum d l j) v := by
  simp [touchSet]

lemma card_touchSet_le (d l : ℕ) (v : X d l) : (touchSet d l v).card ≤ 2 * d :=
  card_edges_touching d l v

private lemma sum_bernWeight_two_switches_bool {d l N : ℕ} {p : ℝ} (s₀ : Fin N)
    {j₁ j₂ : Fin (K_edge d l)} (hne : j₁ ≠ j₂) :
    ∑ ω : SwitchCfg d l N,
      (if (ω s₀ j₁ && ω s₀ j₂) = true then bernWeight d l N p ω else 0) = p ^ 2 := by
  let ePair : SwitchCfg d l N ≃ (Fin N × Fin (K_edge d l) → Bool) := (Equiv.curry _ _ _).symm
  have hrew : ∑ ω : SwitchCfg d l N,
        (if (ω s₀ j₁ && ω s₀ j₂) = true then bernWeight d l N p ω else 0) =
      ∑ b : Fin N × Fin (K_edge d l) → Bool,
        if (b (s₀, j₁) && b (s₀, j₂)) = true then
          (∏ x : Fin N × Fin (K_edge d l), if b x then p else 1 - p) else 0 := by
    rw [← Equiv.sum_comp ePair.symm]
    apply sum_congr rfl; intro b _
    have hbw : bernWeight d l N p (ePair.symm b) = ∏ x : Fin N × Fin (K_edge d l), if b x then p else 1 - p := by
      unfold bernWeight; rw [Fintype.prod_prod_type]; rfl
    rw [hbw]; rfl
  rw [hrew, ← sum_filter]
  let S : Finset (Fin N × Fin (K_edge d l)) := {(s₀, j₁), (s₀, j₂)}
  have hpne : (s₀, j₁) ≠ (s₀, j₂) := fun h => hne (congrArg Prod.snd h)
  have hfilt : univ.filter (fun b : Fin N × Fin (K_edge d l) → Bool => (b (s₀, j₁) && b (s₀, j₂)) = true) =
      univ.filter (fun b : Fin N × Fin (K_edge d l) → Bool => ∀ x ∈ S, b x = true) := by
    ext b; simp [S, Bool.and_eq_true]
  rw [hfilt]
  have hterm : ∀ b ∈ univ.filter (fun b : Fin N × Fin (K_edge d l) → Bool => ∀ x ∈ S, b x = true),
      (∏ x : Fin N × Fin (K_edge d l), if b x then p else 1 - p) = p ^ 2 * remWeight p S b := by
    intro b hb
    have hbm := (mem_filter.mp hb).2
    have h1 : b (s₀, j₁) = true := hbm (s₀, j₁) (mem_insert_self _ _)
    have h2 : b (s₀, j₂) = true := hbm (s₀, j₂) (mem_insert_of_mem (mem_singleton_self _))
    unfold remWeight
    have hu : (univ : Finset (Fin N × Fin (K_edge d l))) = S ∪ (univ \ S) := by
      ext x; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; exact Classical.em (x ∈ S)
    conv_lhs => rw [hu, prod_union disjoint_sdiff_self_right]
    have hSprod : (∏ x ∈ S, if b x then p else 1 - p) = p ^ 2 := by
      simp only [S, prod_pair hpne, h1, h2, ↓reduceIte]; ring
    rw [hSprod]
  rw [sum_congr rfl hterm, ← mul_sum, sum_remWeight_fiber p (univ \ S).card S rfl (fun _ => true), mul_one]

open Classical in
lemma sum_bernWeight_two_switches {d l N : ℕ} {p : ℝ} (s₀ : Fin N)
    {j₁ j₂ : Fin (K_edge d l)} (hne : j₁ ≠ j₂) :
    ∑ ω : SwitchCfg d l N,
      (if ω s₀ j₁ = true ∧ ω s₀ j₂ = true then bernWeight d l N p ω else 0) = p ^ 2 := by
  rw [← sum_bernWeight_two_switches_bool s₀ hne]
  apply sum_congr rfl; intro ω _
  by_cases h : ω s₀ j₁ = true ∧ ω s₀ j₂ = true
  · have hb : (ω s₀ j₁ && ω s₀ j₂) = true := Bool.and_eq_true_iff.mpr h
    rw [if_pos h, if_pos hb]
  · have hb : ¬ (ω s₀ j₁ && ω s₀ j₂) = true := fun h' => h (Bool.and_eq_true_iff.mp h')
    rw [if_neg h, if_neg hb]

private noncomputable def doubleHitCount (d l N : ℕ) (ω : SwitchCfg d l N) : ℝ :=
  ∑ s : Fin N, ∑ v : X d l, ∑ j₁ ∈ touchSet d l v, ∑ j₂ ∈ (touchSet d l v).erase j₁,
    if (ω s j₁ && ω s j₂) = true then (1 : ℝ) else 0

private lemma doubleHitCount_nonneg {d l N : ℕ} (ω : SwitchCfg d l N) :
    0 ≤ doubleHitCount d l N ω := by
  unfold doubleHitCount
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split_ifs <;> norm_num

private lemma one_le_doubleHitCount_of_not_noDoubleHit {d l N : ℕ} {ω : SwitchCfg d l N}
    (h : ¬ noDoubleHit d l N ω) : 1 ≤ doubleHitCount d l N ω := by
  unfold noDoubleHit at h; push Not at h
  rcases h with ⟨s, j₁, j₂, hne, h1, h2, v, ht1, ht2⟩
  have hj₁ : j₁ ∈ touchSet d l v := mem_touchSet.mpr ht1
  have hj₂ : j₂ ∈ (touchSet d l v).erase j₁ := mem_erase.mpr ⟨hne.symm, mem_touchSet.mpr ht2⟩
  have hb : (ω s j₁ && ω s j₂) = true := Bool.and_eq_true_iff.mpr ⟨h1, h2⟩
  let g4 (s' : Fin N) (a b : Fin (K_edge d l)) : ℝ :=
    if (ω s' a && ω s' b) = true then (1 : ℝ) else 0
  let g3 (s' : Fin N) (v' : X d l) (a : Fin (K_edge d l)) : ℝ :=
    ∑ b ∈ (touchSet d l v').erase a, g4 s' a b
  let g2 (s' : Fin N) (v' : X d l) : ℝ := ∑ a ∈ touchSet d l v', g3 s' v' a
  let g1 (s' : Fin N) : ℝ := ∑ v' : X d l, g2 s' v'
  have hg4 : ∀ s' a b, 0 ≤ g4 s' a b := fun _ _ _ => by dsimp only [g4]; split_ifs <;> norm_num
  have hg3 : ∀ s' v' a, 0 ≤ g3 s' v' a := fun s' v' a => sum_nonneg fun b _ => hg4 s' a b
  have hg2 : ∀ s' v', 0 ≤ g2 s' v' := fun s' v' => sum_nonneg fun a _ => hg3 s' v' a
  have hg1 : ∀ s', 0 ≤ g1 s' := fun s' => sum_nonneg fun v' _ => hg2 s' v'
  have h1_eq : (1 : ℝ) = g4 s j₁ j₂ := by dsimp only [g4]; rw [if_pos hb]
  have hle1 : g4 s j₁ j₂ ≤ g3 s v j₁ := single_le_sum (f := g4 s j₁) (fun b _ => hg4 s j₁ b) hj₂
  have hle2 : g3 s v j₁ ≤ g2 s v := single_le_sum (f := g3 s v) (fun a _ => hg3 s v a) hj₁
  have hle3 : g2 s v ≤ g1 s := single_le_sum (f := g2 s) (fun v' _ => hg2 s v') (mem_univ v)
  have hle4 : g1 s ≤ ∑ s' : Fin N, g1 s' := single_le_sum (f := g1) (fun s' _ => hg1 s') (mem_univ s)
  exact h1_eq.le.trans (hle1.trans (hle2.trans (hle3.trans hle4)))

private lemma sum_bernWeight_doubleHitCount_le {d l N : ℕ} (p : ℝ) :
    ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * doubleHitCount d l N ω ≤
      (N : ℝ) * (V d l : ℝ) * (4 * (d : ℝ) ^ 2 * p ^ 2) := by
  have hexp : ∀ ω : SwitchCfg d l N,
      bernWeight d l N p ω * doubleHitCount d l N ω =
      ∑ s : Fin N, ∑ v : X d l, ∑ j₁ ∈ touchSet d l v, ∑ j₂ ∈ (touchSet d l v).erase j₁,
        if (ω s j₁ && ω s j₂) = true then bernWeight d l N p ω else 0 := by
    intro ω; unfold doubleHitCount
    simp_rw [mul_sum]; apply sum_congr rfl; intro _ _
    apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
    split_ifs <;> ring
  rw [sum_congr rfl (fun ω _ => hexp ω)]
  have hswap : (∑ ω : SwitchCfg d l N, ∑ s : Fin N, ∑ v : X d l, ∑ j₁ ∈ touchSet d l v, ∑ j₂ ∈ (touchSet d l v).erase j₁,
        if (ω s j₁ && ω s j₂) = true then bernWeight d l N p ω else 0) =
      ∑ s : Fin N, ∑ v : X d l, ∑ j₁ ∈ touchSet d l v, ∑ j₂ ∈ (touchSet d l v).erase j₁, p ^ 2 := by
    rw [sum_comm]; apply sum_congr rfl; intro s _
    rw [sum_comm]; apply sum_congr rfl; intro v _
    rw [sum_comm]; apply sum_congr rfl; intro j₁ _
    rw [sum_comm]; apply sum_congr rfl; intro j₂ hj₂
    exact sum_bernWeight_two_switches_bool s (mem_erase.mp hj₂).1.symm
  rw [hswap]
  calc ∑ _s : Fin N, ∑ v : X d l, ∑ j₁ ∈ touchSet d l v, ∑ _j₂ ∈ (touchSet d l v).erase j₁, p ^ 2
      ≤ ∑ _s : Fin N, ∑ _v : X d l, (4 * (d : ℝ) ^ 2 * p ^ 2) := by
        apply sum_le_sum; intro _ _; apply sum_le_sum; intro v _
        have hcard : ((touchSet d l v).card : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast card_touchSet_le d l v
        calc ∑ j₁ ∈ touchSet d l v, ∑ _j₂ ∈ (touchSet d l v).erase j₁, p ^ 2
            ≤ ∑ _j₁ ∈ touchSet d l v, ∑ _j₂ ∈ touchSet d l v, p ^ 2 :=
              sum_le_sum fun j₁ _ => sum_le_sum_of_subset_of_nonneg (erase_subset j₁ _) fun _ _ _ => sq_nonneg p
          _ = ((touchSet d l v).card : ℝ) ^ 2 * p ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * (d : ℝ)) ^ 2 * p ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg p)
          _ = 4 * (d : ℝ) ^ 2 * p ^ 2 := by ring
    _ = (N : ℝ) * (V d l : ℝ) * (4 * (d : ℝ) ^ 2 * p ^ 2) := by
        simp only [sum_const, card_univ, Fintype.card_fin, card_X, nsmul_eq_mul]; ring

open Classical in
/-- Probability of `¬ noDoubleHit` is `≤ 4 d^2 V β^2 / N`. -/
theorem prob_not_noDoubleHit_le {d l N : ℕ} {β : ℝ} (hN1 : 1 ≤ N) (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ)) :
    ∑ ω ∈ univ.filter (fun ω : SwitchCfg d l N => ¬ noDoubleHit d l N ω),
      bernWeight d l N (β / (N : ℝ)) ω ≤
      4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set p : ℝ := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := fun ω => by
    unfold bernWeight
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> linarith
  rw [sum_filter]
  calc ∑ ω : SwitchCfg d l N, (if ¬ noDoubleHit d l N ω then bernWeight d l N p ω else 0)
      ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * doubleHitCount d l N ω := by
        apply sum_le_sum; intro ω _
        by_cases h : ¬ noDoubleHit d l N ω
        · rw [if_pos h]; exact le_mul_of_one_le_right (hw_nn ω) (one_le_doubleHitCount_of_not_noDoubleHit h)
        · rw [if_neg h]; exact mul_nonneg (hw_nn ω) (doubleHitCount_nonneg ω)
    _ ≤ (N : ℝ) * (V d l : ℝ) * (4 * (d : ℝ) ^ 2 * p ^ 2) := sum_bernWeight_doubleHitCount_le p
    _ = 4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ) := by
        dsimp only [p]; field_simp [hNpos.ne']

open Classical in
/-- Pointwise evaluation of a list product of vertex-disjoint active switches in a slice. -/
private lemma listProd_slice_apply {d l N : ℕ} (ω : SwitchCfg d l N) (s : Fin N)
    (hnd : noDoubleHit d l N ω) :
    ∀ (L : List (Fin (K_edge d l))), L.Nodup → ∀ v : X d l,
      (L.map (fun j => if ω s j then step d l (edgeEnum d l j) else 1)).prod v =
        if h : ∃ j ∈ L, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v then
          step d l (edgeEnum d l (Classical.choose h)) v
        else v := by
  intro L
  induction L with
  | nil => intro _ v; simp
  | cons a rest ih =>
    intro hnodup v
    rcases List.nodup_cons.mp hnodup with ⟨ha_not, hrest_nodup⟩
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    by_cases hwa : ω s a = true
    · rw [if_pos hwa]
      by_cases hta : edgeTouch d l (edgeEnum d l a) v
      · have hno_rest : ¬ ∃ j ∈ rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v := by
          rintro ⟨j, hj, hwj, htj⟩
          exact hnd s a j (fun heq => ha_not (heq ▸ hj)) hwa hwj v ⟨hta, htj⟩
        have hrest_v : (rest.map (fun j => if ω s j then step d l (edgeEnum d l j) else 1)).prod v = v := by
          rw [ih hrest_nodup v, dif_neg hno_rest]
        rw [hrest_v]
        have hex : ∃ j ∈ a :: rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v :=
          ⟨a, List.mem_cons_self, hwa, hta⟩
        rw [dif_pos hex]
        have hch := Classical.choose_spec hex
        have hch_eq : Classical.choose hex = a := by
          by_contra hne
          exact hnd s (Classical.choose hex) a hne hch.2.1 hwa v ⟨hch.2.2, hta⟩
        rw [hch_eq]
      · have hstep_eq : ∀ w : X d l, ¬ edgeTouch d l (edgeEnum d l a) w → step d l (edgeEnum d l a) w = w := by
          intro w hnw; unfold edgeTouch at hnw; push Not at hnw
          exact Equiv.swap_apply_of_ne_of_ne hnw.1 hnw.2
        rw [ih hrest_nodup v]
        by_cases hrest_ex : ∃ j ∈ rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v
        · rw [dif_pos hrest_ex]
          have hch := Classical.choose_spec hrest_ex
          set j₀ := Classical.choose hrest_ex
          have hne_aj : a ≠ j₀ := fun heq => ha_not (heq ▸ hch.1)
          have hnw : ¬ edgeTouch d l (edgeEnum d l a) (step d l (edgeEnum d l j₀) v) := by
            intro hta'
            have htj' : edgeTouch d l (edgeEnum d l j₀) (step d l (edgeEnum d l j₀) v) := by
              rcases hch.2.2 with h1 | h2
              · right; rw [h1]; exact Equiv.swap_apply_left _ _
              · left; rw [h2]; exact Equiv.swap_apply_right _ _
            exact hnd s a j₀ hne_aj hwa hch.2.1 _ ⟨hta', htj'⟩
          rw [hstep_eq _ hnw]
          have hex : ∃ j ∈ a :: rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v :=
            ⟨j₀, List.mem_cons_of_mem a hch.1, hch.2.1, hch.2.2⟩
          rw [dif_pos hex]
          have hch2 := Classical.choose_spec hex
          have hch_eq : Classical.choose hex = j₀ := by
            by_contra hne
            exact hnd s (Classical.choose hex) j₀ hne hch2.2.1 hch.2.1 v ⟨hch2.2.2, hch.2.2⟩
          rw [hch_eq]
        · rw [dif_neg hrest_ex, hstep_eq v hta]
          have hno : ¬ ∃ j ∈ a :: rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v := by
            rintro ⟨j, hj, hwj, htj⟩
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact hta htj
            · exact hrest_ex ⟨j, hjr, hwj, htj⟩
          rw [dif_neg hno]
    · rw [if_neg hwa, Equiv.Perm.one_apply, ih hrest_nodup v]
      by_cases hrest_ex : ∃ j ∈ rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v
      · have hex : ∃ j ∈ a :: rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v := by
          rcases hrest_ex with ⟨j, hj, hwj, htj⟩; exact ⟨j, List.mem_cons_of_mem a hj, hwj, htj⟩
        rw [dif_pos hrest_ex, dif_pos hex]
        have hch1 := Classical.choose_spec hrest_ex
        have hch2 := Classical.choose_spec hex
        have hch_eq : Classical.choose hex = Classical.choose hrest_ex := by
          by_contra hne
          exact hnd s (Classical.choose hex) (Classical.choose hrest_ex) hne hch2.2.1 hch1.2.1 v
            ⟨hch2.2.2, hch1.2.2⟩
        rw [hch_eq]
      · have hno : ¬ ∃ j ∈ a :: rest, ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v := by
          rintro ⟨j, hj, hwj, htj⟩
          rcases List.mem_cons.mp hj with rfl | hjr
          · exact hwa hwj
          · exact hrest_ex ⟨j, hjr, hwj, htj⟩
        rw [dif_neg hrest_ex, dif_neg hno]

open Classical in
lemma slicePerm_apply_of_noDoubleHit {d l N : ℕ} {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) (s : Fin N) (v : X d l) :
    slicePerm d l N ω s v =
      if h : ∃ j : Fin (K_edge d l), ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v then
        step d l (edgeEnum d l (Classical.choose h)) v
      else v := by
  unfold slicePerm
  rw [listProd_slice_apply ω s hnd (List.finRange _) (List.nodup_finRange _) v]
  by_cases h1 : ∃ j ∈ List.finRange (K_edge d l), ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v
  · have h2 : ∃ j : Fin (K_edge d l), ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v := by
      rcases h1 with ⟨j, _, h⟩; exact ⟨j, h⟩
    rw [dif_pos h1, dif_pos h2]
    have hc1 := Classical.choose_spec h1
    have hc2 := Classical.choose_spec h2
    have heq : Classical.choose h1 = Classical.choose h2 := by
      by_contra hne; exact hnd s _ _ hne hc1.2.1 hc2.1 v ⟨hc1.2.2, hc2.2⟩
    rw [heq]
  · have h2 : ¬ ∃ j : Fin (K_edge d l), ω s j = true ∧ edgeTouch d l (edgeEnum d l j) v := by
      rintro ⟨j, h⟩; exact h1 ⟨j, List.mem_finRange j, h⟩
    rw [dif_neg h1, dif_neg h2]

/-- Turning off switch `(s₀, j₀)` in `ω`. -/
def clearSwitch {d l N : ℕ} (ω : SwitchCfg d l N) (s₀ : Fin N) (j₀ : Fin (K_edge d l)) :
    SwitchCfg d l N :=
  fun s j => if s = s₀ ∧ j = j₀ then false else ω s j

lemma noDoubleHit_clearSwitch {d l N : ℕ} {ω : SwitchCfg d l N} (hnd : noDoubleHit d l N ω)
    (s₀ : Fin N) (j₀ : Fin (K_edge d l)) : noDoubleHit d l N (clearSwitch ω s₀ j₀) := by
  intro s j₁ j₂ hne h1 h2 v
  have h1' : ω s j₁ = true := by
    unfold clearSwitch at h1; split_ifs at h1; exact h1
  have h2' : ω s j₂ = true := by
    unfold clearSwitch at h2; split_ifs at h2; exact h2
  exact hnd s j₁ j₂ hne h1' h2' v

open Classical in
/-- On `noDoubleHit`, peeling an active switch `(s₀, j₀)` factors `step (edgeEnum j₀)` out on the left. -/
lemma slicePerm_peel_of_noDoubleHit {d l N : ℕ} {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) {s₀ : Fin N} {j₀ : Fin (K_edge d l)} (hact : ω s₀ j₀ = true) :
    slicePerm d l N ω s₀ =
      step d l (edgeEnum d l j₀) * slicePerm d l N (clearSwitch ω s₀ j₀) s₀ := by
  apply Equiv.ext; intro v
  rw [Equiv.Perm.mul_apply, slicePerm_apply_of_noDoubleHit hnd,
      slicePerm_apply_of_noDoubleHit (noDoubleHit_clearSwitch hnd s₀ j₀)]
  by_cases ht0 : edgeTouch d l (edgeEnum d l j₀) v
  · have hex1 : ∃ j : Fin (K_edge d l), ω s₀ j = true ∧ edgeTouch d l (edgeEnum d l j) v := ⟨j₀, hact, ht0⟩
    have hno2 : ¬ ∃ j : Fin (K_edge d l), clearSwitch ω s₀ j₀ s₀ j = true ∧
        edgeTouch d l (edgeEnum d l j) v := by
      rintro ⟨j, hwj, htj⟩
      unfold clearSwitch at hwj
      by_cases hj : j = j₀
      · subst hj; simp at hwj
      · rw [if_neg (fun h => hj h.2)] at hwj
        exact hnd s₀ j j₀ hj hwj hact v ⟨htj, ht0⟩
    rw [dif_pos hex1, dif_neg hno2]
    have hch := Classical.choose_spec hex1
    have hch_eq : Classical.choose hex1 = j₀ := by
      by_contra hne; exact hnd s₀ _ _ hne hch.1 hact v ⟨hch.2, ht0⟩
    rw [hch_eq]
  · have hiff : (∃ j : Fin (K_edge d l), ω s₀ j = true ∧ edgeTouch d l (edgeEnum d l j) v) ↔
        (∃ j : Fin (K_edge d l), clearSwitch ω s₀ j₀ s₀ j = true ∧ edgeTouch d l (edgeEnum d l j) v) := by
      constructor
      · rintro ⟨j, hwj, htj⟩
        have hne : j ≠ j₀ := fun h => ht0 (h ▸ htj)
        exact ⟨j, by unfold clearSwitch; rw [if_neg (fun h => hne h.2)]; exact hwj, htj⟩
      · rintro ⟨j, hwj, htj⟩
        unfold clearSwitch at hwj; split_ifs at hwj
        exact ⟨j, hwj, htj⟩
    by_cases hex1 : ∃ j : Fin (K_edge d l), ω s₀ j = true ∧ edgeTouch d l (edgeEnum d l j) v
    · have hex2 := hiff.mp hex1
      rw [dif_pos hex1, dif_pos hex2]
      have hch1 := Classical.choose_spec hex1
      have hch2 := Classical.choose_spec hex2
      set j₂ := Classical.choose hex2
      have hw2 : ω s₀ j₂ = true := by
        have := hch2.1; unfold clearSwitch at this; split_ifs at this
        exact this
      have hch_eq : Classical.choose hex1 = j₂ := by
        by_contra hne; exact hnd s₀ _ _ hne hch1.1 hw2 v ⟨hch1.2, hch2.2⟩
      rw [hch_eq]
      have hne2 : j₂ ≠ j₀ := fun h => ht0 (h ▸ hch2.2)
      have hnw : ¬ edgeTouch d l (edgeEnum d l j₀) (step d l (edgeEnum d l j₂) v) := by
        intro hta'
        have htj' : edgeTouch d l (edgeEnum d l j₂) (step d l (edgeEnum d l j₂) v) := by
          rcases hch2.2 with h1 | h2
          · right; rw [h1]; exact Equiv.swap_apply_left _ _
          · left; rw [h2]; exact Equiv.swap_apply_right _ _
        exact hnd s₀ j₀ j₂ hne2.symm hact hw2 _ ⟨hta', htj'⟩
      unfold edgeTouch at hnw; push Not at hnw
      exact (Equiv.swap_apply_of_ne_of_ne hnw.1 hnw.2).symm
    · rw [dif_neg hex1, dif_neg (fun h => hex1 (hiff.mpr h))]
      unfold edgeTouch at ht0; push Not at ht0
      exact (Equiv.swap_apply_of_ne_of_ne ht0.1 ht0.2).symm

/-- On `noDoubleHit`, peeling switch `(0, j₀)` from `permOf` factors `step (edgeEnum j₀)` on the left. -/
lemma permOf_peel_zero_of_noDoubleHit {d l N : ℕ} (hN : 0 < N) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) {j₀ : Fin (K_edge d l)} (hact : ω ⟨0, hN⟩ j₀ = true) :
    permOf d l N ω =
      step d l (edgeEnum d l j₀) * permOf d l N (clearSwitch ω ⟨0, hN⟩ j₀) := by
  unfold permOf
  cases N with
  | zero => omega
  | succ N' =>
    have h0 : (⟨0, hN⟩ : Fin (N' + 1)) = 0 := rfl
    rw [h0] at hact ⊢
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        slicePerm_peel_of_noDoubleHit hnd hact, mul_assoc]
    have htail : (List.map (slicePerm d l (N' + 1) ω) (List.map Fin.succ (List.finRange N'))).prod =
        (List.map (slicePerm d l (N' + 1) (clearSwitch ω 0 j₀)) (List.map Fin.succ (List.finRange N'))).prod := by
      refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
      rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
      unfold slicePerm
      refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
      have hne : k.succ ≠ (0 : Fin (N' + 1)) := Fin.succ_ne_zero k
      have hcl : clearSwitch ω 0 j₀ k.succ j = ω k.succ j := by
        unfold clearSwitch; rw [if_neg (fun h => hne h.1)]
      rw [hcl]
    rw [htail]

/-- Vertex-translation of a switch configuration by `z : X d l`. -/
noncomputable def transCfg {d l N : ℕ} (z : X d l) (ω : SwitchCfg d l N) : SwitchCfg d l N :=
  fun s j => ω s ((edgeEnum d l).symm (transEdge (-z) (edgeEnum d l j)))

lemma transEdge_edgeTouch {d l : ℕ} (z : X d l) (e : E d l) (v : X d l) :
    edgeTouch d l (transEdge z e) (v + z) ↔ edgeTouch d l e v := by
  unfold edgeTouch edgePair transEdge
  simp only
  have h1 : v + z = e.1 + z ↔ v = e.1 := add_left_inj z
  have h2 : v + z = (fun i => (e.1 + z) i + if i = e.2 then 1 else 0) ↔
      v = (fun i => e.1 i + if i = e.2 then 1 else 0) := by
    constructor
    · intro h; funext i
      have hi := congrFun h i; simp only [Pi.add_apply] at hi
      have : v i + z i = (e.1 i + if i = e.2 then 1 else 0) + z i := by rw [hi]; ring
      exact add_right_cancel this
    · intro h; funext i
      have hi := congrFun h i; simp only [Pi.add_apply]; rw [hi]; ring
  exact or_congr h1 h2

lemma transCfg_bijective {d l N : ℕ} (z : X d l) :
    Function.Bijective (transCfg (d := d) (l := l) (N := N) z) := by
  refine ⟨fun ω₁ ω₂ h => ?_, fun ω => ⟨transCfg (-z) ω, ?_⟩⟩
  · funext s j
    have h1 := congrFun (congrFun h s) ((edgeEnum d l).symm (transEdge z (edgeEnum d l j)))
    unfold transCfg at h1; rw [Equiv.apply_symm_apply] at h1
    have hinv : transEdge (-z) (transEdge z (edgeEnum d l j)) = edgeEnum d l j := by
      unfold transEdge; ext <;> simp
    rw [hinv, Equiv.symm_apply_apply] at h1; exact h1
  · funext s j; unfold transCfg; rw [Equiv.apply_symm_apply]
    have hinv : transEdge (- -z) (transEdge (-z) (edgeEnum d l j)) = edgeEnum d l j := by
      unfold transEdge; ext <;> simp
    rw [hinv, Equiv.symm_apply_apply]

lemma bernWeight_transCfg {d l N : ℕ} (z : X d l) (p : ℝ) (ω : SwitchCfg d l N) :
    bernWeight d l N p (transCfg z ω) = bernWeight d l N p ω := by
  unfold bernWeight transCfg
  apply prod_congr rfl; intro s _
  let eIdx : Fin (K_edge d l) ≃ Fin (K_edge d l) :=
    { toFun := fun j => (edgeEnum d l).symm (transEdge (-z) (edgeEnum d l j))
      invFun := fun j => (edgeEnum d l).symm (transEdge z (edgeEnum d l j))
      left_inv := fun j => by
        dsimp only; rw [Equiv.apply_symm_apply]
        have : transEdge z (transEdge (-z) (edgeEnum d l j)) = edgeEnum d l j := by
          unfold transEdge; ext <;> simp
        rw [this, Equiv.symm_apply_apply]
      right_inv := fun j => by
        dsimp only; rw [Equiv.apply_symm_apply]
        have : transEdge (-z) (transEdge z (edgeEnum d l j)) = edgeEnum d l j := by
          unfold transEdge; ext <;> simp
        rw [this, Equiv.symm_apply_apply] }
  exact Equiv.prod_comp eIdx (fun j => if ω s j then p else 1 - p)

lemma noDoubleHit_transCfg {d l N : ℕ} (z : X d l) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) : noDoubleHit d l N (transCfg z ω) := by
  intro s j₁ j₂ hne h1 h2 v ⟨ht1, ht2⟩
  let j₁' := (edgeEnum d l).symm (transEdge (-z) (edgeEnum d l j₁))
  let j₂' := (edgeEnum d l).symm (transEdge (-z) (edgeEnum d l j₂))
  have hne' : j₁' ≠ j₂' := fun h => hne (by
    have := (edgeEnum d l).symm.injective h
    exact (edgeEnum d l).injective ((transEdge_bijective (-z)).1 this))
  have ht1' : edgeTouch d l (edgeEnum d l j₁') (v + -z) := by
    dsimp only [j₁']; rw [Equiv.apply_symm_apply]; exact (transEdge_edgeTouch (-z) _ v).mpr ht1
  have ht2' : edgeTouch d l (edgeEnum d l j₂') (v + -z) := by
    dsimp only [j₂']; rw [Equiv.apply_symm_apply]; exact (transEdge_edgeTouch (-z) _ v).mpr ht2
  exact hnd s j₁' j₂' hne' h1 h2 (v + -z) ⟨ht1', ht2'⟩

lemma noDoubleHit_shiftSlices {d l N : ℕ} (hN : 0 < N) (k : ℕ) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) : noDoubleHit d l N (shiftSlices d l N hN k ω) :=
  fun s => hnd ⟨(s.val + k) % N, Nat.mod_lt _ hN⟩

lemma step_transEdge_apply {d l : ℕ} (z : X d l) (e : E d l) (v : X d l) :
    step d l (transEdge z e) (v + z) = step d l e v + z := by
  have h2 : (edgePair d l (transEdge z e)).2 = (edgePair d l e).2 + z := by
    funext i; simp [edgePair, transEdge, add_right_comm]; rfl
  have h1 : (edgePair d l (transEdge z e)).1 = (edgePair d l e).1 + z := rfl
  change Equiv.swap (edgePair d l (transEdge z e)).1 (edgePair d l (transEdge z e)).2 (v + z) =
    Equiv.swap (edgePair d l e).1 (edgePair d l e).2 v + z
  rw [h1, h2]
  by_cases hv1 : v = (edgePair d l e).1
  · subst hv1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hv2 : v = (edgePair d l e).2
    · subst hv2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hv1' : v + z ≠ (edgePair d l e).1 + z := fun h => hv1 (add_right_cancel h)
      have hv2' : v + z ≠ (edgePair d l e).2 + z := fun h => hv2 (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne hv1' hv2', Equiv.swap_apply_of_ne_of_ne hv1 hv2]

open Classical in
/-- On `noDoubleHit`, translating `ω` by `z` conjugates `slicePerm` by `Equiv.addRight z`. -/
lemma slicePerm_transCfg_of_noDoubleHit {d l N : ℕ} (z : X d l) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) (s : Fin N) :
    slicePerm d l N (transCfg z ω) s =
      Equiv.addRight z * slicePerm d l N ω s * (Equiv.addRight z)⁻¹ := by
  apply Equiv.ext; intro w
  have hinv_z : ((Equiv.addRight z)⁻¹ : Equiv.Perm (X d l)) w = w - z := by
    apply (Equiv.symm_apply_eq (Equiv.addRight z)).mpr; simp [sub_add_cancel]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv_z, Equiv.coe_addRight]
  set v := w - z
  have hw_eq : w = v + z := by simp [v, sub_add_cancel]
  rw [hw_eq, slicePerm_apply_of_noDoubleHit (noDoubleHit_transCfg z hnd),
      slicePerm_apply_of_noDoubleHit hnd]
  have hiff : (∃ j : Fin (K_edge d l), transCfg z ω s j = true ∧
        edgeTouch d l (edgeEnum d l j) (v + z)) ↔
      (∃ j' : Fin (K_edge d l), ω s j' = true ∧ edgeTouch d l (edgeEnum d l j') v) := by
    constructor
    · rintro ⟨j, hwj, htj⟩
      let j' := (edgeEnum d l).symm (transEdge (-z) (edgeEnum d l j))
      refine ⟨j', hwj, ?_⟩
      have h1 := (transEdge_edgeTouch (-z) (edgeEnum d l j) (v + z)).mpr htj
      simpa [j'] using h1
    · rintro ⟨j', hwj', htj'⟩
      let j := (edgeEnum d l).symm (transEdge z (edgeEnum d l j'))
      refine ⟨j, ?_, ?_⟩
      · unfold transCfg
        have : transEdge (-z) (edgeEnum d l j) = edgeEnum d l j' := by
          simp only [j, Equiv.apply_symm_apply]; unfold transEdge; ext <;> simp
        rw [this, Equiv.symm_apply_apply]; exact hwj'
      · simp only [j, Equiv.apply_symm_apply]
        exact (transEdge_edgeTouch z (edgeEnum d l j') v).mpr htj'
  by_cases hex1 : ∃ j : Fin (K_edge d l), transCfg z ω s j = true ∧
      edgeTouch d l (edgeEnum d l j) (v + z)
  · have hex2 := hiff.mp hex1
    rw [dif_pos hex1, dif_pos hex2]
    have hch1 := Classical.choose_spec hex1
    have hch2 := Classical.choose_spec hex2
    let j₁' := (edgeEnum d l).symm (transEdge (-z) (edgeEnum d l (Classical.choose hex1)))
    have htj1' : edgeTouch d l (edgeEnum d l j₁') v := by
      have h1 := (transEdge_edgeTouch (-z) (edgeEnum d l (Classical.choose hex1)) (v + z)).mpr hch1.2
      simpa [j₁'] using h1
    have hj_eq : j₁' = Classical.choose hex2 := by
      by_contra hne; exact hnd s _ _ hne hch1.1 hch2.1 v ⟨htj1', hch2.2⟩
    have he_eq : edgeEnum d l (Classical.choose hex1) = transEdge z (edgeEnum d l (Classical.choose hex2)) := by
      have := congrArg (edgeEnum d l) hj_eq
      simp only [j₁', Equiv.apply_symm_apply] at this
      rw [← this]; unfold transEdge; ext <;> simp
    rw [he_eq, step_transEdge_apply]
  · rw [dif_neg hex1, dif_neg (fun h => hex1 (hiff.mpr h))]

/-- On `noDoubleHit`, translating `ω` by `z` conjugates `partialSlicePerm` by `Equiv.addRight z`. -/
lemma partialSlicePerm_transCfg_of_noDoubleHit {d l N : ℕ} (z : X d l) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) (k : ℕ) :
    partialSlicePerm d l N (transCfg z ω) k =
      Equiv.addRight z * partialSlicePerm d l N ω k * (Equiv.addRight z)⁻¹ := by
  unfold partialSlicePerm
  have hgen : ∀ (L : List (Fin N)),
      (L.map (slicePerm d l N (transCfg z ω))).prod =
      Equiv.addRight z * (L.map (slicePerm d l N ω)).prod * (Equiv.addRight z)⁻¹ := by
    intro L; induction L with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
    | cons s rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, slicePerm_transCfg_of_noDoubleHit z hnd s]
      group
  exact hgen ((List.finRange N).drop (N - k))

lemma permOf_transCfg_of_noDoubleHit {d l N : ℕ} (z : X d l) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) :
    permOf d l N (transCfg z ω) =
      Equiv.addRight z * permOf d l N ω * (Equiv.addRight z)⁻¹ := by
  rw [← partialSlicePerm_full, ← partialSlicePerm_full]
  exact partialSlicePerm_transCfg_of_noDoubleHit z hnd N

lemma partialSlicePerm_succ {d l N : ℕ} (ω : SwitchCfg d l N) {k : ℕ} (hk : k < N) :
    partialSlicePerm d l N ω (k + 1) =
      slicePerm d l N ω ⟨N - 1 - k, by omega⟩ * partialSlicePerm d l N ω k := by
  unfold partialSlicePerm
  have hidx : N - (k + 1) < (List.finRange N).length := by simp; omega
  have hdrop : (List.finRange N).drop (N - (k + 1)) =
      ⟨N - 1 - k, by omega⟩ :: (List.finRange N).drop (N - k) := by
    have h1 := List.drop_eq_getElem_cons hidx
    have h2 : N - (k + 1) + 1 = N - k := by omega
    rw [h2] at h1
    simpa [List.getElem_finRange, show N - (k + 1) = N - 1 - k by omega] using h1
  rw [hdrop, List.map_cons, List.prod_cons]

end NoDoubleHitProperties

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep

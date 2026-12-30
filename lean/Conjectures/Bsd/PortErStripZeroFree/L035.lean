import Conjectures.Bsd.PortErStripZeroFree.L024
import Conjectures.Bsd.PortErStripZeroFree.L026
import Conjectures.Bsd.PortErStripZeroFree.L028
import Conjectures.Bsd.PortErStripZeroFree.L034

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Averages/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

structure IsPart (p : Nat.Primes) (U : Set L.Place) : Prop where
  measurableSet : MeasurableSet U
  exists_div : ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, order V v = U.indicator (D.ord p) v

structure IsMarks {β : Type*} (m : PrimePlace L → β) : Prop where
  finite (p) : (range fun v => m (p, v)).Finite
  isPart (p) (U : Set β) : IsPart D p {v | m (p, v) ∈ U}

structure Avg (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  nonneg (p) : 0 ≤ w p
  pos : 0 < s
  marks : IsMarks D m

variable (L) in
class Averages : Prop extends RampLaws L where
  mean_average {D : PrimeDivisors L Nat.Primes} {w s m} : Avg D w s m → (average D w s m).mean = ∫ ω, (m ω).mean ∂loads D w
  average_aut {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (τ : Aut L) : average D w s (fun ω => τ • m ω) = τ • average D w s m
  average_perm {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (g) :
    average D w s (fun ω => (m ω).map (.ofEmb (perm g))) = (average D w s m).map (.ofEmb (perm g))
  on_average {D : PrimeDivisors L Nat.Primes} {w s m S} : Avg D w s m → (∀ ω, (m ω).In (On S ·)) → (average D w s m).In (On S ·)
  average_add_apart {D : PrimeDivisors L Nat.Primes} {w s m m' S} : Avg D w s m → IsMarks D m' → (∀ ω, (m ω).In (On S ·)) →
    (∀ ω, (m' ω).In (On Sᶜ ·)) → average D w s (fun ω => m ω + m' ω) = average D w s m + average D w s m'
  d2_average_le {D : PrimeDivisors L Nat.Primes} {w s m m'} : Avg D w s m → IsMarks D m' →
    d2 (average D w s m) (average D w s m') ≤ ∫ ω, rampDist ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w
  dist_average_le {D : PrimeDivisors L Nat.Primes} {w s m m'} : Avg D w s m → IsMarks D m' →
    dist (average D w s m) (average D w s m') ≤ ∫ ω, rampDist₁ ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w
  excess_average_le {D : PrimeDivisors L Nat.Primes} {w s m m'} {c : PrimePlace L → ℝ} : Avg D w s m → IsMarks D m' → Integrable c (loads D w) →
    excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂loads D w
  convex_cost_average_le {D : PrimeDivisors L Nat.Primes} {w s m m' φ} : Avg D w s m → IsMarks D m' → IsYoung φ → w.degree ≤ 1 →
    cost φ (average D w s m) (average D w s m') ≤ ∫⁻ ω, cost φ (m ω) (m' ω) ∂loads D w
  integral_rampPairing_le {D : PrimeDivisors L Nat.Primes} {w s m} {z : L.SubspaceFlag} : Avg D w s m → z.height ≠ ∞ →
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) z ∂loads D w ≤ pair (average D w s m) z + z.height.toReal / s
  height_average_ne_top {D : PrimeDivisors L Nat.Primes} {w s m} : Avg D w s m → (average D w s m).height ≠ ∞
  integral_rampPairing_average {D : PrimeDivisors L Nat.Primes} {w s m} : Avg D w s m →
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (average D w s m) ∂loads D w = ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s
  isBundle_average {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (t) : Bdl (average D w s m t)
  integral_rampPairing_step {D : PrimeDivisors L Nat.Primes} {w s m} (h : Avg D w s m) (t) :
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind (average D w s m t)) ∂loads D w =
      (average D w s m).meanOn (average D w s m t) + ht (average D w s m t) / s
  average_congr {D : PrimeDivisors L Nat.Primes} {w w' s s' m m'} : Avg D w s m → Avg D w' s' m' →
    (∀ p, ∀ᵐ v ∂placesOver D p, (s * w p) • m (p, v) = (s' * w' p) • m' (p, v)) → s • average D w s m = s' • average D w' s' m'

export Averages (mean_average average_aut average_perm on_average average_add_apart d2_average_le dist_average_le excess_average_le
  convex_cost_average_le integral_rampPairing_le height_average_ne_top integral_rampPairing_average isBundle_average integral_rampPairing_step average_congr)

end GaussianFoundations.Motives
end
end

-- Motives/GaloisMarks/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window primesIn)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

open Classical in
def GaussianFoundations.Motives.windowLoads (ι ξ : ℝ) : Nat.Primes →₀ ℝ := .indicator (primesIn ι ξ) fun p _ => log p / p / ∑ q ∈ primesIn ι ξ, log q / q

def GaussianFoundations.PrimeDivisors.thick (D : PrimeDivisors L Nat.Primes) (h ξ : ℝ) (ω : PrimePlace L) : ℝ := h * log ω.1 * exp ξ * D.ord ω.1 ω.2

variable (L) in
structure GaussianFoundations.Motives.Marking where
  field : IntermediateField ℚ Qbar
  [numberField : NumberField field]
  [isGalois : IsGalois ℚ field]
  act : GalQ →* Aut L
  act_eq_one : ∀ σ ∈ field.fixingSubgroup, act σ = 1
  flag : L.SubspaceFlag
  neutral : flag.In (Neutral ·)
  mean_eq : flag.mean = 0

instance fgx153_1 : FoundationFieldType (@Marking.numberField) := @Marking.numberField
instance fgx153_2 : FoundationFieldType (@Marking.isGalois) := @Marking.isGalois

def GaussianFoundations.Flag.MomentLE (y : L.SubspaceFlag) (M : ℝ) : Prop := ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal M

namespace GaussianFoundations.Motives.Marking
end GaussianFoundations.Motives.Marking
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marking
variable (m : Marking L) (F : Frobenii D)

def GaussianFoundations.Motives.Marking.Good (p : Nat.Primes) : Prop := inertia p ≤ m.field.fixingSubgroup

structure GaussianFoundations.Motives.Marking.Bounded (M : ℝ) : Prop where
  genus : genus m.field ≤ M
  moment : m.flag.MomentLE M
  good (p : Nat.Primes) : M < p → m.Good p

def GaussianFoundations.Motives.Marking.avg (ι t ξ : ℝ) : L.SubspaceFlag := average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag

def GaussianFoundations.Motives.Marking.upper (ι t ξ : ℝ) (ω : PrimePlace L) (k : ℕ) : L.SubspaceFlag := m.act (F ω) ^ k • m.avg F ι t (ξ + k * log ω.1)

def GaussianFoundations.Motives.Marking.midMean (ι t h ξ P : ℝ) (z : L.SubspaceFlag) : ℝ :=
  ∫ ω, midRampPairing ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) z ∂window D 1 P

end

def GaussianFoundations.Motives.WithError (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (ε : ℝ) (Q : L.Place → ℝ → Prop) : Prop :=
  ∃ η : L.Place → ℝ, Integrable η (placesOver D p) ∧ ∫ v, η v ∂placesOver D p ≤ ε ∧ ∀ᵐ v ∂placesOver D p, Q v (η v)

class GaussianFoundations.Motives.GaloisMarks (F : Frobenii D) (ok : ℕ → Prop) : Prop where
  crossing {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t h ε : ℝ,
    0 < h → h ≤ M j → h⁻¹ ≤ M j → 0 < ε → ε⁻¹ ≤ M j →
    (∀ ξ, Far j ξ → ∃ᶠ P in atTop, ∫ ω, flagDist ω.2 (D.thick (4 * h) (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) ∂window D 1 P ≤ ε) →
    ∀ p, m.Good p ∧ ok p → ∀ ξ, Far j ξ → WithError D p (5 * ε) fun v η =>
      ∀ k, flagDist v (D.thick h (ξ - t) (p, v)) (m.avg F ι t ξ) (m.upper F ι t ξ (p, v) k) ≤ η
  thin {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∀ A : ℕ, ∃ C : ℕ, ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t ξ P : ℝ,
    Far j ξ → Far j P → ∀ h > 0, h ≤ ((j : ℝ) ^ C)⁻¹ →
      ∫ ω, flagDist ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) ∂window D 1 P ≤ ((j : ℝ) ^ A)⁻¹
  ramps {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∀ A : ℕ, ∃ C : ℕ, ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t : ℝ,
    ∀ p, m.Good p ∧ ok p → ∀ ξ, Far j ξ → WithError D p ((j : ℝ) ^ A)⁻¹ fun v η =>
      ∀ k, ∀ a > 0, a ≤ D.thick ((j : ℝ) ^ C)⁻¹ (ξ - t) (p, v) → rampDist v a (m.avg F ι t ξ) (m.upper F ι t ξ (p, v) k) ≤ η
  ramp_bound_small {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t : ℝ,
    ∀ p, m.Good p ∧ ok p → ∀ ξ, Far j ξ → WithError D p (ε j) fun v η =>
      ∀ k, ∀ a > 0, a ≤ exp (ξ / 2 - t) * D.ord p v → rampDist v a (m.avg F ι t ξ) (m.upper F ι t ξ (p, v) k) ≤ η
  alike {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t h : ℝ,
    0 < h → h ≤ M j → h⁻¹ ≤ M j → ∀ z : L.SubspaceFlag, z.In (Neutral ·) → z.mean = 0 → z.MomentLE (M j) → ∃ c, ∀ ξ P, Far j ξ → Far j P →
      ∀ A : Finset GalQ, (∀ g ∈ A, ∀ g' ∈ A, g⁻¹ * g' ∈ m.field.fixingSubgroup → g = g') →
        ∑ g ∈ A, |m.midMean F ι t h ξ P (m.act g • z) - c| ≤ ε j * m.field.fixingSubgroup.index
  alike_of_fixed {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t h : ℝ,
    0 < h → h ≤ M j → h⁻¹ ≤ M j → ∀ z : L.SubspaceFlag, z.In (Neutral ·) → z.mean = 0 → z.MomentLE (M j) →
      ∀ H : Subgroup GalQ, H.index ≠ 0 → H.index ≤ M j → (∀ g ∈ H, m.act g • z = z) →
        ∃ c, ∀ ξ P, Far j ξ → Far j P → ∀ g, |m.midMean F ι t h ξ P (m.act g • z) - c| ≤ ε j
  responds {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ C : ℕ, ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ‖m.flag‖ ≤ 1 →
    ∀ t c : ℝ, 0 < c → c⁻¹ ≤ M j → (∀ ξ, Far j ξ → 2 * c ≤ ‖m.avg F ι t ξ‖ ^ 2) → ∃ ζ ∈ Icc (ι * c / 100) (ι - ι * c / 100),
      ∃ A : Nat.Primes → Set L.Place, (∀ p, MeasurableSet (A p)) ∧ ∑' p, placesOver D p (A p) ≤ .ofReal ((j : ℝ) ^ C) ∧
        ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ (ξ : ℝ) (k : ℕ), Far j ξ → |k * log p - ξ - ζ| ≤ ι * c / 100 →
          c ≤ response v (D.thick ((j : ℝ) ^ C)⁻¹ (-t) (p, v)) ((m.act (F (p, v)) ^ k)⁻¹ • m.flag) (m.avg F ι t ξ)

end
end
end

-- Motives/Averages/Marks.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {β γ δ : Type*} {p : Nat.Primes} {w w' : Nat.Primes →₀ ℝ}

namespace IsPart
variable {U U' : Set L.Place}

theorem univ : IsPart D p univ := ⟨.univ, D.div p, D.div_nonneg p, by simp⟩
theorem empty : IsPart D p ∅ := ⟨.empty, 0, le_rfl, by simpa using order_smul (D.div_nonneg p) le_rfl⟩

theorem inter (h : IsPart D p U) (h' : IsPart D p U') : IsPart D p (U ∩ U') := by
  obtain ⟨m, V, n, e⟩ := h
  obtain ⟨m', V', n', e'⟩ := h'
  refine ⟨m.inter m', V ⊓ V', le_inf n n', ?_⟩
  filter_upwards [e, e', order_inf n n'] with v a b c
  by_cases x : v ∈ U <;> by_cases y : v ∈ U' <;> simp [a, b, c, x, y, order_nonneg]

theorem union (h : IsPart D p U) (h' : IsPart D p U') : IsPart D p (U ∪ U') := by
  obtain ⟨m, V, n, e⟩ := h
  obtain ⟨m', V', n', e'⟩ := h'
  refine ⟨m.union m', (V + V') ⊓ D.div p, le_inf (add_nonneg n n') (D.div_nonneg p), ?_⟩
  filter_upwards [e, e', order_inf (add_nonneg n n') (D.div_nonneg p), order_add n n'] with v a b c d
  by_cases x : v ∈ U <;> by_cases y : v ∈ U' <;> simp [a, b, c, d, x, y, order_nonneg]

theorem biUnion {S : Set β} (f : S.Finite) {U : β → Set L.Place} (h : ∀ b, IsPart D p (U b)) : IsPart D p (⋃ b ∈ S, U b) := by
  induction S, f using Set.Finite.induction_on with
  | empty => simpa using empty
  | insert _ _ ih => rw [biUnion_insert]; exact (h _).union ih

end IsPart

instance : IsFiniteMeasure (loads D w) := by unfold loads; infer_instance

theorem loads_eq {S : Finset Nat.Primes} (h : w.support ⊆ S) : loads D w = ∑ p ∈ S, (w p).toNNReal • (placesOver D p).map (Prod.mk p) :=
  Finset.sum_subset h (by simp +contextual)

theorem loads_add (h : ∀ p, 0 ≤ w p) (h' : ∀ p, 0 ≤ w' p) : loads D (w + w') = loads D w + loads D w' := by
  classical
  rw [loads_eq Finsupp.support_add, loads_eq (w := w) (Finset.subset_union_left (s₂ := w'.support)),
    loads_eq (w := w') (Finset.subset_union_right (s₁ := w.support))]
  simp only [Finsupp.add_apply, Real.toNNReal_add (h _) (h' _), add_smul, Finset.sum_add_distrib]

theorem ae_loads {P : PrimePlace L → Prop} : (∀ᵐ ω ∂loads D w, P ω) ↔ ∀ p, 0 < w p → ∀ᵐ v ∂placesOver D p, P (p, v) := by
  simp only [ae_iff, loads, Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero_iff, Measure.smul_apply,
    (measurableEmbedding_prodMk_left _).map_apply]
  refine forall_congr' fun p => ?_
  by_cases h : 0 < w p
  · simp [h, h.ne', h.not_ge]
  · simp [h, not_lt.1 h]

theorem integrable_loads {f : PrimePlace L → ℝ} : Integrable f (loads D w) ↔ ∀ p, 0 < w p → Integrable (fun v => f (p, v)) (placesOver D p) := by
  rw [loads, integrable_finsetSum_measure]
  refine forall_congr' fun p => ?_
  by_cases h : 0 < w p
  · rw [ENNReal.smul_def, integrable_smul_measure (by simpa using h) (by simp), (measurableEmbedding_prodMk_left _).integrable_map_iff]
    simp [h, h.ne', Function.comp_def]
  · simp [h, Real.toNNReal_of_nonpos (not_lt.1 h)]

theorem integral_loads (h : ∀ p, 0 ≤ w p) {S : Finset Nat.Primes} (l : w.support ⊆ S) {f : PrimePlace L → ℝ} (i : Integrable f (loads D w)) :
    ∫ ω, f ω ∂loads D w = ∑ p ∈ S, w p * ∫ v, f (p, v) ∂placesOver D p := by
  rw [loads_eq l] at i ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 i)]
  simp [(measurableEmbedding_prodMk_left _).integral_map, NNReal.smul_def, h]

theorem integral_loads_single {c : ℝ} (h : 0 ≤ c) (f : PrimePlace L → ℝ) : ∫ ω, f ω ∂loads D (.single p c) = c * ∫ v, f (p, v) ∂placesOver D p := by
  simp [loads_eq Finsupp.support_single_subset, (measurableEmbedding_prodMk_left _).integral_map, NNReal.smul_def, h]

theorem loads_real_univ (h : ∀ p, 0 ≤ w p) : (loads D w).real univ = w.degree := by
  simpa [Finsupp.degree_apply] using integral_loads (D := D) h le_rfl (integrable_const 1)

theorem loads_univ (h : ∀ p, 0 ≤ w p) : loads D w univ = .ofReal w.degree := by simp [← loads_real_univ (D := D) h]

theorem ae_ord_pos (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, 0 < D.ord p v :=
  (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 (.of_forall (by simp))

theorem measurable_markOrder (s) : Measurable (markOrder D w s) :=
  measurable_from_prod_countable_right fun p => (measurable_order (D.div p)).const_mul (s * w p)

theorem ae_markOrder_pos {s} (h : 0 < s) : ∀ᵐ ω ∂loads D w, 0 < markOrder D w s ω :=
  ae_loads.2 fun p k => (ae_ord_pos D p).mono fun _ => mul_pos (mul_pos h k)

namespace IsMarks
variable {m : PrimePlace L → β} {m' : PrimePlace L → γ}

theorem of_prime (f : Nat.Primes → β) : IsMarks D fun ω => f ω.1 :=
  ⟨fun p => finite_range_const (c := f p), fun p U => by by_cases h : f p ∈ U <;> simp [h, IsPart.univ, IsPart.empty]⟩

theorem const (b : β) : IsMarks D fun _ => b := of_prime fun _ => b

theorem of_frobenius (F : Frobenii D) {f : Nat.Primes → GalQ → β} (h : ∀ p, IsLocallyConstant (f p)) : IsMarks D fun ω => f ω.1 (F ω) :=
  ⟨fun p => (h p).range_finite.subset (range_comp_subset_range (fun v => F (p, v)) (f p)), fun p U =>
    ⟨measurable_prodMk_left (F.measurableSet (h p U)), F.exists_part p ⟨⟨h p Uᶜ⟩, h p U⟩⟩⟩

theorem map (h : IsMarks D m) (f : β → γ) : IsMarks D fun ω => f (m ω) :=
  ⟨fun p => range_comp' f _ ▸ (h.finite p).image f, fun p U => h.isPart p (f ⁻¹' U)⟩

theorem prod (h : IsMarks D m) (h' : IsMarks D m') : IsMarks D fun ω => (m ω, m' ω) := by
  have f (p) := (h.finite p).prod (h'.finite p)
  refine ⟨fun p => (f p).subset (range_pair_subset ..), fun p U => ?_⟩
  convert IsPart.biUnion ((f p).inter_of_left U) fun b => (h.isPart p {b.1}).inter (h'.isPart p {b.2}) using 1
  ext v; simp; grind

theorem map₂ (h : IsMarks D m) (h' : IsMarks D m') (f : β → γ → δ) : IsMarks D fun ω => f (m ω) (m' ω) := (h.prod h').map f.uncurry

theorem measurable [MeasurableSpace γ] (h : IsMarks D m) (f : β → PrimePlace L → γ) (k : ∀ b, Measurable (f b)) : Measurable fun ω => f (m ω) ω := by
  refine measurable_from_prod_countable_right fun p U u => ?_
  convert (h.finite p).measurableSet_biUnion fun b _ => (h.isPart p {b}).measurableSet.inter ((k b).comp (measurable_prodMk_left (x := p)) u)
  ext v; aesop

theorem countable (h : IsMarks D m) : (range m).Countable :=
  (countable_iUnion fun p => (h.finite p).countable).mono (by rintro _ ⟨ω, rfl⟩; exact mem_iUnion.2 ⟨ω.1, ω.2, rfl⟩)

theorem measurable_comp [MeasurableSpace γ] [MeasurableSpace δ] (h : IsMarks D m) {g : δ → PrimePlace L} (i : Measurable g) (f : β → δ → γ)
    (k : ∀ b, Measurable (f b)) : Measurable fun x => f (m (g x)) x := fun U u => by
  convert MeasurableSet.biUnion h.countable fun b _ => ((h.measurable (fun c _ => c = b) (by fun_prop)).comp i).setOf.inter (k b u)
  ext x; simp only [mem_iUnion]
  exact ⟨fun e => ⟨_, mem_range_self (g x), rfl, e⟩, fun ⟨b, _, (e : m (g x) = b), j⟩ => by subst e; exact j⟩

theorem integrable (h : IsMarks D m) (f : β → ℝ) : Integrable (fun ω => f (m ω)) (loads D w) := integrable_loads.2 fun p _ =>
  let ⟨C, b⟩ := ((h.finite p).image (‖f ·‖)).bddAbove
  .of_bound ((h.measurable (fun b _ => f b) fun _ => measurable_const).comp measurable_prodMk_left).aestronglyMeasurable C
    (.of_forall fun v => b ⟨_, ⟨v, rfl⟩, rfl⟩)

theorem integrable_of_le (h : IsMarks D m) (f : β → PrimePlace L → ℝ) (k : ∀ b, Measurable (f b)) (g : β → ℝ) (l : ∀ b ω, |f b ω| ≤ g b) :
    Integrable (fun ω => f (m ω) ω) (loads D w) := (h.integrable g).mono' (h.measurable f k).aestronglyMeasurable (.of_forall fun _ => l ..)

variable {m m' z : PrimePlace L → L.SubspaceFlag} {a : PrimePlace L → ℝ} (h : IsMarks D m) (h' : IsMarks D m')
include h h'

theorem integrable_rampPairing [RampLaws.Responses L] (k : Measurable a) : Integrable (fun ω => response ω.2 (a ω) (m ω) (m' ω)) (loads D w) :=
  (h.prod h').integrable_of_le (fun b ω => response ω.2 (a ω) b.1 b.2) (fun _ => Measurable.response measurable_snd k) _ fun _ _ => abs_rampPairing_le ..

theorem integrable_rampDist [RampLaws.Distances L] (k : Measurable a) : Integrable (fun ω => rampDist ω.2 (a ω) (m ω) (m' ω)) (loads D w) :=
  (h.prod h').integrable_of_le (fun b ω => rampDist ω.2 (a ω) b.1 b.2) (fun _ => Measurable.rampDist measurable_snd k) _ fun _ _ => (abs_of_nonneg (by simp)).trans_le (rampDist_le_l2Dist ..)

theorem integrable_rampDist₁ [RampLaws.Distances L] (k : Measurable a) : Integrable (fun ω => rampDist₁ ω.2 (a ω) (m ω) (m' ω)) (loads D w) :=
  (h.prod h').integrable_of_le (fun b ω => rampDist₁ ω.2 (a ω) b.1 b.2) (fun _ => Measurable.rampDist₁ measurable_snd k) _ fun _ _ => (abs_of_nonneg (by simp)).trans_le (rampDist₁_le_dist ..)

theorem integrable_midRampPairing [RampLaws.Midpoints L] (hz : IsMarks D z) (k : Measurable a) :
    Integrable (fun ω => midRampPairing ω.2 (a ω) (m ω) (m' ω) (z ω)) (loads D w) :=
  (h.prod (h'.prod hz)).integrable_of_le (fun b ω => midRampPairing ω.2 (a ω) b.1 b.2.1 b.2.2) (fun _ => Measurable.midRampPairing measurable_snd k) _ fun _ _ => abs_midRampPairing_le ..

end IsMarks

theorem Avg.of_marks {s m m'} (h : Avg D w s m) (k : IsMarks D m') : Avg D w s m' := ⟨h.nonneg, h.pos, k⟩
theorem Avg.map {s m} (h : Avg D w s m) (f : L.SubspaceFlag → L.SubspaceFlag) : Avg D w s fun ω => f (m ω) := h.of_marks (h.marks.map f)
theorem Avg.degree_nonneg {s m} (h : Avg D w s m) : 0 ≤ w.degree := Finset.sum_nonneg fun p _ => h.nonneg p

theorem avg_single {c s : ℝ} {m} (h : 0 ≤ c) (k : 0 < s) (i : IsMarks D m) : Avg D (.single p c) s m := ⟨Finsupp.single_nonneg.2 h, k, i⟩

end GaussianFoundations.Motives
end
end

-- Motives/Averages/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {w w' : Nat.Primes →₀ ℝ} {s s' a b C : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {y z R : L.SubspaceFlag} {S : Finset Nat.Primes} {X : L.Sub Unit}

variable (L) in
class GaussianFoundations.Motives.Averages.Quotients : Prop where
  le {D : PrimeDivisors L Nat.Primes} {w s m S} {K V : L.Sub Unit} (c : ℝ) : Avg D w s m → (∀ ω, (m ω).In (On S ·)) → On Sᶜ K → Bdl K → Bdl V →
    K ≤ V → s * (∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind V) ∂loads D w) - ht V + ht K ≤
      s * (average D w s m).meanOn V + c * (rk V - rk K) + h0 K ⊤ (-c)

theorem GaussianFoundations.Flag.excess_nonpos_iff {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {c : ℝ} :
    excess y z c ≤ 0 ↔ y ≤ z.shift c := by
  have e := (integrates_excess y z c).unique (integrates_rk_sub (y.shift (-c) ⊔ z) z) (by simp [exc])
  refine ⟨fun h t => ?_, fun h => (integrates_excess y z c).le .zero fun t => (excess_eq_zero₂.2 (by simpa using h (t + c))).le⟩
  simpa using right_eq_sup.1 (eq_of_le_of_mean_le (le_sup_right (a := y.shift (-c)) (b := z)) (by linarith)) (t - c)

variable [Averages L]

namespace GaussianFoundations.Motives.Avg
end GaussianFoundations.Motives.Avg
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Avg
variable (h : Avg D w s m)
include h

theorem GaussianFoundations.Motives.Avg.integrable (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  h.marks.integrable_rampPairing (.const z) (measurable_markOrder s)

theorem GaussianFoundations.Motives.Avg.integral_pair_le (n : z.In (Neutral ·)) : ∫ ω, pair (m ω) z ∂loads D w ≤ pair (average D w s m) z :=
  (integral_mono (h.marks.integrable (pair · z)) (h.integrable z) fun _ => pair_le_rampPairing ..).trans <| by
    simpa [height_eq_zero.2 n] using integral_rampPairing_le (z := z) h

theorem GaussianFoundations.Motives.Avg.le_pair (n : z.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, C ≤ pair (m ω) z) : w.degree * C ≤ pair (average D w s m) z := by
  simpa [loads_real_univ h.nonneg] using (integral_mono_ae (integrable_const C) (h.marks.integrable (pair · z)) l).trans (h.integral_pair_le n)

theorem GaussianFoundations.Motives.Avg.integral_ind_le (b : Bdl X) : ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind X) ∂loads D w ≤ (average D w s m).meanOn X + ht X / s := by
  simpa [eht_eq_ofReal_of_finiteHeight b, ht_nonneg b] using integral_rampPairing_le (z := ind X) h

theorem GaussianFoundations.Motives.Avg.energy_add_le : ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s ≤ (∫ ω, ‖m ω‖ ∂loads D w) * ‖average D w s m‖ := by
  rw [← integral_rampPairing_average h, ← integral_mul_const]
  exact integral_mono (h.integrable _) ((h.marks.integrable (‖·‖)).mul_const _) fun _ => le_of_abs_le (abs_rampPairing_le ..)

theorem GaussianFoundations.Motives.Avg.norm_le : ‖average D w s m‖ ≤ ∫ ω, ‖m ω‖ ∂loads D w := by
  have : 0 ≤ ∫ ω, ‖m ω‖ ∂loads D w := integral_nonneg fun _ => Flag.norm_nonneg _
  nlinarith [h.energy_add_le, div_nonneg (average D w s m).height.toReal_nonneg h.pos.le]

theorem GaussianFoundations.Motives.Avg.height_le : (average D w s m).height ≤ .ofReal (s * (∫ ω, ‖m ω‖ ∂loads D w) ^ 2 / 4) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (height_average_ne_top h) (by have := h.pos; positivity), mul_div_assoc, ← div_le_iff₀' h.pos]
  linarith [h.energy_add_le, sq_nonneg (2 * ‖average D w s m‖ - ∫ ω, ‖m ω‖ ∂loads D w)]

omit [Averages L] in
theorem GaussianFoundations.Motives.Avg.integral_le {f : PrimePlace L → ℝ} (n : ∀ ω, 0 ≤ f ω) (l : ∀ᵐ ω ∂loads D w, f ω ≤ C) : ∫ ω, f ω ∂loads D w ≤ w.degree * C := by
  simpa [loads_real_univ h.nonneg] using integral_mono_of_nonneg (.of_forall n) (integrable_const C) l

theorem GaussianFoundations.Motives.Avg.height_le_scale (e : w.degree ≤ 1) (l : ∀ᵐ ω ∂loads D w, ‖m ω‖ ≤ 1) : (average D w s m).height ≤ .ofReal s := by
  have := pow_le_one₀ (n := 2) (integral_nonneg fun ω => (m ω).norm_nonneg) ((h.integral_le (by simp) l).trans (by simpa))
  exact h.height_le.trans (ENNReal.ofReal_le_ofReal (by nlinarith [h.pos]))

theorem GaussianFoundations.Motives.Avg.ht_step_le (t) : ht (average D w s m t) ≤ 2 * s * ∫ ω, ‖m ω‖ ∂loads D w := by
  have r : ‖ind (average D w s m t)‖ ≤ 1 := by simpa using rk_le_top (average D w s m t)
  have a := integral_mono (h.integrable (ind (average D w s m t))) (h.marks.integrable (‖·‖)) fun _ =>
    (le_of_abs_le (abs_rampPairing_le ..)).trans (mul_le_of_le_one_right (by simp) r)
  have b := neg_le_of_abs_le ((abs_pair_le (average D w s m) _).trans (mul_le_of_le_one_right (by simp) r))
  rw [integral_rampPairing_step h] at a
  rw [pair_ind] at b
  rw [mul_right_comm, ← div_le_iff₀ h.pos]; linarith [h.norm_le]

theorem GaussianFoundations.Motives.Avg.d2_le (k : IsMarks D m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w :=
  (d2_average_le h k).trans (integral_mono_of_nonneg (.of_forall (by simp)) ((h.marks.map₂ k d2).integrable id) (.of_forall fun _ => rampDist_le_l2Dist ..))

theorem GaussianFoundations.Motives.Avg.d2_le_of_le (k : IsMarks D m') (l : ∀ᵐ ω ∂loads D w, d2 (m ω) (m' ω) ≤ C) : d2 (average D w s m) (average D w s m') ≤ w.degree * C :=
  (h.d2_le k).trans (h.integral_le (by simp) l)

theorem GaussianFoundations.Motives.Avg.congr (k : IsMarks D m') (e : ∀ᵐ ω ∂loads D w, m ω = m' ω) : average D w s m = average D w s m' :=
  d2_eq_zero.1 (le_antisymm (by simpa using h.d2_le_of_le (C := 0) k (e.mono fun _ e => by simp [e])) (by simp))

theorem GaussianFoundations.Motives.Avg.unit_loads (l : w.support ⊆ S) : Avg D (.indicator S fun _ _ => 1) 1 (fun ω => (s * w ω.1) • m ω) ∧
    s • average D w s m = average D (.indicator S fun _ _ => 1) 1 fun ω => (s * w ω.1) • m ω := by
  classical
  have k : Avg D (.indicator S fun _ _ => 1) 1 (fun ω => (s * w ω.1) • m ω) :=
    ⟨fun p => by by_cases m : p ∈ S <;> simp [m], one_pos, (IsMarks.of_prime (s * w ·)).map₂ h.marks _⟩
  refine ⟨k, (average_congr h k fun p => .of_forall fun v => ?_).trans (Flag.one_smul _)⟩
  by_cases m : p ∈ S
  · simp [m]
  · simp [m, Finsupp.notMem_support_iff.1 fun k => m (l k)]

omit h [Averages L] in
theorem GaussianFoundations.Motives.Avg.integral_unit {f : PrimePlace L → ℝ} (i : IsMarks D f) : ∫ ω, f ω ∂loads D (.indicator S fun _ _ => 1) = ∑ p ∈ S, ∫ v, f (p, v) ∂placesOver D p := by
  classical
  rw [integral_loads (fun p => by by_cases m : p ∈ S <;> simp [m]) (Finsupp.support_indicator_subset ..) (f := f) (i.integrable id)]
  exact Finset.sum_congr rfl fun p m => by simp [m]

theorem GaussianFoundations.Motives.Avg.d2_smul_le_sum (k : Avg D w' s' m') (l : w.support ⊆ S) (l' : w'.support ⊆ S) : d2 (s • average D w s m) (s' • average D w' s' m') ≤
    ∑ p ∈ S, ∫ v, d2 ((s * w p) • m (p, v)) ((s' * w' p) • m' (p, v)) ∂placesOver D p := by
  obtain ⟨a, e⟩ := h.unit_loads l
  obtain ⟨b, f⟩ := k.unit_loads l'
  rw [e, f]; exact (a.d2_le b.marks).trans_eq (integral_unit (a.marks.map₂ b.marks d2))

theorem GaussianFoundations.Motives.Avg.le_shift (k : IsMarks D m') {c : PrimePlace L → ℝ} (i : Integrable c (loads D w)) (l : ∀ᵐ ω ∂loads D w, m ω ≤ (m' ω).shift (c ω)) :
    average D w s m ≤ (average D w s m').shift (∫ ω, c ω ∂loads D w) :=
  excess_nonpos_iff.1 ((excess_average_le h k i).trans (integral_nonpos_of_ae (l.mono fun _ => excess_nonpos_iff.2)))

theorem GaussianFoundations.Motives.Avg.smul_le_shift (k : Avg D w' s' m') (l : w.support ⊆ S) (l' : w'.support ⊆ S) {c : Nat.Primes → ℝ}
    (e : ∀ p ∈ S, ∀ᵐ v ∂placesOver D p, (s * w p) • m (p, v) ≤ ((s' * w' p) • m' (p, v)).shift (c p)) :
    s • average D w s m ≤ (s' • average D w' s' m').shift (∑ p ∈ S, c p) := by
  obtain ⟨a, g⟩ := h.unit_loads l
  obtain ⟨b, f⟩ := k.unit_loads l'
  simpa [g, f, integral_unit (IsMarks.of_prime c)] using a.le_shift b.marks ((IsMarks.of_prime c).integrable id)
    (ae_loads.2 fun p n => e p (Finsupp.support_indicator_subset _ _ (Finsupp.mem_support_iff.2 n.ne')))

theorem GaussianFoundations.Motives.Avg.energy_rise (k : IsMarks D m') : 2 * ((∫ ω, response ω.2 (markOrder D w s ω) (m' ω) (average D w s m) ∂loads D w) -
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (average D w s m) ∂loads D w) + d2 (average D w s m') (average D w s m) ^ 2 ≤
      ‖average D w s m'‖ ^ 2 - ‖average D w s m‖ ^ 2 := by
  linarith [integral_rampPairing_average h, integral_rampPairing_le (h.of_marks k) (height_average_ne_top h), d2_sq (average D w s m') (average D w s m)]

theorem GaussianFoundations.Motives.Avg.const_neutral (n : y.In (Neutral ·)) : average D w s (fun _ => y) = w.degree • y := by
  have k := h.of_marks (.const y)
  have a := k.le_pair n (.of_forall fun _ => (pair_self y).ge)
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) (k.norm_le.trans (h.integral_le (by simp) (.of_forall fun _ => le_rfl))) 2
  refine eq_of_le_pair ?_
  rw [pair_smul_right _ _ h.degree_nonneg, Flag.norm_smul _ h.degree_nonneg]; nlinarith [h.degree_nonneg]

theorem GaussianFoundations.Motives.Avg.const_const (c : ℝ) : average D w s (fun _ => const c) = const (w.degree * c) := by
  rw [h.const_neutral ((isLat_class Neutral).const c), smul_eq _ h.degree_nonneg, const_comp]

theorem GaussianFoundations.Motives.Avg.zero : average D w s (fun _ => 0) = 0 := by simpa using h.const_const 0

theorem GaussianFoundations.Motives.Avg.average_lawSupportedIn (l : ∀ᵐ ω ∂loads D w, (m ω).LawSupportedIn (Icc a b)) : (average D w s m).LawSupportedIn (Icc (w.degree * a) (w.degree * b)) := by
  have e (y : L.SubspaceFlag) (a b) : y.LawSupportedIn (Icc a b) ↔ const a ≤ y ∧ y ≤ const b := by
    simp only [lawSupportedIn_Icc_iff, Flag.le_def, const_apply]
    refine and_congr ⟨fun h t => ?_, fun h => by simpa using h a⟩ (forall_congr' fun t => by split_ifs with k <;> simp [← not_le, k])
    split_ifs with k; exacts [h ▸ y.step_le k, bot_le]
  simp only [e, ← h.const_const] at l ⊢
  exact ⟨by simpa using (h.of_marks (.const (const a))).le_shift h.marks (integrable_const 0) (l.mono fun _ l => by simpa using l.1),
    by simpa using h.le_shift (.const (const b)) (integrable_const 0) (l.mono fun _ l => by simpa using l.2)⟩

theorem GaussianFoundations.Motives.Avg.lintegral_le {φ} (c : IsYoung φ) (e : w.degree ≤ 1) {B} (l : ∀ᵐ ω ∂loads D w, ∫⁻ x, .ofReal (φ x) ∂(m ω).law ≤ B) :
    ∫⁻ x, .ofReal (φ x) ∂(average D w s m).law ≤ B := by
  have := convex_cost_average_le h (.const 0) c e
  simp only [h.zero, cost_differenceMean_zero _ c.continuous.measurable] at this
  refine (this.trans (lintegral_mono_ae l)).trans ?_
  rw [lintegral_const, loads_univ h.nonneg]; exact mul_le_of_le_one_right' (by simpa)

theorem GaussianFoundations.Motives.Avg.d2_const_le (e : w.degree = 1) (f : y.height ≠ ∞) : d2 (average D w s fun _ => y) y ≤ √(2 * y.height.toReal / s) := by
  have k := h.of_marks (.const y)
  have a := integral_rampPairing_le k f
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) k.norm_le 2
  simp only [response_self_eq_norm_sq, integral_const, loads_real_univ h.nonneg, e, one_smul] at a b
  exact Real.le_sqrt_of_sq_le (by rw [d2_sq, mul_div_assoc]; linarith)

theorem GaussianFoundations.Motives.Avg.d2_le_integral (e : w.degree = 1) (f : y.height ≠ ∞) (g : z.height ≠ ∞) :
    d2 y z ≤ (∫ ω, rampDist ω.2 (markOrder D w s ω) y z ∂loads D w) + √(2 * y.height.toReal / s) + √(2 * z.height.toReal / s) := by
  linarith [h.d2_const_le e f, h.d2_const_le e g, d2_average_le (h.of_marks (.const y)) (.const z), d2_comm y (average D w s fun _ => y),
    d2_triangle y (average D w s fun _ => y) z, d2_triangle (average D w s fun _ => y) (average D w s fun _ => z) z]

theorem GaussianFoundations.Motives.Avg.integral_le_pair (e : w.degree = 1) (f : y.height ≠ ∞) (g : z.height ≠ ∞) :
    ∫ ω, response ω.2 (markOrder D w s ω) y z ∂loads D w ≤ pair y z + ‖z‖ * √(2 * y.height.toReal / s) + z.height.toReal / s := by
  linarith [mul_le_mul_of_nonneg_right (h.d2_const_le e f) z.norm_nonneg, integral_rampPairing_le (h.of_marks (.const y)) g,
    le_of_abs_le (abs_pair_sub_le (average D w s fun _ => y) y z)]

theorem GaussianFoundations.Motives.Avg.integral_neutral_le (n : y.In (Neutral ·)) (g : z.height ≠ ∞) :
    ∫ ω, response ω.2 (markOrder D w s ω) y z ∂loads D w ≤ w.degree * pair y z + z.height.toReal / s := by
  simpa only [h.const_neutral n, pair_smul_left _ _ h.degree_nonneg] using integral_rampPairing_le (h.of_marks (.const y)) g

theorem GaussianFoundations.Motives.Avg.d2_add_smul_le (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) {c : PrimePlace L → ℝ} (i : IsMarks D c) (p : ∀ ω, 0 ≤ c ω)
    {ε : ℝ} (e : ∫ ω, c ω ∂loads D w = ε) :
    d2 (average D w s fun ω => m ω + c ω • R) (average D w s m + ε • R) ≤ √(2 * ε * pair (average D w s m) R) := by
  have k := h.marks.map₂ i fun y c => y + c • R
  have q : 0 ≤ ε := e ▸ integral_nonneg p
  have a := pow_le_pow_left₀ (d2_nonneg ..) ((h.of_marks k).d2_le h.marks) 2
  have b := (integral_mono_ae (i.integrable (· * ‖R‖ ^ 2)) (k.integrable (pair · R)) (l.mono fun ω l => le_trans
    (by rw [pair_smul_left _ _ (p ω), pair_self]; linarith) (le_pair_add_left (m ω) (c ω • R) R))).trans ((h.of_marks k).integral_pair_le n)
  simp only [d2_add_self, Flag.norm_smul _ (p _), integral_mul_const, e] at a b
  refine Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans ?_)
  rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; nlinarith

theorem GaussianFoundations.Motives.Avg.d2_add_le (e : w.degree = 1) (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) :
    d2 (average D w s fun ω => m ω + R) (average D w s m + R) ≤ √(2 * pair (average D w s m) R) := by
  simpa using h.d2_add_smul_le n l (.const 1) (by simp) (ε := 1) (by simp [loads_real_univ h.nonneg, e])

theorem GaussianFoundations.Motives.Avg.unmarked_le_load (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) (u : w p = 0) {Δ ε : ℝ} (d : 0 < Δ) (e : 0 < ε) :
    ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      pair (average D w s m) R + √(2 * ε * pair (average D w s m) R) / ε * ‖average D w s m‖ + ε * s / Δ / 2 * ‖R‖ ^ 2 := by
  classical
  have o := Finsupp.single_nonneg (i := p).2 e.le
  have k : Avg D (w + .single p ε) s fun ω => if ω.1 = p then 0 else m ω :=
    ⟨fun q => add_nonneg (h.nonneg q) (o q), h.pos, (IsMarks.of_prime id).map₂ h.marks fun q y => if q = p then 0 else y⟩
  have same : average D (w + .single p ε) s (fun ω => if ω.1 = p then 0 else m ω) = average D w s m := by
    have := congrArg (s⁻¹ • ·) (average_congr k h fun q => .of_forall fun v => by by_cases x : q = p <;> simp [x, u])
    simpa [Flag.smul_smul _ (inv_nonneg.2 h.pos.le) h.pos.le, h.pos.ne'] using this
  have split {f g : PrimePlace L → ℝ} (i : Integrable f (loads D (w + .single p ε))) (x : ∀ ω, ω.1 ≠ p → f ω = g ω) :
      ∫ ω, f ω ∂loads D (w + .single p ε) = ∫ ω, g ω ∂loads D w + ε * ∫ v, f (p, v) ∂placesOver D p := by
    rw [loads_add h.nonneg o] at i ⊢
    rw [integral_add_measure i.left_of_add_measure i.right_of_add_measure, integral_loads_single e.le,
      integral_congr_ae (ae_loads.2 fun q n => .of_forall fun v => x _ fun (y : q = p) => n.ne' (y ▸ u))]
  have i : IsMarks D fun ω => if ω.1 = p then (1 : ℝ) else 0 := .of_prime fun q => if q = p then 1 else 0
  have a := k.d2_add_smul_le n (ae_loads.2 fun q n => by
    by_cases x : q = p
    · simp [x]
    · simpa [x] using ae_loads.1 l q (by simpa [x] using n)) i (fun _ => by positivity) (ε := ε)
    (by simpa using split (g := 0) (i.integrable id) (by simp))
  have k' := k.of_marks (k.marks.map₂ i fun y c => y + c • R)
  have b := integral_rampPairing_le k' (height_average_ne_top h)
  rw [split (g := fun ω => response ω.2 (markOrder D w s ω) (m ω) (average D w s m)) (k'.integrable _) (fun ω x => by simp [markOrder, x]),
    integral_rampPairing_average h] at b
  rw [same] at a
  generalize average D (w + .single p ε) s _ = Y' at a b
  generalize average D w s m = Y at a b ⊢
  have c := (le_of_abs_le (abs_pair_sub_le Y' (Y + ε • R) Y)).trans (mul_le_mul_of_nonneg_right a Y.norm_nonneg)
  rw [pair_add_self, pair_smul_right _ _ e.le] at c
  have j (c : ℝ) (y z : L.SubspaceFlag) : Integrable (fun v => response v (c * D.ord p v) y z) (placesOver D p) :=
    .of_bound (measurable_id.response ((measurable_order _).const_mul c)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)
  have x := integral_mono_ae (j Δ Y R) ((j (s * ε) R Y).add (integrable_const (ε * s / Δ / 2 * ‖R‖ ^ 2))) <| (ae_ord_pos D p).mono fun v q =>
    (rampPairing_exchange v Y R (mul_pos d q) (div_pos (mul_pos e h.pos) d)).trans_eq (by simp only [Pi.add_apply]; congr 2; field_simp)
  rw [integral_add' (j ..) (integrable_const _), integral_const] at x
  simp only [markOrder, Finsupp.add_apply, u, Finsupp.single_eq_same, zero_add, ite_true, Flag.one_smul] at b
  refine x.trans (add_le_add (le_of_mul_le_mul_left ?_ e) (by simp))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ e.ne']; linarith

theorem GaussianFoundations.Motives.Avg.unmarked_le (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) (u : w p = 0) {Δ η : ℝ} (d : 0 < Δ)
    (e : pair (average D w s m) R ≤ η) : ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by
  have c : Continuous fun η => η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by fun_prop
  refine ge_of_tendsto (c.continuousWithinAt (s := Ioi η)) (eventually_nhdsWithin_of_forall fun t (k : η < t) => ?_)
  have q : 0 < t := by linarith [h.le_pair n l]
  have e := e.trans k.le
  refine (h.unmarked_le_load n l u d (Real.sqrt_pos.2 q)).trans (add_le_add (add_le_add e (mul_le_mul_of_nonneg_right ?_ (by simp))) ?_)
  · rw [div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt q.le, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_pos.2 q]
  · have : 0 ≤ √t * ‖R‖ ^ 2 * (s / Δ) := by have := h.pos; positivity
    exact le_of_eq_of_le (by ring) (half_le_self this)

end

variable (D p) {Δ : ℝ} (d : 0 < Δ) (f : y.height ≠ ∞) (g : z.height ≠ ∞)
include d f g

theorem GaussianFoundations.Motives.d2_le_integral_rampDist :
    d2 y z ≤ (∫ v, rampDist v (Δ * D.ord p v) y z ∂placesOver D p) + √(2 * y.height.toReal / Δ) + √(2 * z.height.toReal / Δ) := by
  simpa only [integral_loads_single zero_le_one, markOrder, Finsupp.single_eq_same, mul_one, one_mul] using
    (avg_single (D := D) (p := p) zero_le_one d (.const y)).d2_le_integral (by simp) f g

theorem GaussianFoundations.Motives.integral_rampPairing_le_pair :
    ∫ v, response v (Δ * D.ord p v) y z ∂placesOver D p ≤ pair y z + ‖z‖ * √(2 * y.height.toReal / Δ) + z.height.toReal / Δ := by
  simpa only [integral_loads_single zero_le_one, markOrder, Finsupp.single_eq_same, mul_one, one_mul] using
    (avg_single (D := D) (p := p) zero_le_one d (.const y)).integral_le_pair (by simp) f g

end
end
end

-- Motives/GaloisMarks/LipschitzAverages.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
variable {ι ℓ ℓ' P ξ ξ' M : ℝ} {p : Nat.Primes}

namespace GaussianFoundations.Motives.Marks
end GaussianFoundations.Motives.Marks
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks

def GaussianFoundations.Motives.Marks.weights (ℓ P : ℝ) : Nat.Primes →₀ ℝ := .indicator (primesIn ℓ P) fun p _ => log p / p

theorem GaussianFoundations.Motives.Marks.weights_apply : weights ℓ P p = if P ≤ log p ∧ log p < P + ℓ then log p / p else 0 := by classical simp [weights, Finsupp.indicator_apply]
theorem GaussianFoundations.Motives.Marks.weights_nonneg (ℓ P p) : 0 ≤ weights ℓ P p := by rw [weights_apply]; split_ifs; exacts [(weight_pos p).le, le_rfl]
theorem GaussianFoundations.Motives.Marks.support_weights : (weights ℓ P).support = primesIn ℓ P := by ext p; simp [weights_apply, (weight_pos p).ne']
theorem GaussianFoundations.Motives.Marks.weights_of_mem (h : p ∈ primesIn ℓ P) : weights ℓ P p = log p / p := Finsupp.indicator_of_mem h _

theorem GaussianFoundations.Motives.Marks.degree_weights : (weights ℓ P).degree = ∑ p ∈ primesIn ℓ P, log p / p :=
  Finset.sum_congr support_weights fun _ => weights_of_mem

theorem GaussianFoundations.Motives.Marks.weights_add (h : 0 ≤ ℓ) (h' : 0 ≤ ℓ') (P) : weights (ℓ + ℓ') P = weights ℓ P + weights ℓ' (P + ℓ) := by
  ext p; simp only [Finsupp.add_apply, weights_apply]; grind

theorem GaussianFoundations.Motives.Marks.degree_eq {u : Nat.Primes →₀ ℝ} {S} (h : u.support ⊆ S) : u.degree = ∑ p ∈ S, u p := Finset.sum_subset h (by simp)
theorem GaussianFoundations.Motives.Marks.degree_nonneg {u : Nat.Primes →₀ ℝ} (h : ∀ p, 0 ≤ u p) : 0 ≤ u.degree := Finset.sum_nonneg fun p _ => h p

@[simp] theorem GaussianFoundations.Motives.Marks.degree_smul (c : ℝ) (u : Nat.Primes →₀ ℝ) : (c • u).degree = c * u.degree := by
  rw [degree_eq Finsupp.support_smul, degree_eq le_rfl, Finset.mul_sum]; rfl

theorem GaussianFoundations.Motives.Marks.abs_weights_sub (h : ξ ≤ ξ') (ℓ p) : |weights ℓ ξ p - weights ℓ ξ' p| ≤ weights (ξ' - ξ) ξ p + weights (ξ' - ξ) (ξ + ℓ) p := by
  have := weight_pos p; simp only [weights_apply]; grind

def GaussianFoundations.Motives.Marks.Weighs (M : ℝ) : Prop := ∀ ⦃ℓ P ξ⦄, 0 ≤ ℓ → ξ ≤ P → |(weights ℓ P).degree - ℓ| ≤ M * exp (-ξ / 4)

theorem GaussianFoundations.Motives.Marks.Weighs.mono {N} (h : Weighs M) (l : M ≤ N) : Weighs N := fun _ _ _ a b => (h a b).trans (by gcongr)

theorem GaussianFoundations.Motives.Marks.exists_weighs [PrimeWeights] : ∃ M > 0, Weighs M :=
  PrimeWeights.sum_primesIn.imp fun _ ⟨c, h⟩ => ⟨c, fun ℓ P _ a b => degree_weights ▸ (h ℓ a P).trans (by gcongr)⟩

end
open Marks

theorem GaussianFoundations.Motives.windowLoads_eq : windowLoads ι ξ = (weights ι ξ).degree⁻¹ • weights ι ξ := by
  classical
  ext p; rw [degree_weights]; simp [windowLoads, weights, Finsupp.indicator_apply, div_eq_inv_mul _ (Finset.sum ..)]

theorem GaussianFoundations.Motives.windowLoads_apply : windowLoads ι ξ p = if ξ ≤ log p ∧ log p < ξ + ι then log p / p / ∑ q ∈ primesIn ι ξ, log q / q else 0 := by
  classical simp [windowLoads, Finsupp.indicator_apply]

theorem GaussianFoundations.Motives.windowLoads_nonneg (ι ξ p) : 0 ≤ windowLoads ι ξ p := by
  rw [windowLoads_eq]; exact mul_nonneg (inv_nonneg.2 (degree_nonneg (weights_nonneg _ _))) (weights_nonneg ..)

theorem GaussianFoundations.Motives.support_windowLoads : (windowLoads ι ξ).support = primesIn ι ξ :=
  (Finsupp.support_indicator_subset ..).antisymm fun p h => by
    rw [Finsupp.mem_support_iff, Finsupp.indicator_of_mem h]
    exact (div_pos (weight_pos p) (Finset.sum_pos (fun q _ => weight_pos q) ⟨p, h⟩)).ne'

theorem GaussianFoundations.Motives.degree_windowLoads_le (ι ξ) : (windowLoads ι ξ).degree ≤ 1 := by rw [windowLoads_eq, degree_smul]; exact inv_mul_le_one

theorem GaussianFoundations.Motives.degree_windowLoads (h : (primesIn ι ξ).Nonempty) : (windowLoads ι ξ).degree = 1 := by
  rw [windowLoads_eq, degree_smul, degree_weights]; exact inv_mul_cancel₀ (Finset.sum_pos (fun q _ => weight_pos q) h).ne'

theorem GaussianFoundations.Motives.eventually_degree_windowLoads [PrimeWeights] (h : 0 < ι) : ∀ᶠ ξ in atTop, (windowLoads ι ξ).degree = 1 :=
  ((PrimeWeights.tendsto_sum h.le).eventually_ne h.ne').mono fun _ n => degree_windowLoads (Finset.nonempty_of_sum_ne_zero n)

theorem Filter.Eventually.far {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ j in atTop, ∀ ξ, Far j ξ → Q ξ :=
  ((tendsto_pow_atTop four_ne_zero).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_forall_ge_atTop.2 h)

theorem GaussianFoundations.Motives.Marks.Weighs.near (h : Weighs M) (i : 0 < ι) (l : ξ ≤ ξ') : ∃ u : Nat.Primes →₀ ℝ,
    u.degree ≤ M * exp (-ξ / 4) / ι ∧ ∀ p, |windowLoads ι ξ' p - ι⁻¹ * weights ι ξ' p| ≤ u p := by
  refine ⟨|(weights ι ξ').degree⁻¹ - ι⁻¹| • weights ι ξ', ?_, fun p => by simp [windowLoads_eq, ← sub_mul, abs_of_nonneg (weights_nonneg ..)]⟩
  grw [← h i.le l, degree_smul]
  obtain e | e := (degree_nonneg (weights_nonneg ι ξ')).eq_or_lt
  · rw [← e, mul_zero]; positivity
  · rw [inv_sub_inv e.ne' i.ne', abs_div, abs_of_pos (mul_pos e i), abs_sub_comm]; field_simp; rfl

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m : PrimePlace L → L.SubspaceFlag} {u w w' : Nat.Primes →₀ ℝ} {s s' b : ℝ}

theorem GaussianFoundations.Motives.avg_windowLoads (h : IsMarks D m) (ι ξ x) : Avg D (windowLoads ι ξ) (exp x) m := ⟨windowLoads_nonneg _ _, exp_pos _, h⟩

theorem GaussianFoundations.Motives.Marks.smul_le_shift {y : L.SubspaceFlag} (h : y.LawSupportedIn (Icc (-b) b)) {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (l : |c - d| ≤ e) :
    c • y ≤ (d • y).shift (e * b) := by
  rw [← excess_nonpos_iff, excess, smul_eq _ hc, smul_eq _ hd, integral_joint_comp_self _ _ _ fun p => max (p.1 - p.2 - e * b) 0]
  refine integral_nonpos_of_ae (Eventually.mono h fun x hx => max_le ?_ le_rfl)
  rw [← sub_mul, Pi.zero_apply, sub_nonpos]; exact (le_abs_self _).trans (abs_mul _ x ▸ mul_le_mul l (abs_le.2 hx) (abs_nonneg _) ((abs_nonneg _).trans l))

variable [Averages L]

theorem GaussianFoundations.Motives.Avg.d2_loads (h : Avg D w s m) (k : Avg D w' s' m) (p : 0 ≤ b) (n : ∀ ω, ‖m ω‖ ≤ b) (l : ∀ p, |w p - w' p| ≤ u p) :
    d2 (average D w s m) (average D w' s' m) ≤ (u.degree + 2 * (|s - s'| / s) * w'.degree) * b := by
  classical
  set S := w.support ∪ w'.support ∪ u.support
  have sub : w.support ⊆ S ∧ w'.support ⊆ S ∧ u.support ⊆ S := by grind
  have hs := h.pos
  have a := (h.d2_smul_le_sum k sub.1 sub.2.1).trans <| Finset.sum_le_sum (g := fun p => (s * u p + |s - s'| * w' p) * b) fun q _ => by
    refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (integrable_const ((s * u q + |s - s'| * w' q) * b))
      (.of_forall fun v => ?_)).trans (by simp)
    dsimp only
    grw [d2_smul_smul _ (mul_nonneg hs.le (h.nonneg q)) (mul_nonneg k.pos.le (k.nonneg q)), n, abs_sub_le _ (s * w' q), ← mul_sub, ← sub_mul,
      abs_mul, abs_mul, l, abs_of_pos hs, abs_of_nonneg (k.nonneg q)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← degree_eq sub.2.2, ← degree_eq sub.2.1] at a
  refine le_of_mul_le_mul_left ?_ hs
  grw [← d2_smul _ _ hs.le, d2_triangle _ (s' • average D w' s' m), a, d2_smul_smul _ k.pos.le hs.le, k.norm_le,
    k.integral_le (fun ω => (m ω).norm_nonneg) (.of_forall n), abs_sub_comm s']
  apply le_of_eq; field_simp; ring

theorem GaussianFoundations.Motives.Avg.shift_loads (h : Avg D w s m) (k : Avg D w' s' m) (n : ∀ ω, (m ω).LawSupportedIn (Icc (-b) b)) (l : ∀ p, |w p - w' p| ≤ u p) (τ) :
    average D w s m τ ≤ average D w' s' m (τ - (u.degree + 2 * (|s - s'| / s) * w'.degree) * b) := by
  classical
  set S := w.support ∪ w'.support ∪ u.support
  have sub : w.support ⊆ S ∧ w'.support ⊆ S ∧ u.support ⊆ S := by grind
  have hs := h.pos
  have a := h.smul_le_shift k sub.1 sub.2.1 (c := fun p => (s * u p + |s - s'| * w' p) * b) fun q _ => .of_forall fun v =>
    Marks.smul_le_shift (n _) (mul_nonneg hs.le (h.nonneg q)) (mul_nonneg k.pos.le (k.nonneg q)) <| by
      grw [abs_sub_le _ (s * w' q), ← mul_sub, ← sub_mul, abs_mul, abs_mul, l, abs_of_pos hs, abs_of_nonneg (k.nonneg q)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← degree_eq sub.2.2, ← degree_eq sub.2.1] at a
  have c := Marks.smul_le_shift (mul_neg w'.degree b ▸ k.average_lawSupportedIn (.of_forall n)) k.pos.le hs.le (abs_sub_comm ..).le
  have := (le_def.1 a (s * τ)).trans ((shift_apply ..).trans_le (le_def.1 c _))
  rw [shift_apply, Flag.smul_apply _ hs, Flag.smul_apply _ hs] at this
  convert this using 2 <;> field_simp; ring

theorem GaussianFoundations.Motives.lipschitz_windowLoads [PrimeWeights] (i : ι ∈ Ioc 0 (1 / 2)) : ∃ C, ∀ (m : PrimePlace L → L.SubspaceFlag) (b t ξ ξ' : ℝ), IsMarks D m → 0 ≤ b →
    (∀ ω, ‖m ω‖ ≤ b) → ξ ≤ ξ' → d2 (average D (windowLoads ι ξ') (exp (ξ' - t)) m) (average D (windowLoads ι ξ) (exp (ξ - t)) m) ≤
      (3 / ι * (ξ' - ξ) + C * exp (-ξ / 4)) * b := by
  obtain ⟨M, -, h⟩ := exists_weighs
  refine ⟨4 * M / ι, fun m b t ξ ξ' k p n l => ?_⟩
  obtain ⟨u, a, hu⟩ := h.near i.1 l
  obtain ⟨u', a', hu'⟩ := h.near i.1 (le_refl ξ)
  obtain ⟨i, j⟩ := i
  have d := sub_nonneg.2 l
  refine ((avg_windowLoads k ι ξ' _).d2_loads (avg_windowLoads k ι ξ _) p n
    (u := u + u' + ι⁻¹ • (weights (ξ' - ξ) ξ + weights (ξ' - ξ) (ξ + ι))) fun q => ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left (abs_weights_sub l ι q) (abs_nonneg ι⁻¹)
    rw [← abs_mul, abs_of_pos (inv_pos.2 i), mul_sub] at this
    have x := hu q; have y := hu' q
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, abs_le] at *; constructor <;> linarith
  · have e : |exp (ξ' - t) - exp (ξ - t)| / exp (ξ' - t) ≤ ξ' - ξ := by
      rw [abs_of_nonneg (by simpa), sub_div, ← exp_sub, ← exp_sub, sub_self, exp_zero]; linarith [add_one_le_exp (ξ - t - (ξ' - t))]
    have x := (abs_le.1 (h d (le_refl ξ))).2; have y := (abs_le.1 (h d (le_add_of_nonneg_right (a := ξ) i.le))).2
    simp only [map_add, degree_smul]
    grw [degree_windowLoads_le, e, a, a']; gcongr ?_ * b; field_simp; rw [neg_div] at x y; nlinarith

end
end
end

-- Motives/FlagCodes/HighProbability.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Arms
end GaussianFoundations.Motives.Arms
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window most primesIn window_apply weight_pos most_iff)
variable {I J α : Type*} [MeasurableSpace α] {l l' : Filter I} {μ : I → Measure α} {Q : I × α → Prop}

def GaussianFoundations.Motives.Arms.probably (l : Filter I) (μ : I → Measure α) : Filter (I × α) :=
  .comk (fun S => Tendsto (fun i => μ i {v | (i, v) ∈ S}) l (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun _ h _ s => tendsto_nhds_bot_mono' h fun _ => measure_mono fun _ m => s m)
    fun _ h _ k => tendsto_nhds_bot_mono' ((h.add k).trans_eq (by simp)) fun i => measure_union_le (μ := μ i) (Prod.mk i ⁻¹' _) (Prod.mk i ⁻¹' _)

theorem GaussianFoundations.Motives.Arms.probably_iff : (∀ᶠ x in probably l μ, Q x) ↔ ∀ c > 0, ∀ᶠ i in l, μ i {v | ¬Q (i, v)} ≤ .ofReal c := by
  refine ENNReal.tendsto_nhds_zero.trans ⟨fun h c p => h _ (by simpa), fun h c p => ?_⟩
  obtain ⟨d, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  exact (h d (by simpa using p)).mono fun _ h => h.trans l.le

theorem GaussianFoundations.Motives.Arms.probably_mono (h : l ≤ l') : probably l μ ≤ probably l' μ := fun _ m => Tendsto.mono_left m h

theorem GaussianFoundations.Motives.Arms.probably_of_ae (h : ∀ᶠ i in l, ∀ᵐ v ∂μ i, Q (i, v)) : ∀ᶠ x in probably l μ, Q x :=
  probably_iff.2 fun _ _ => h.mono fun _ h => (ae_iff.1 h).trans_le zero_le

theorem GaussianFoundations.Motives.Arms.probably_of {P : I → Prop} (h : ∀ᶠ i in l, P i) : ∀ᶠ x in probably l μ, P x.1 := probably_of_ae (h.mono fun _ h => .of_forall fun _ => h)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {ε c : ℝ}

theorem GaussianFoundations.Motives.Arms.markov {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} {P : α → Prop} (i : Integrable f ν) (e : 0 < ε) (l : ∫ v, f v ∂ν ≤ ε * c)
    (h : ∀ᵐ v ∂ν, 0 ≤ f v ∧ (f v < ε → P v)) : ν {v | ¬P v} ≤ .ofReal c := by
  refine (measure_mono_ae (t := {v | ε ≤ f v}) (h.mono fun v h n => not_lt.1 (mt h.2 n))).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (h.mono fun _ => And.left) i ε).trans l) e)

theorem GaussianFoundations.Motives.WithError.fails {Q : L.Place → ℝ → Prop} {P : L.Place → Prop} (h : WithError D p (ε * c) Q) (e : 0 < ε)
    (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → 0 ≤ η ∧ (η < ε → P v)) : placesOver D p {v | ¬P v} ≤ .ofReal c :=
  let ⟨_, i, l, h⟩ := h; markov i e l ((h.and k).mono fun _ h => h.2 _ h.1)

variable (D) in
def GaussianFoundations.Motives.Arms.mostPrimes : Filter Nat.Primes := (most D).map Prod.fst

theorem GaussianFoundations.Motives.Arms.most_of_cofinite {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ x in most D, Q x.1 :=
  Integers.most_le_likely (Integers.likely_of_ae (h.mono fun _ h => .of_forall fun _ => h))

theorem GaussianFoundations.Motives.Arms.mostPrimes_le : mostPrimes D ≤ cofinite := fun s => most_of_cofinite (Q := (· ∈ s))

theorem GaussianFoundations.Motives.Arms.most_of_probably [l.NeBot] {Q : PrimePlace L → Prop} (h : ∀ᶠ x in probably (l.curry (mostPrimes D)) (placesOver D ·.2), Q (x.1.2, x.2)) :
    ∀ᶠ ω in most D, Q ω := most_iff.1 fun ι => ENNReal.tendsto_nhds_zero.2 fun ε e => by
  obtain ⟨c, small, p⟩ := ((ENNReal.Tendsto.const_mul (a := .ofReal (Real.log 4 * Real.exp ι)) (ENNReal.tendsto_ofReal
    (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Ioi 0) tendsto_id)) (by simp)).eventually_le_const (u := ε / 2) (by simpa using e.ne')
    |>.and self_mem_nhdsWithin).exists
  obtain ⟨i, h⟩ := (eventually_curry_iff.1 (probably_iff.1 h c p)).exists
  let S : Set (PrimePlace L) := {ω | ¬placesOver D ω.1 {v | ¬Q (ω.1, v)} ≤ .ofReal c}
  have t : Tendsto (fun P => window D ι P S) atTop (𝓝 0) := most_iff.2 (eventually_map.1 h) ι
  filter_upwards [t.eventually_le_const (ENNReal.half_pos e.ne')] with P h
  rw [id] at small
  grw [measure_le_inter_add_sdiff _ _ S, inter_subset_right, h, Integers.window_le (c := .ofReal c), small, ENNReal.add_halves]
  intro q _
  by_cases k : placesOver D q {v | ¬Q (q, v)} ≤ .ofReal c
  · exact (measure_mono fun _ => And.left).trans k
  · apply le_trans _ (show 0 ≤ ENNReal.ofReal c from zero_le)
    apply le_of_eq
    apply measure_mono_null _ (measure_empty (μ := placesOver D q))
    intro i m
    exact m.2 k

end
end
end

-- Motives/GaloisMarks/Strips.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]

section
variable {Z : Flow} {φ ψ : Z → ℝ} {U : Set Z} {h a b : ℝ}

theorem mem_of_constIndicatorProfile_pos {z} (p : 0 < constIndicatorProfile h U z) : z ∈ U := mem_of_indicator_ne_zero p.ne'
theorem slab_apply_of_mem {z} (p : z ∈ U) : constIndicatorProfile h U z = h := indicator_of_mem p _
theorem constIndicatorProfile_le (p : 0 ≤ h) (z) : constIndicatorProfile h U z ≤ h := indicator_le_self' (fun _ _ => p) z

theorem isOpenProfile_constIndicatorProfile_Ioo (p : 0 ≤ h) (o : IsOpen U) (l : U ⊆ Z.pos ⁻¹' Ioo a b) : IsOpenProfile (constIndicatorProfile h U) :=
  ⟨indicator_nonneg fun _ _ => p, o.lowerSemicontinuous_indicator p, ⟨h, forall_mem_range.2 (constIndicatorProfile_le p)⟩,
    .intro (Z.isCompact_setOf_pos_mem_Icc a b) fun _ n => indicator_of_notMem (fun m => n (Ioo_subset_Icc_self (l m))) _⟩

theorem mass_constIndicatorProfile (o : IsOpen U) : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ o.measurableSet

theorem inf_eq_zero (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (d : ∀ z, 0 < φ z → 0 < ψ z → False) : φ ⊓ ψ = 0 :=
  le_antisymm (fun z => not_lt.1 fun h => (lt_inf_iff.1 h).elim (d z)) (le_inf o.nonneg o'.nonneg)

theorem mass_sup (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (d : ∀ z, 0 < φ z → 0 < ψ z → False) : mass (φ ⊔ ψ) = mass φ + mass ψ := by
  simpa [inf_eq_zero o o' d] using Rules.mass_sup_add_inf o.profile o'.profile

section
variable {I : Type*} {s : Finset I} {α : I → Z → ℝ} (C : Curve D Z) {w : ℕ} (o : ∀ i, IsOpenProfile (α i))

theorem exists_of_sum_pos {z} (p : 0 < (∑ i ∈ s, α i) z) : ∃ i ∈ s, 0 < α i z := Finset.exists_lt_of_sum_lt (by simpa using p)

include o

theorem isOpenProfile_sum (s : Finset I) : IsOpenProfile (∑ i ∈ s, α i) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => o i

theorem mass_sum (s : Finset I) : mass (∑ i ∈ s, α i) = ∑ i ∈ s, mass (α i) := by
  induction s using Finset.cons_induction <;> simp [Rules.mass_add (o _).profile (isOpenProfile_sum o _).profile, *]

theorem map_sum_eq_inf {β : Type*} [SemilatticeInf β] [OrderTop β] (f : (Z → ℝ) → β) (d : ∀ {i j z}, 0 < α i z → 0 < α j z → i = j)
    (m : ∑ i ∈ s, mass (α i) < w) (u : ∀ i ∈ s, ∀ z, 0 < α i z → z ∈ U) (zero : (0 : ℝ) < w → f 0 = ⊤)
    (two : ∀ φ ψ, IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → φ ⊓ ψ = 0 → (∀ z, 0 < (φ ⊔ ψ) z → z ∈ U) → f (φ ⊔ ψ) = f φ ⊓ f ψ) :
    f (∑ i ∈ s, α i) = s.inf fun i => f (α i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero m
  | cons i s n ih =>
    have z := inf_eq_zero (o i) (isOpenProfile_sum o s) fun z a b => let ⟨j, k, b⟩ := exists_of_sum_pos b; n (d a b ▸ k)
    have e : ∑ j ∈ s.cons i n, α j = α i ⊔ ∑ j ∈ s, α j := by rw [Finset.sum_cons, ← inf_add_sup, z, zero_add]
    rw [e, two _ _ (o i) (isOpenProfile_sum o s) (by rwa [← e, mass_sum o]) z
      (e ▸ fun z p => let ⟨j, k, b⟩ := exists_of_sum_pos p; u j k z b), ih _ fun j k => u j (by simp [k]), Finset.inf_cons]
    rw [Finset.sum_cons] at m; linarith [Rules.mass_nonneg (o i).profile]

theorem K_sum (d : ∀ {i j z}, 0 < α i z → 0 < α j z → i = j) (m : ∑ i ∈ s, mass (α i) < w) : C.K w (∑ i ∈ s, α i) = s.inf fun i => C.K w (α i) :=
  map_sum_eq_inf (U := univ) o (C.K w) d m (by simp) (fun p => eq_of_le_of_rk_le le_top (by simp [C.rk_K .zero (Rules.mass_zero.trans_lt p)]))
    fun _ _ a b c _ _ => C.K_sup a b c

end

theorem K_anti (C : Curve D Z) {w : ℕ} (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (l : φ ≤ ψ) (m : mass ψ < w) : C.K w ψ ≤ C.K w φ := by
  rw [← sup_eq_right.2 l] at m ⊢; exact (C.K_sup o o' m).trans_le inf_le_left

end

theorem exp_le_two {x : ℝ} (h : x ≤ 1 / 2) : exp x ≤ 2 := (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])

variable (D G) in
structure Strips where
  Z : Flow
  C : Curve D Z
  col : Z →* G
  locallyConstant : IsLocallyConstant col
  surjective : Function.Surjective col
  equiv : Z.ker ≃ G
  col_eq (z) : col z = equiv ⟨Z.phase z, Z.pos_phase z⟩
  F : PrimePlace L → G
  marks : IsMarks D F
  col_frob {p} : p ∈ C.good → ∀ᵐ v ∂placesOver D p, col (C.frob (p, v)) = F (p, v)
  t : ℝ
  Γ : ℝ
  Γ_nonneg : 0 ≤ Γ
  energy_le (ξ g) {ℓ h : ℝ} : ℓ ∈ Ioc 0 (1 / 2) → 0 < h →
    let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ col z = g}
    C.energy ψ ≤ .ofReal (Γ * h / ℓ * comass ψ)

structure Fits (w : ℕ) (ℓ h : ℝ) : Prop where
  pos : 0 < ℓ
  le : ℓ ≤ 1 / 2
  thick : 0 < h
  thin : h ≤ w

theorem Fits.width {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : (0 : ℝ) < w := f.thick.trans_le f.thin
theorem Fits.lt {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : h * ℓ < w := by nlinarith [f.le, f.thick, f.thin]

variable (G) in
def co (w : ℕ) (ℓ h : ℝ) : ℝ := h * ℓ / Fintype.card G / w

theorem Fits.co_pos {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : 0 < co G w ℓ h := by have := f.width; obtain ⟨⟩ := f; unfold co; positivity

namespace Strips
variable (A : Strips D G) {w : ℕ} {ξ ξ' ℓ ℓ' h h' : ℝ} {g : G}

def strip (ξ ℓ h : ℝ) (g : G) : A.Z → ℝ := constIndicatorProfile h {z | A.Z.pos z ∈ Ioo (ξ - A.t) (ξ - A.t + ℓ) ∧ A.col z = g}

omit [Fintype G] in
theorem stripOf_eq (ξ ℓ h g) : stripOf h (ξ - A.t) ℓ g = A.strip ξ ℓ h (A.equiv g) := by
  simp only [stripOf, strip, A.col_eq, A.equiv.apply_eq_iff_eq, Subtype.ext_iff]

def K (w : ℕ) (ξ ℓ h : ℝ) (g : G) : L.Sub Unit := A.C.K w (A.strip ξ ℓ h g)

omit [Fintype G] in
@[simp] theorem col_real (x) : A.col (A.Z.real x) = 1 := by
  simpa using (A.locallyConstant.comp_continuous A.Z.continuous_real).apply_eq_of_preconnectedSpace x 0

omit [Fintype G] in
theorem isOpen (a b g) : IsOpen {z | A.Z.pos z ∈ Ioo a b ∧ A.col z = g} := (isOpen_Ioo.preimage A.Z.continuous_pos).inter (A.locallyConstant {g})

theorem volume_eq (ξ g) (p : 0 ≤ ℓ) : volume.real {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = ℓ / Fintype.card G := by
  have e (g) : volume {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = volume {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = 1} := by
    obtain ⟨u, rfl⟩ := A.surjective g
    rw [← measure_preimage_mul volume (A.Z.real (-A.Z.pos u) * u)]; simp
  have := measure_iUnion (μ := volume) (f := fun g => {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g})
    (fun a b n => disjoint_left.2 fun z h k => n (h.2 ▸ k.2)) fun g => (A.isOpen ..).measurableSet
  rw [show ⋃ g, {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = A.Z.pos ⁻¹' Ioo ξ (ξ + ℓ) by ext; simp,
    A.Z.volume_preimage_pos measurableSet_Ioo] at this
  simp only [Measure.real, e] at this ⊢
  rw [eq_div_iff (by simp)]; simpa [p, mul_comm] using congr(($this).toReal).symm

omit [Fintype G] in
theorem isOpenProfile (ξ ℓ g) (p : 0 ≤ h) : IsOpenProfile (A.strip ξ ℓ h g) := isOpenProfile_constIndicatorProfile_Ioo p (A.isOpen ..) fun _ h => h.1

theorem mass_eq (ξ h g) (p : 0 ≤ ℓ) : mass (A.strip ξ ℓ h g) = h * ℓ / Fintype.card G := by
  rw [strip, mass_constIndicatorProfile (A.isOpen ..), A.volume_eq _ _ p]; ring

theorem sum_mass (ξ h) (p : 0 ≤ ℓ) : ∑ g, mass (A.strip ξ ℓ h g) = h * ℓ := by simp [A.mass_eq _ _ _ p]; field_simp

theorem comass_le (ξ g) (f : Fits w ℓ h) : comass (A.strip ξ ℓ h g) ∈ Icc 0 (2 * exp (ξ - A.t) * (h * ℓ / Fintype.card G)) := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  have n z := mul_nonneg (A.Z.exp_pos z).le (o.nonneg z)
  rw [← A.mass_eq ξ h g f.pos.le, mass, ← integral_const_mul]
  refine ⟨integral_nonneg n, integral_mono_of_nonneg (.of_forall n) (o.profile.integrable.const_mul _) (.of_forall fun z => ?_)⟩
  obtain e | e := (o.nonneg z).eq_or_lt
  · simp [← e]
  · refine mul_le_mul_of_nonneg_right ((exp_le_exp.2 (mem_of_constIndicatorProfile_pos e).1.2.le).trans ?_) e.le
    grw [exp_add, exp_le_two f.le, mul_comm]

theorem mass_lt (ξ g) (f : Fits w ℓ h) : mass (A.strip ξ ℓ h g) < w :=
  A.mass_eq ξ h g f.pos.le ▸ (div_le_self (mul_pos f.thick f.pos).le (by simp [Nat.one_le_iff_ne_zero])).trans_lt f.lt

omit [Fintype G] in
theorem energy_ne_top (ξ g) (f : Fits w ℓ h) : A.C.energy (A.strip ξ ℓ h g) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (A.energy_le _ g ⟨f.pos, f.le⟩ f.thick)

theorem toReal_energy_le (ξ g) (f : Fits w ℓ h) :
    (A.C.energy (A.strip ξ ℓ h g)).toReal ≤ A.Γ * h / ℓ * (2 * exp (ξ - A.t) * (h * ℓ / Fintype.card G)) := by
  have := f.pos; have := f.thick; have := A.Γ_nonneg
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((A.energy_le _ g ⟨f.pos, f.le⟩ f.thick).trans ?_)
  gcongr; exact (A.comass_le ξ g f).2

theorem rk_K (ξ g) (f : Fits w ℓ h) : rk (A.K w ξ ℓ h g) = 1 - co G w ℓ h := by
  rw [K, A.C.rk_K (A.isOpenProfile _ _ _ f.thick.le) (A.mass_lt _ _ f), A.mass_eq _ _ _ f.pos.le, co]

theorem bundle_strip_kernel (ξ g) (f : Fits w ℓ h) : Bdl (A.K w ξ ℓ h g) :=
  (A.C.bdl_K (A.isOpenProfile _ _ _ f.thick.le) (A.mass_lt _ _ f)).2 (A.energy_ne_top _ _ f)

omit [Fintype G] in
theorem on_K (w ξ ℓ h g) : On A.C.sites (A.K w ξ ℓ h g) := A.C.on_K ..

theorem ht_K (ξ g) (f : Fits w ℓ h) : ht (A.K w ξ ℓ h g) ≤ 2 * (w + A.Γ * h / ℓ) * exp (ξ - A.t) * co G w ℓ h := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  have := f.width; have := f.pos
  obtain ⟨a, b⟩ := A.comass_le ξ g f
  refine le_of_mul_le_mul_left ?_ f.width
  grw [K, A.C.ht_K o (A.mass_lt _ _ f) (A.energy_ne_top _ _ f), A.toReal_energy_le ξ g f, ← show 0 ≤ mass _ from integral_nonneg o.nonneg, sub_zero, b]
  unfold co; apply le_of_eq; field_simp

theorem K_le (ξ g) (f : Fits w ℓ h) (p : 0 ≤ h') (l : h' ≤ h) (a : ξ ≤ ξ') (b : ξ' + ℓ' ≤ ξ + ℓ) : A.K w ξ ℓ h g ≤ A.K w ξ' ℓ' h' g := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  refine K_anti _ (A.isOpenProfile _ _ _ p) o (indicator_le' (fun z hz => ?_) fun z _ => o.nonneg z) (A.mass_lt _ _ f)
  exact l.trans (slab_apply_of_mem (by exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)).ge

def Crosses (ω : PrimePlace L) : Prop := ∀ ⦃w ξ ℓ h ξ' ℓ' h' d⦄ (g), Fits w ℓ h → 0 ≤ h' → 0 < d → h' + d ≤ h → ξ + log ω.1 ≤ ξ' →
  ξ' + ℓ' ≤ ξ + log ω.1 + ℓ → ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ ℓ h g) (A.K w ξ' ℓ' h' (g * A.F ω))

theorem crosses {p} (hp : p ∈ A.C.good) : ∀ᵐ v ∂placesOver D p, A.Crosses (p, v) := by
  filter_upwards [A.C.crossing p hp, A.col_frob hp] with v hv e w ξ ℓ h ξ' ℓ' h' d g f n hd l a b
  have := prime_pos p
  rw [show D.thick d (ξ - A.t) (p, v) = d * exp (ξ - A.t + log p) * log p / p * D.ord p v by
    rw [PrimeDivisors.thick, exp_add, exp_log this]; field_simp]
  refine hv w _ _ (A.isOpenProfile ξ ℓ g f.thick.le) (A.isOpenProfile _ _ _ n) ⟨ξ' - A.t, fun z hz => ?_⟩ (A.mass_lt _ _ f) _ (by positivity) fun z hz => ?_
  · exact ⟨(mem_of_constIndicatorProfile_pos hz).1.1.le, by linarith [(mem_of_constIndicatorProfile_pos hz).1.2, f.le]⟩
  · obtain ⟨⟨x, y⟩, c⟩ := mem_of_constIndicatorProfile_pos hz
    refine le_trans (add_le_add (constIndicatorProfile_le n z) ?_) (l.trans (slab_apply_of_mem ?_).ge)
    · rw [div_le_iff₀ (A.Z.exp_pos z), Flow.exp]; gcongr; linarith
    · simp [c, e, A.C.pos_frob]; constructor <;> linarith

structure IsOrbit (p : Nat.Primes) (w : ℕ) (T : ℝ → L.Sub Unit) : Prop where
  anti : Antitone T
  neutral (a) : Neutral (T a)
  on (a) : On A.C.sites (T a)
  rk_eq : ∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w
  vanishes : ∀ᵐ v ∂placesOver D p, ∀ {a ℓ h : ℝ} (ξ g), Fits w ℓ h → h * log p < a → a ≤ w →
    ReductionLE v ((a - h * log p) * exp (ξ - A.t) * D.ord p v) (T a) (A.K w ξ ℓ h g)

theorem exists_orbit {p} (hp : p ∈ A.C.good) (n : 0 < w) : ∃ T, A.IsOrbit p w T := by
  have := Finite.of_equiv _ A.equiv.symm
  obtain ⟨T, a, b, c, d⟩ := A.C.chain p hp w n
  refine ⟨T, a, fun a => (b a).1, fun a => (b a).2, c, d.mono fun v k a ℓ h ξ g f x y => ?_⟩
  simpa [stripOf_eq, K] using k a h (ξ - A.t) ℓ (A.equiv.symm g) f.thick ⟨f.pos, f.le⟩ ⟨x, y⟩

theorem apart {p} (hp : p ∈ A.C.good) (f : Fits w ℓ h) {n : ℕ} (l : n * ℓ ≤ log p) (m : h * log p < w) (ξ) : ∀ᵐ v ∂placesOver D p,
    rk ((Finset.range n ×ˢ .univ).inf fun i => Places.val v (A.K w (ξ + i.1 * ℓ) ℓ h i.2)) ≤ 1 - n * (h * ℓ) / w := by
  have := Finite.of_equiv _ A.equiv.symm
  refine (A.C.apart p hp).mono fun v k => (rk_mono fun x m => Lin.Sub.mem_inter.2 fun i => ?_).trans_eq (k w n h (ξ - A.t) ℓ f.thick ⟨f.pos, f.le⟩ l m)
  rw [sub_add_eq_add_sub, stripOf_eq]
  exact Finset.inf_le (f := fun i : ℕ × G => Places.val v (A.K w (ξ + i.1 * ℓ) ℓ h i.2)) (b := (i.1.1, A.equiv i.2)) (by simp) m

end Strips
end GaussianFoundations.Motives.Marks
end
end

-- SlidingFunctions/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Matrix Polynomial
open Integers (PrimePlace placesOver HoldsForMostPlaces)
variable {ℓ : ℕ} [Fact ℓ.Prime]

def Tame (j : ℝ) (H : Subgroup GalQ) : Prop := ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E), IsGalois ℚ E ∧ E.fixingSubgroup = H ∧
  genus E ≤ j ∧ ∀ p : Nat.Primes, j < p → inertia p ≤ H

variable (ℓ) in
structure Coefs where
  s : ℕ
  act : GalQ →ₜ* Matrix (Fin s) (Fin s) ℤ_[ℓ]
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ ∈ inertia p, act σ = 1
  f : Fin s → ℤ_[ℓ]
  span_f : Submodule.span ℤ_[ℓ] (range fun σ => act σ *ᵥ f) = ⊤
  t : ℕ
  type : Fin (t + 1) → Fin s → ℤ_[ℓ]
  independent : LinearIndependent ℤ_[ℓ] type
  faithful (x) : (∀ σ, type 0 ᵥ* act σ ⬝ᵥ x = 0) → x = 0

namespace Coefs
variable (M : Coefs ℓ)

abbrev TypeIndex := Fin (M.t + 1)

def form (i : M.TypeIndex) (σ : GalQ) : Fin M.s → ℤ_[ℓ] := M.type i ᵥ* M.act σ

def IsModuleOfSystem {k : IntermediateField ℚ Qbar} [NumberField k] (S : GaloisData k ℓ) : Prop := ∀ σ, ((M.form 0 σ ⬝ᵥ M.f : ℤ_[ℓ]) : ℚ_[ℓ]) = S.f σ

def level (n : ℕ) : Subgroup GalQ := ((PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp M.act.toMonoidHom).ker

structure Good (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  unramified : ∀ σ ∈ inertia p, M.act σ = 1

open Classical in
def int (x : Fin M.s → ℤ_[ℓ]) (i : M.TypeIndex) (σ : GalQ) : ℤ := if h : ∃ a : ℤ, M.form i σ ⬝ᵥ x = a then h.choose else 0

def Small (x : Fin M.s → ℤ_[ℓ]) (σ : GalQ) (B : ℝ) : Prop := ∀ i, M.form i σ ⬝ᵥ x = M.int x i σ ∧ |(M.int x i σ : ℝ)| ≤ B

def IsIntegral (x : Fin M.s → ℤ_[ℓ]) : Prop := ∃ C : ℕ, ∀ p σ, M.Good p → IsFrobenius p σ → M.Small x σ (p ^ C)

structure Integral : Prop where
  trace : M.IsIntegral M.f
  poly : ∃ C : ℕ, ∀ p, M.Good p → ∃ Q : ℤ[X], Q.natDegree ≤ C ∧ (∀ i, |Q.coeff i| ≤ p ^ C) ∧ ¬(ℓ : ℤ) ∣ Q.coeff 0 ∧
    ∀ σ, IsFrobenius p σ → aeval (M.act σ) Q = 0

structure Pure (r : ℕ) (β : ℝ) (Q : ℕ → ℤ[X]) : Prop where
  monic {p} : M.Good p → (Q p).Monic
  natDegree {p} : M.Good p → (Q p).natDegree = r
  not_dvd {p} : M.Good p → ¬(ℓ : ℤ) ∣ (Q p).coeff 0
  norm_root {p} : M.Good p → ∀ z ∈ (Q p).aroots ℂ, ‖z‖ = (p : ℝ) ^ β
  kills {p σ} : M.Good p → IsFrobenius p σ → aeval (M.act σ) (Q p) = 0

end Coefs

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {R : Digits L ℓ} {M : Coefs ℓ} {Z : Flow}

structure IsPairing (C : ℝ) (Λ : L.SubspaceFlag → ℝ) : Prop where
  zero : Λ 0 = 0
  lipschitz {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → Λ y - Λ z ≤ C * d2 y z
  le_add {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → Λ y + Λ z ≤ Λ (y + z)

structure IsMarking (B ξ : ℝ) (m : Z → L.SubspaceFlag) : Prop where
  measurable : StronglyMeasurable fun ζ => Sq.mk (m ζ)
  neutral (ζ) : (m ζ).In (Neutral ·)
  mean_eq (ζ) : (m ζ).mean = 0
  moment (ζ) : (m ζ).MomentLE B
  support {ζ} : m ζ ≠ 0 → |Z.pos ζ| ≤ ξ

variable (M Z) in
structure Style where
  strength : Z → ℝ
  type : Z → M.TypeIndex
  shift : Z → Controls ℓ → UnitAddCircle
  narrow : IsNarrow strength shift
  measurable_type : Measurable type

namespace Style
variable (A : Style M Z)

structure Fits (B : ℝ) (n : ℕ) : Prop where
  le (ζ) : A.strength ζ ≤ B
  near {ζ} : A.strength ζ ≠ 0 → |Z.pos ζ| ≤ (n : ℝ) ^ (1 / 20 : ℝ)
  few : ∃ I : Finset ℝ, I.card ≤ B ∧ ∀ ζ, A.strength ζ ≠ 0 → ∃ ξ ∈ I, ζ ∈ unitBand Z ξ

def marks (c : Lead R) (N n : ℕ) (γ : Z → GalQ) (ζ : Z) : L.SubspaceFlag := A.strength ζ • c.mark N n (M.form (A.type ζ) (γ ζ)) (A.shift ζ)

structure Shifted (A' : Style M Z) (δ : M.TypeIndex → Z → Controls ℓ → ℝ) : Prop where
  strength : A'.strength = A.strength
  type : A'.type = A.type
  shift (ζ x) : A'.shift ζ x = A.shift ζ x + ↑(δ (A.type ζ) ζ x)

end Style

def High (n : ℕ) (ξ : ℝ) : Prop := (n : ℝ) ^ (1 / 4 : ℝ) ≤ ξ

variable (D) in
def weights : Measure (PrimePlace L) := .sum fun p : Nat.Primes => ENNReal.ofReal (Real.log p / p) • (placesOver D p).map (Prod.mk p)

variable (D Z) in
structure Tower extends Frobenius D Z where
  isPart (p) {U} : MeasurableSet U → IsPart D p {v | θ (p, v) ∈ U}
  equidistributed : Equidistributed D θ
  inertia : Nat.Primes → Subgroup Z
  normal (p) : (inertia p).Normal
  pos_inertia (p) : ∀ u ∈ inertia p, Z.pos u = 0
  galois_inertia (p : Nat.Primes) : ∀ u ∈ inertia p, galois u ∈ Motives.inertia p
  eventually_good {n : ℕ} (π : Z →ₜ* Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ p in cofinite, ∀ u ∈ inertia p, π u = 1
  cls : Nat.Primes → Z
  pos_cls (p) : Z.pos (cls p) = Real.log p
  law (p) {U} : MeasurableSet U → (∀ z ∈ U, ∀ u ∈ inertia p, z * u ∈ U) →
    placesOver D p {v | θ (p, v) ∈ U} = volume {g ∈ unitBand Z 0 | g * cls p * g⁻¹ ∈ U}
  isClosed_inertia (p) : IsClosed (inertia p : Set Z)

namespace Tower
variable (T : Tower D Z) (c : Lead R)

abbrev narrow (N n : ℕ) (A : Style M Z) (t : ℝ) (z : Z) : L.SubspaceFlag := T.avg (A.marks c N n T.galois) t z

def load (A : Style M Z) (z : Z) : ℝ := ∫ ω, A.strength (T.θ ω * z⁻¹) ∂weights D

abbrev coh (N : ℕ) (A : Style M Z) : ℝ := T.coherence c (fun ζ => M.form (A.type ζ) (T.galois ζ)) N A.strength A.shift

structure Slide (M : Coefs ℓ) (φ : M.TypeIndex → Z → ℝ) : Prop where
  measurable (i) : Measurable (φ i)
  bounded (i) : IsLocallyBounded (φ i)
  coh_eq {N} {A A' : Style M Z} {u : Controls ℓ → ℝ} : 0 < N → Finitary u → A.Shifted A' (fun i ζ x => u x * φ i ζ) → T.coh c N A' = T.coh c N A

def MostlyIntegral (M : Coefs ℓ) : Prop := ∃ C : ℕ, HoldsForMostPlaces D fun ω => M.Small M.f (T.galois (T.θ ω)) (ω.1 ^ C)

structure HasMean (ξ : ℕ → ℝ) (ψ : ℕ → Z → ℝ) (φ : Z → ℝ) : Prop where
  recedes : Tendsto ξ atTop atTop
  measurable (i) : Measurable (ψ i)
  uniform (B) : ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ i (T.θ ω)| ≤ C
  measurable_mean : Measurable φ
  bounded : IsLocallyBounded φ
  tendsto (g : Z → ℝ) : Continuous g → HasCompactSupport g →
    Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, φ ζ * g ζ))

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/Values/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

def Tower.Steady (U : Set Z) (H : Subgroup GalQ) (δ : ℝ) (m : Z → L.SubspaceFlag) : Prop :=
  ∃ e : Z → ℝ, Integrable e ∧ ∫ ζ, e ζ ≤ δ ∧ ∀ ζ, ∀ u ∈ U, T.galois u ∈ H → d2 (m (ζ * u)) (m ζ) ≤ e ζ

structure Tower.Fine (j : ℕ) (H : Subgroup GalQ) (m : Z → L.SubspaceFlag) : Prop extends IsMarking j (log j) m where
  tame : Tame j H
  steady : T.Steady {u | |Z.pos u| ≤ exp (-j)} H (exp (-√j)) m

class Values : Prop where
  norm : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε j
  limit {B ξ₀ m} : IsMarking B ξ₀ m → ∃ a, ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε
  responses {B ξ₀ m} {y : L.SubspaceFlag} {h : ℝ} : IsMarking B ξ₀ m → (∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) → y.In (Neutral ·) → 0 < h →
    ∃ r : C(Z, ℝ), ∀ C, Tendsto (fun z => ∫ ω in {ω | |log ω.1 - Z.pos z| ≤ C},
      |response ω.2 (D.thick h (Z.pos z - log ω.1) ω) y (T.avg m 0 z) - r (T.θ ω * z⁻¹)| ∂weights D) (comap Z.pos atTop) (𝓝 0)
  crossing : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∀ ε ≥ (j : ℝ)⁻¹, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, ∫ z in unitBand Z ξ',
      ∫ ω, flagDist ω.2 (D.thick (4 * h) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε) →
    ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, flagDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ 100 * ε
  thin (A : ℕ) : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ ξ ≥ log j ^ 2, ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ,
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((j : ℝ) ^ A)⁻¹
  pairing : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε j
  midpoint : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε j

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Recurrence/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Polynomial Matrix
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (M : Coefs ℓ)

structure Coefs.RecurrenceHypothesis (r : ℕ) (β : ℝ) (Q : ℕ → ℤ[X]) : Prop extends M.Pure r β Q where
  pos : 0 < r
  integral : M.Integral
  trace {p σ} (k : ℕ) : M.Good p → IsFrobenius p σ → ∃ a : ℤ, M.form 0 (σ ^ k) ⬝ᵥ M.f = a ∧ (((Q p).aroots ℂ).map (· ^ k)).sum = a
  near (E : IntermediateField ℚ Qbar) : FiniteDimensional ℚ E → ∀ ε > 0, ∀ ι > 0, ∃ c > 0, ∀ᶠ ξ in atTop,
    c ≤ ∑ᶠ p ∈ {p : ℕ | M.Good p ∧ log p ∈ Ioo ξ (ξ + ι) ∧ (∀ σ, IsFrobenius p σ → σ ∈ E.fixingSubgroup) ∧
      ∀ z ∈ (Q p).aroots ℂ, dist (z / (((p : ℝ) ^ β : ℝ) : ℂ)) 1 < ε}, log p / p

def Frobenius.RecurrenceConclusion (T : Frobenius D Z) (r : ℕ) (β : ℝ) : Prop := ∀ ε > (0 : ℝ), ∃ g : ℝ → Z, Continuous g ∧ (∀ s t, g (s + t) = g s * g t) ∧
  (∀ ξ, Z.pos (g ξ) = ξ) ∧ ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, (∀ᵐ v ∂placesOver D p, dist (T.θ (p, v)) (g (log p)) < δ) →
    ∀ σ, IsFrobenius p σ → (r - ε) * (p : ℝ) ^ β ≤ M.int M.f 0 σ

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Box/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

structure Frame where
  σ : Fin M.s → GalQ
  a : ℕ
  independent : LinearIndependent ℤ_[ℓ] fun i => M.form 0 (σ i)
  near (i) : ∀ g ∈ M.level a, ∃ e : Fin M.s → ℤ_[ℓ], M.form 0 (σ i * g) = M.form 0 (σ i) + ∑ j, (ℓ * e j) • M.form 0 (σ j)

def Tower.natural (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (i : M.TypeIndex) (ζ : Z) : L.SubspaceFlag := c.mark N n (M.form i (T.galois ζ)) fun x => ↑(δ ζ x)

structure Tower.IsShift (δ : Z → Controls ℓ → ℝ) : Prop where
  finitary : ∃ K : Finset ℕ, ∀ ζ, DependsOn (δ ζ) K
  continuous (x) : Continuous (δ · x)
  slides (x) : T.Slide c M fun _ ζ => δ ζ x

def IsPlain (n : ℕ) (δ : Z → Controls ℓ → ℝ) : Prop :=
  ∀ ζ ζ' x, |Z.pos ζ| ≤ √n → |Z.pos ζ'| ≤ √n → |δ ζ x - δ ζ' x| ≤ exp (n ^ 2) * |Z.pos ζ - Z.pos ζ'|

variable {M}

open Classical in
def Frame.strength (B : Frame M) (γ : Z → GalQ) (ζ : Z) : ℝ :=
  if Z.pos ζ ∈ Ioo 0 (1 / 2) ∧ ∃ i, (B.σ i)⁻¹ * γ ζ ∈ M.level B.a then 2 * (M.level B.a).index else 0

def Tower.main (B : Frame M) (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (ζ : Z) : L.SubspaceFlag := B.strength T.galois ζ • T.natural c M N n δ 0 ζ

abbrev Tower.box (B : Frame M) (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (t : ℝ) (z : Z) : L.SubspaceFlag := T.avg (T.main c B N n δ) t z

variable (B : Frame M)

class WeakBox : Prop where
  out (K : ℝ) : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    ∫ z in unitBand Z (log n ^ 4), max (1 - pair (T.box c B N n 0 0 z) (T.natural c M N n 0 0 z⁻¹)) 0 ≤ ε

class Box : Prop where
  coh : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ δ, T.IsShift c M δ → ∀ A : Style M Z, A.strength = B.strength T.galois → A.type = 0 →
    (∀ ζ x, A.shift ζ x = ↑(δ ζ x)) → |T.coh c N A - M.s| ≤ C / √N
  responds : ∀ h > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → ∀ t, ∀ᶠ P in atTop, ∫ z in unitBand Z (-2),
    ∫ ω, max (1 - response ω.2 (D.thick h (Z.pos z - t) ω) (T.natural c M N n δ 0 z⁻¹) (T.box c B N n δ t (z * T.θ ω))) 0 ∂window D 1 P ≤ ε
  prime (K : ℝ) (p : Nat.Primes) (k : ℕ) (i : M.TypeIndex) : M.Good p → ∀ h > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    ∀ δ, T.IsShift c M δ → IsPlain n δ → let Y := T.box c B N n δ 0
      ∫⁻ z in unitBand Z (log n ^ 4), (Y z).height / .ofReal (Z.exp z) + .ofReal |‖Y z‖ ^ 2 - M.s| + ∫⁻ v,
        .ofReal (1 - response v (h * Z.exp z * D.ord p v) (T.natural c M N n δ i (T.θ (p, v) ^ k * z⁻¹)) (Y z)) ∂placesOver D p ≤ .ofReal ε
  defect : ∀ h > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ t z P, High n (Z.pos z) → High n P →
    ∫ ω, rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ ω)) ∂window D 1 P ≤ ε

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Levels/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}

def Digits.low (R : Digits L ℓ) (s j n : ℕ) : L.SubspaceFlag := R.q (ones (({0} ×ˢ Finset.range s ×ˢ Finset.Ico j n).map .inl))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

class WeakBound : Prop where
  out (B K : ℝ) : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z, High n (Z.pos z) →
    T.load A z / √M.s - ε ≤ ‖T.narrow c N n A t z‖

class Ladder : Prop where
  lower (B : ℝ) : ∃ κ > (0 : ℝ), ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → d2 (T.narrow c N n A t z + κ • R.low M.s j n) (T.narrow c N j A t z + κ • R.low M.s j n) ≤ ε j
  norm (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ A : Style M Z, A.Fits B j → ∀ t z, High n (Z.pos z) →
    |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N j A t z‖ ^ 2| ≤ ε j
  window (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
    ∀ h ∈ Icc ((j : ℝ) ^ C)⁻¹ (j ^ C), ∀ t z P, High n (Z.pos z) → High n P →
      let δ (l ω) := rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N l A t z) (T.narrow c N l A' t (z * T.θ ω))
      ∫ ω, |δ n ω - δ j ω| ∂window D 1 P ≤ ε j
  prime (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ (t ξ) (p : Nat.Primes), M.Good p → High n ξ →
    2 * log p ≤ ξ → WithError D p (ε j) fun v η => ∀ a ≥ exp (ξ - t) / j ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
      ∀ z z', Z.pos z = ξ ∨ Z.pos z = ξ + log p → Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
        let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z')
        δ j ≤ δ n + η ∧ (z = z' → δ n ≤ δ j + η)
  le_norm (B : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z, High n (Z.pos z) →
    T.load A z / √M.s - C / √N ≤ ‖T.narrow c N n A t z‖

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/FunctionSpace/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

class Space : Prop where
  near (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ A : Style M Z, A.Fits B n → ∃ a, |a - T.coh c N A| ≤ ε n ∧
    ∀ η > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.narrow c N n A t z‖ ^ 2 - a| ≤ η
  push {x} (B : ℝ) : M.IsIntegral x → ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ᶠ z in comap Z.pos atTop,
    ∀ (A A' : Style M Z) (u : Controls ℓ → ℝ) (t), A.Fits B n → Finitary u → A.Shifted A' (fun i ζ y => u y * M.int x i (T.galois (ζ * z))) →
      |‖T.narrow c N n A' t z‖ ^ 2 - ‖T.narrow c N n A t z‖ ^ 2| ≤ ε n
  zero : T.Slide c M 0
  add {φ ψ} : T.Slide c M φ → T.Slide c M ψ → T.Slide c M (φ + ψ)
  smul (a : ℝ) {φ} : T.Slide c M φ → T.Slide c M (a • φ)
  translate (z : Z) {φ} : T.Slide c M φ → T.Slide c M fun i ζ => φ i (ζ * z)
  congr {φ ψ : M.TypeIndex → Z → ℝ} : T.Slide c M φ → (∀ i, Measurable (ψ i) ∧ IsLocallyBounded (ψ i) ∧ φ i =ᵐ[volume] ψ i) → T.Slide c M ψ
  exists_continuous {φ} : T.Slide c M φ → ∃ ψ : M.TypeIndex → C(Z, ℝ), ∀ i, φ i =ᵐ[volume] ψ i
  finrank_le : ∃ 𝒮 : Submodule ℝ (M.TypeIndex → C(Z, ℝ)), FiniteDimensional ℝ 𝒮 ∧ Module.finrank ℝ 𝒮 ≤ M.s ∧ ∀ ψ, ψ ∈ 𝒮 ↔ T.Slide c M fun i => ψ i

class MeansSlide : Prop where
  out {x} {ξ a : ℕ → ℝ} {φ : M.TypeIndex → Z → ℝ} : M.IsIntegral x → (∀ i, T.HasMean ξ (fun n θ => a n * M.int x i (T.galois θ)) (φ i)) → T.Slide c M φ

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/MaximumPrinciple/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window HoldsForMostPlaces)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

variable {M} in
class Maximum (B : Frame M) : Prop where
  out : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ (t) (p : Nat.Primes) (k : ℕ), M.Good p → High n (k * log p - 2) → ∀ᵐ v ∂placesOver D p, ∀ᶠ a in 𝓝[>] 0,
    3 / 4 ≤ response v a (T.box c B N n 0 t (Z.real (k * log p - 1))) (T.natural c M N n 0 0 (T.θ (p, v) ^ k))

class TraceLocalUpperBound : Prop where
  out : ∃ δ > (0 : ℝ), ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver D p, .ofReal δ ≤
    window D 1 (log p - 1) {ω | δ * |(M.int M.f 0 (T.galois (T.θ (p, v))) : ℝ)| ≤ |(M.int M.f 0 (T.galois (T.θ ω)) : ℝ)|}

class EveryPrime : Prop where
  out {r β Q x} {Φ : Z → ℝ} : M.Pure r β Q → M.IsIntegral x → Continuous Φ → T.Slide c M (fun _ => Φ) → (∃ C, ∀ ζ, |Φ ζ| ≤ C * exp (β * Z.pos ζ)) →
    (∀ ε > 0, HoldsForMostPlaces D fun ω => |M.int x 0 (T.galois (T.θ ω)) - Φ (T.θ ω)| ≤ ε * (ω.1 : ℝ) ^ β) →
    ∀ p : Nat.Primes, M.Good p → (∀ u ∈ T.inertia p, ∀ ζ, Φ (ζ * u) = Φ ζ) → ∀ᵐ v ∂placesOver D p,
      (∃ C : ℝ, ∀ k > 0, M.Small x (T.galois (T.θ (p, v) ^ k)) (C ^ k)) →
        Tendsto (fun k : ℕ => (M.int x 0 (T.galois (T.θ (p, v) ^ k)) - Φ (T.θ (p, v) ^ k)) / (p : ℝ) ^ (k * β)) atTop (𝓝 0)

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Values/ThickStrips.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

structure IsConstant (S : Set Site) (B : ℝ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  on : y.In (On S ·)
  mean_eq : y.mean = 0
  moment : y.MomentLE B

structure Tower.IsValue (Y : Z → L.SubspaceFlag) (S : Set Site) (B C h δ ε t P₀ P : ℝ) (v : L.Place) (z z' : Z) (Λ : L.SubspaceFlag → ℝ) : Prop where
  isPairing : IsPairing C Λ
  holds {y} {r : ℝ} : IsConstant S B y → window D 1 P₀ {ω | response ω.2 (D.thick h (Z.pos z - t) ω) y (Y (z * T.θ ω)) < r} ≤ 2⁻¹ → r - ε ≤ Λ y
  fixed {y} {γ : Aut L} : IsConstant S B y → On S (Aut.graph γ) →
    window D 1 P {ω | δ < rampDist ω.2 (D.thick h (Z.pos z' - t) ω) (γ • Y (z' * T.θ ω)) (Y (z' * T.θ ω))} ≤ 2⁻¹ → |Λ (γ • y) - Λ y| ≤ ε
  le_rampPairing_of_small_defect {y} : IsConstant S B y → window D 1 P {ω | δ < rampDist ω.2 (D.thick h (Z.pos z' - t) ω) (Y z') (Y (z' * T.θ ω))} ≤ 2⁻¹ →
    ∀ᶠ a in 𝓝[>] 0, Λ y ≤ response v a (Y z') y + ε

class Thick : Prop where
  thin (B : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m →
    ∀ t, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      ∫ ω, rampDist ω.2 (D.thick (exp (-log j ^ 2)) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε
  thick (B : ℝ) : ∃ C, ∀ ε > 0, ∃ h > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m →
    ∀ S : Set Site, S.Countable → ∀ (t) (p : Nat.Primes), inertia p ≤ H → (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) →
      ∀ᵐ v ∂placesOver D p, ∀ k : ℕ, log j ^ 2 ≤ k * log p → ∀ P₀ ≥ log j ^ 2, ∀ P ≥ log j ^ 2,
        volume {z ∈ unitBand Z (-2) | ¬∃ Λ, T.IsValue (T.avg m t) S B C h δ ε t P₀ P v z (z * T.θ (p, v) ^ k) Λ} ≤ .ofReal ε

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/FunctionSpace/Constructions.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {ℓ : ℕ} {Z : Flow}

structure RealShift (δ : Z → Controls ℓ → ℝ) : Prop where
  measurable (x) : Measurable (δ · x)
  finitary : ∃ K : Finset ℕ, ∀ ζ, DependsOn (δ ζ) K

namespace RealShift
variable {δ δ' : Z → Controls ℓ → ℝ} {u : Controls ℓ → ℝ} {φ : Z → ℝ}

theorem of_finitary (m : ∀ x, Measurable (δ · x)) (f : Finitary fun x ζ => δ ζ x) : RealShift δ :=
  ⟨m, f.imp fun _ h ζ _ _ e => congrFun (h e) ζ⟩

theorem finitary' (h : RealShift δ) : Finitary fun x ζ => δ ζ x := h.finitary.imp fun _ h _ _ e => funext (h · e)

theorem mul (h : Finitary u) (m : Measurable φ) : RealShift fun ζ x => u x * φ ζ :=
  of_finitary (fun _ => m.const_mul _) (h.map fun a ζ => a * φ ζ)

theorem zero : RealShift (0 : Z → Controls ℓ → ℝ) := ⟨fun _ => measurable_const, ∅, fun _ _ _ _ => rfl⟩

theorem add (h : RealShift δ) (k : RealShift δ') : RealShift (δ + δ') :=
  of_finitary (fun x => (h.1 x).add (k.1 x)) ((h.finitary'.pair k.finitary').map fun a => a.1 + a.2)

theorem neg (h : RealShift δ) : RealShift (-δ) := of_finitary (fun x => (h.1 x).neg) (h.finitary'.map fun a => -a)

theorem smul (h : RealShift δ) (a : ℝ) : RealShift (a • δ) := of_finitary (fun x => (h.1 x).const_mul a) (h.finitary'.map (a • ·))

theorem comp (h : RealShift δ) {f : Z → Z} (m : Measurable f) : RealShift fun ζ => δ (f ζ) :=
  ⟨fun x => (h.1 x).comp m, h.2.imp fun _ h _ => h _⟩

theorem sum {ι : Type*} (s : Finset ι) {δ : ι → Z → Controls ℓ → ℝ} (h : ∀ i ∈ s, RealShift (δ i)) :
    RealShift fun ζ x => ∑ i ∈ s, δ i ζ x := by
  convert s.sum_induction δ RealShift (fun _ _ => add) zero h; simp

end RealShift

variable [Fact ℓ.Prime] {M : Coefs ℓ}

namespace Style
variable (A A' : Style M Z) {B B' : ℝ} {n n' : ℕ}

theorem nonneg (ζ) : 0 ≤ A.strength ζ := A.narrow.nonneg ζ

theorem measurableSet_marked : MeasurableSet {ζ | A.strength ζ ≠ 0} := A.narrow.1 (measurableSet_singleton 0).compl

theorem measurable_ofType {β : Type*} [MeasurableSpace β] {φ : M.TypeIndex → Z → β} (h : ∀ i, Measurable (φ i)) :
    Measurable fun ζ => φ (A.type ζ) ζ :=
  (measurable_from_prod_countable_right (f := Function.uncurry φ) h).comp (A.measurable_type.prodMk measurable_id)

def ofStrength (κ : Z → ℝ) (i : M.TypeIndex) (m : Measurable κ) (p : ∀ ζ, 0 ≤ κ ζ) (b : ∃ B, ∀ ζ, κ ζ ≤ B ∧ (κ ζ ≠ 0 → |Z.pos ζ| ≤ B)) :
    Style M Z :=
  ⟨κ, fun _ => i, 0, ⟨m, p, b, fun _ => measurable_const, ∅, fun _ _ _ _ => rfl⟩, measurable_const⟩

def ofSet (S : Set Z) (a : ℝ) (i : M.TypeIndex) (m : MeasurableSet S) (p : 0 ≤ a) (b : ∃ B, ∀ ζ ∈ S, |Z.pos ζ| ≤ B) : Style M Z :=
  ofStrength (S.indicator fun _ => a) i (measurable_const.indicator m) (indicator_nonneg fun _ _ => p) <| b.elim fun B h =>
    ⟨max a B, fun ζ => ⟨(indicator_le_self' (fun _ _ => p) ζ).trans (le_max_left ..),
      fun e => (h ζ (mem_of_indicator_ne_zero e)).trans (le_max_right ..)⟩⟩

def unshift : Style M Z :=
  { A with shift := 0, narrow := { A.narrow with measurable_shift := fun _ => measurable_const, finitary := ⟨∅, fun _ _ _ _ => rfl⟩ } }

def addShift (δ : M.TypeIndex → Z → Controls ℓ → ℝ) (h : ∀ i, RealShift (δ i)) : Style M Z where
  __ := A
  shift ζ x := A.shift ζ x + ↑(δ (A.type ζ) ζ x)
  narrow := { A.narrow with
    measurable_shift := fun x => (A.narrow.measurable_shift x).add
      (AddCircle.measurable_mk'.comp (A.measurable_ofType fun i => (h i).1 x))
    finitary := by
      choose K hK using fun i => (h i).2
      obtain ⟨J, hJ⟩ := A.narrow.finitary
      refine ⟨J ∪ Finset.univ.biUnion K, fun ζ x y e => ?_⟩
      dsimp only
      rw [hJ ζ fun i m => e i (by simp_all), hK (A.type ζ) ζ fun i m => e i (by simp; exact .inr ⟨_, m⟩)] }

def translate (z : Z) : Style M Z where
  strength ζ := A.strength (ζ * z)
  type ζ := A.type (ζ * z)
  shift ζ := A.shift (ζ * z)
  measurable_type := A.measurable_type.comp (measurable_mul_const z)
  narrow := ⟨A.narrow.1.comp (measurable_mul_const z), fun _ => A.nonneg _, A.narrow.bounded.elim fun B h => ⟨B + |Z.pos z|, fun ζ =>
    ⟨(h _).1.trans (by simp), fun e => by have := (h _).2 e; rw [Z.pos_mul] at this; grind⟩⟩,
    fun x => (A.narrow.measurable_shift x).comp (measurable_mul_const z), A.narrow.finitary.imp fun _ h _ => h _⟩

def scale (g : Z → ℝ) (m : Measurable g) (b : ∃ C, ∀ ζ, g ζ ∈ Icc 0 C) : Style M Z where
  __ := A
  strength ζ := g ζ * A.strength ζ
  narrow := { A.narrow with
    measurable_strength := m.mul A.narrow.1
    nonneg := fun ζ => b.elim fun _ h => mul_nonneg (h ζ).1 (A.nonneg ζ)
    bounded := b.elim fun C k => A.narrow.bounded.elim fun B h => ⟨max (C * B) B, fun ζ =>
      ⟨le_max_of_le_left (mul_le_mul (k ζ).2 (h ζ).1 (A.nonneg ζ) ((k ζ).1.trans (k ζ).2)),
        fun e => le_max_of_le_right ((h ζ).2 (right_ne_zero_of_mul e))⟩⟩ }

def restrict (S : Set Z) (m : MeasurableSet S) : Style M Z :=
  A.scale (S.indicator 1) (measurable_const.indicator m) ⟨1, fun ζ => by by_cases h : ζ ∈ S <;> simp [h]⟩

@[simp] theorem restrict_strength (S m) : (A.restrict S m).strength = S.indicator A.strength :=
  funext fun ζ => by by_cases h : ζ ∈ S <;> simp [restrict, scale, h]

open Classical in
def piecewise (S : Set Z) (m : MeasurableSet S) : Style M Z where
  strength ζ := if ζ ∈ S then A.strength ζ else A'.strength ζ
  type ζ := if ζ ∈ S then A.type ζ else A'.type ζ
  shift ζ := if ζ ∈ S then A.shift ζ else A'.shift ζ
  measurable_type := .ite m A.measurable_type A'.measurable_type
  narrow := by
    obtain ⟨a, b, ⟨B, c⟩, d, K, e⟩ := A.narrow
    obtain ⟨a', b', ⟨B', c'⟩, d', K', e'⟩ := A'.narrow
    refine ⟨.ite m a a', by grind, ⟨max B B', by grind⟩, fun x => ?_, K ∪ K', fun ζ => ?_⟩
    · simpa only [ite_apply] using Measurable.ite (p := (· ∈ S)) m (d x) (d' x)
    · split_ifs; exacts [(e ζ).mono (by simp), (e' ζ).mono (by simp)]

open Classical in
@[simp] theorem piecewise_strength (S m ζ) : (A.piecewise A' S m).strength ζ = if ζ ∈ S then A.strength ζ else A'.strength ζ := rfl
open Classical in
@[simp] theorem piecewise_type (S m ζ) : (A.piecewise A' S m).type ζ = if ζ ∈ S then A.type ζ else A'.type ζ := rfl
open Classical in
@[simp] theorem piecewise_shift (S m ζ) : (A.piecewise A' S m).shift ζ = if ζ ∈ S then A.shift ζ else A'.shift ζ := rfl
@[simp] theorem scale_strength (g m b ζ) : (A.scale g m b).strength ζ = g ζ * A.strength ζ := rfl
@[simp] theorem unshift_type : A.unshift.type = A.type := rfl
@[simp] theorem unshift_shift : A.unshift.shift = 0 := rfl
theorem ext (e : A.strength = A'.strength) (u : A.type = A'.type) (v : A.shift = A'.shift) : A = A' := by
  cases A; cases A'; simp_all

def join : Style M Z := A.piecewise A' {ζ | A.strength ζ ≠ 0} A.measurableSet_marked

theorem join_apply (ζ) : (A.join A').strength ζ = (if A.strength ζ = 0 then A'.strength ζ else A.strength ζ) ∧
    (A.join A').type ζ = (if A.strength ζ = 0 then A'.type ζ else A.type ζ) ∧
    (A.join A').shift ζ = if A.strength ζ = 0 then A'.shift ζ else A.shift ζ := by simp [join]

variable {A A'}

theorem join_strength (d : ∀ ζ, A.strength ζ = 0 ∨ A'.strength ζ = 0) : (A.join A').strength = A.strength + A'.strength := by
  ext ζ; by_cases h : A.strength ζ = 0 <;> simp [join_apply, h, (d ζ).resolve_left]

theorem join_shift (h : A.shift = 0) (h' : A'.shift = 0) : (A.join A').shift = 0 := by ext; simp [join_apply, h, h']

section
variable {L : Lin} [World L] {R : Digits L ℓ} (c : Lead R) (N n : ℕ) (γ : Z → GalQ)

theorem marks_of_zero {ζ} (h : A.strength ζ = 0) : A.marks c N n γ ζ = 0 := by simp [marks, h]

open Classical in
theorem marks_piecewise (S m ζ) : (A.piecewise A' S m).marks c N n γ ζ = if ζ ∈ S then A.marks c N n γ ζ else A'.marks c N n γ ζ := by
  by_cases h : ζ ∈ S <;> simp [marks, piecewise, h]

theorem marks_join (d : ∀ ζ, A.strength ζ = 0 ∨ A'.strength ζ = 0) (ζ) :
    (A.join A').marks c N n γ ζ = A.marks c N n γ ζ + A'.marks c N n γ ζ := by
  by_cases h : A.strength ζ = 0 <;> simp [join, marks_piecewise, marks_of_zero, h, (d ζ).resolve_left]

theorem marks_restrict (S m) : (A.restrict S m).marks c N n γ = S.indicator (A.marks c N n γ) := by
  funext ζ; by_cases h : ζ ∈ S <;> simp [marks, restrict, scale, h]

theorem marks_scale (g m b ζ) : (A.scale g m b).marks c N n γ ζ = g ζ • A.marks c N n γ ζ :=
  (Flag.smul_smul _ (b.choose_spec ζ).1 (A.nonneg ζ)).symm

end

variable {A'' : Style M Z} {δ δ' : M.TypeIndex → Z → Controls ℓ → ℝ}

theorem shifted_addShift (A : Style M Z) (h : ∀ i, RealShift (δ i)) : A.Shifted (A.addShift δ h) δ := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem shifted_unshift (h : ∀ ζ x, A.shift ζ x = ↑(δ (A.type ζ) ζ x)) : A.unshift.Shifted A δ := ⟨rfl, rfl, by simpa⟩

namespace Shifted

theorem refl (A : Style M Z) : A.Shifted A 0 := ⟨rfl, rfl, by simp⟩

theorem unique (h : A.Shifted A' δ) (k : A.Shifted A'' δ) : A' = A'' := by
  exact Style.ext A' A'' (h.1.trans k.1.symm) (h.2.trans k.2.symm) (funext fun ζ => funext fun x => (h.3 ζ x).trans (k.3 ζ x).symm)

theorem symm (h : A.Shifted A' δ) : A'.Shifted A (-δ) := ⟨h.1.symm, h.2.symm, by simp [h.2, h.3]⟩

theorem trans (h : A.Shifted A' δ) (k : A'.Shifted A'' δ') : A.Shifted A'' (δ + δ') :=
  ⟨k.1.trans h.1, k.2.trans h.2, by simp [k.3, h.2, h.3, add_assoc]⟩

theorem congr (h : A.Shifted A' δ) (e : ∀ ζ x, δ (A.type ζ) ζ x = δ' (A.type ζ) ζ x) : A.Shifted A' δ' := ⟨h.1, h.2, by simp [h.3, e]⟩

theorem translate (h : A.Shifted A' δ) (z) : (A.translate z).Shifted (A'.translate z) fun i ζ => δ i (ζ * z) :=
  ⟨funext fun _ => congrFun h.1 _, funext fun _ => congrFun h.2 _, fun _ => h.3 _⟩

theorem join {A₁ A₁' : Style M Z} (h : A.Shifted A' δ) (k : A₁.Shifted A₁' δ) : (A.join A₁).Shifted (A'.join A₁') δ := by
  refine ⟨funext fun ζ => ?_, funext fun ζ => ?_, fun ζ x => ?_⟩ <;>
    by_cases e : A.strength ζ = 0 <;> simp [join_apply, h.1, h.2, h.3, k.1, k.2, k.3, e]

theorem scale (h : A.Shifted A' δ) (g m b) : (A.scale g m b).Shifted (A'.scale g m b) δ := ⟨funext fun _ => by simp [h.1], h.2, h.3⟩

theorem restrict (h : A.Shifted A' δ) (S m) : (A.restrict S m).Shifted (A'.restrict S m) δ := h.scale ..

end Shifted

namespace Fits

theorem nonneg (h : A.Fits B n) : 0 ≤ B := (A.nonneg 1).trans (h.le 1)

theorem mono (h : A.Fits B n) (b : B ≤ B') (l : n ≤ n') : A.Fits B' n' :=
  ⟨fun ζ => (h.le ζ).trans b, fun e => (h.near e).trans (by gcongr), h.few.imp fun _ k => ⟨k.1.trans b, k.2⟩⟩

theorem of_le (h : A.Fits B n) (l : ∀ ζ, A'.strength ζ ≤ A.strength ζ) : A'.Fits B n :=
  have k {ζ} (e : A'.strength ζ ≠ 0) := (((A'.nonneg ζ).lt_of_ne' e).trans_le (l ζ)).ne'
  ⟨fun ζ => (l ζ).trans (h.le ζ), fun e => h.near (k e), h.few.imp fun _ i => ⟨i.1, fun ζ e => i.2 ζ (k e)⟩⟩

theorem congr (h : A.Fits B n) (e : A'.strength = A.strength) : A'.Fits B n := h.of_le e.le

theorem restrict (h : A.Fits B n) (S m) : (A.restrict S m).Fits B n :=
  h.of_le (A.restrict_strength S m ▸ indicator_le_self' fun ζ _ => A.nonneg ζ)

theorem piecewise (h : A.Fits B n) (k : A'.Fits B' n) (S m) : (A.piecewise A' S m).Fits (B + B') n := by
  have := h.nonneg; have := k.nonneg
  obtain ⟨a, b, I, c, d⟩ := h
  obtain ⟨a', b', I', c', d'⟩ := k
  refine ⟨?_, ?_, I ∪ I', le_trans (mod_cast I.card_union_le I') (add_le_add c c'), ?_⟩ <;> simp only [piecewise_strength] <;> grind

theorem join (h : A.Fits B n) (k : A'.Fits B' n) : (A.join A').Fits (B + B') n := h.piecewise k ..

theorem of_bounded (h : ∀ ζ, A.strength ζ ≤ B ∧ (A.strength ζ ≠ 0 → |Z.pos ζ| ≤ B)) (l : B ≤ (n : ℝ) ^ (1 / 20 : ℝ)) : A.Fits (2 * B + 1) n := by
  have p := (A.nonneg 1).trans (h 1).1
  refine ⟨fun ζ => by linarith [(h ζ).1], fun e => ((h _).2 e).trans l, (Finset.range (⌊2 * B⌋₊ + 1)).image fun k : ℕ => k - B, ?_, fun ζ e => ?_⟩
  · grw [Finset.card_image_le]; simpa using Nat.floor_le (by positivity)
  · have := abs_le.1 ((h ζ).2 e)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ⌊Z.pos ζ + B⌋₊) (Finset.mem_range_succ_iff.2 (Nat.floor_mono (by linarith))), ?_, ?_⟩
    · linarith [Nat.floor_le (a := Z.pos ζ + B) (by linarith)]
    · linarith [Nat.lt_floor_add_one (Z.pos ζ + B)]

theorem volume_le (h : A.Fits B n) : volume {ζ | A.strength ζ ≠ 0} ≤ .ofReal B := by
  obtain ⟨I, c, d⟩ := h.few
  grw [show {ζ | A.strength ζ ≠ 0} ⊆ ⋃ ξ ∈ I, unitBand Z ξ from fun ζ e => by simpa using d ζ e, measure_biUnion_finset_le, ← c]
  simp [unitBand, Z.volume_preimage_pos]

end Fits

theorem Shifted.fits (h : A.Shifted A' δ) (k : A.Fits B n) : A'.Fits B n := k.congr h.1

theorem eventually_fits (B : ℝ) : ∀ᶠ n in atTop, ∀ A : Style M Z,
    (∀ ζ, A.strength ζ ≤ B ∧ (A.strength ζ ≠ 0 → |Z.pos ζ| ≤ B)) → A.Fits (2 * B + 1) n :=
  (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B).mono fun _ l _ h => .of_bounded h l

theorem exists_fits (A : Style M Z) : ∃ B, ∀ᶠ n in atTop, A.Fits B n :=
  A.narrow.bounded.elim fun B h => ⟨_, (eventually_fits B).mono fun _ k => k A h⟩

end GaussianFoundations.SlidingFunctions.Style
end
end

-- SlidingFunctions/FunctionSpace/Linear.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {Z : Flow}

namespace IsLocallyBounded
variable {E : Type*} [NormedAddCommGroup E] {φ ψ : Z → E}

theorem of_continuous (h : Continuous φ) : IsLocallyBounded φ := fun B =>
  ((Z.isCompact_setOf_pos_mem_Icc (-B) B).exists_bound_of_continuousOn h.continuousOn).imp fun _ k ζ l => k ζ (abs_le.1 l)

theorem add (h : IsLocallyBounded φ) (k : IsLocallyBounded ψ) : IsLocallyBounded (φ + ψ) := fun B =>
  let ⟨_, h⟩ := h B; let ⟨_, k⟩ := k B; ⟨_, fun ζ l => norm_add_le_of_le (h ζ l) (k ζ l)⟩

theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (h : IsLocallyBounded φ) (a : 𝕜) : IsLocallyBounded (a • φ) := fun B =>
  let ⟨C, h⟩ := h B; ⟨‖a‖ * C, fun ζ l => by grw [Pi.smul_apply, norm_smul, h ζ l]⟩

theorem translate (h : IsLocallyBounded φ) (z : Z) : IsLocallyBounded fun ζ => φ (ζ * z) := fun B =>
  (h (B + |Z.pos z|)).imp fun _ h ζ l => h _ (by grw [Z.pos_mul, abs_add_le, l])

theorem locallyIntegrable (h : IsLocallyBounded φ) (m : AEStronglyMeasurable φ) : LocallyIntegrable φ := by
  refine locallyIntegrable_iff.2 fun K c => ?_
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  obtain ⟨C, h⟩ := h B
  exact Measure.integrableOn_of_bounded c.measure_ne_top m (ae_restrict_of_forall_mem c.measurableSet fun ζ k => h ζ (b ζ k))

end IsLocallyBounded

variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {φ ψ : M.TypeIndex → Z → ℝ} {N : ℕ} {A A' : Style M Z}

namespace Tower

variable (T c M N) in
structure Keeps (δ : M.TypeIndex → Z → Controls ℓ → ℝ) : Prop where
  shift (i) : RealShift (δ i)
  coh_eq {A A' : Style M Z} : A.Shifted A' δ → T.coh c N A' = T.coh c N A

theorem Keeps.zero : T.Keeps c M N 0 := ⟨fun _ => .zero, fun h => by rw [h.unique (.refl _)]⟩

theorem Keeps.add {δ δ'} (h : T.Keeps c M N δ) (k : T.Keeps c M N δ') : T.Keeps c M N (δ + δ') :=
  ⟨fun i => (h.1 i).add (k.1 i), fun {A _} s => have a := A.shifted_addShift h.1; (k.2 (by simpa using a.symm.trans s)).trans (h.2 a)⟩

theorem Slide.keeps (h : T.Slide c M φ) (p : 0 < N) {u} (f : Finitary u) : T.Keeps c M N fun i ζ x => u x * φ i ζ :=
  ⟨fun i => .mul f (h.1 i), h.3 p f⟩

variable (T c M) in
def sliding : Submodule ℝ (M.TypeIndex → Z → ℝ) :=
  { carrier := {φ | T.Slide c M φ}
    zero_mem' := ⟨fun _ => measurable_const, fun _ => .of_continuous continuous_const, fun _ _ s => Keeps.zero.2 (s.congr (by simp))⟩, add_mem' h k := ⟨fun i => (h.1 i).add (k.1 i), fun i => (h.2 i).add (k.2 i),
      fun p f s => ((h.keeps p f).add (k.keeps p f)).2 (s.congr (by simp [mul_add]))⟩
    smul_mem' a _ h := ⟨fun i => (h.1 i).const_mul a, fun i => (h.2 i).smul a,
      fun p f s => h.3 p (f.map (· * a)) (s.congr (by simp [mul_assoc]))⟩ }

@[simp] theorem mem_sliding : φ ∈ T.sliding c M ↔ T.Slide c M φ := Iff.rfl

theorem coh_shifted {δ} (p : 0 < N) (f : ∃ K : Finset ℕ, ∀ i ζ, DependsOn (δ i ζ) K) (h : ∀ x, T.Slide c M (δ · · x)) (s : A.Shifted A' δ) :
    T.coh c N A' = T.coh c N A := by
  classical
  have f : Finitary fun x => (δ · · x) := f.imp fun _ h _ _ e => funext₂ (h · · e)
  refine (f.finite_range.toFinset.sum_induction (fun φ i ζ x => (if (δ · · x) = φ then 1 else 0) * φ i ζ) (T.Keeps c M N)
    (fun _ _ => .add) .zero fun φ m => ?_).2 (s.congr fun ζ x => by simp)
  obtain ⟨x, rfl⟩ := f.finite_range.mem_toFinset.1 m
  exact (h x).keeps p (f.map fun φ => if φ = _ then 1 else 0)

theorem slide_iff_slides (h : M.t = 0) : T.Slide c M φ ↔ T.Slides c (fun ζ => M.form 0 (T.galois ζ)) (φ 0) := by
  have e (i : M.TypeIndex) : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  refine ⟨fun s => ⟨s.1 0, s.2 0, fun {N κ δ u} p n f => ?_⟩, fun s => ⟨fun i => e i ▸ s.1, fun i => e i ▸ s.2, fun {N A A' u} p f a => ?_⟩⟩
  · have := s.3 p f (Style.shifted_addShift ⟨κ, fun _ => 0, δ, n, measurable_const⟩ (s.keeps p f).1)
    simpa only [coh, Style.addShift] using this
  · simpa only [coh, a.1, funext₂ a.3, e (A.type _), e (A'.type _)] using s.3 p A.narrow f

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/FunctionSpace/Dense.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set
variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : Flow} {M : Coefs ℓ}

theorem exists_continuous_tendsto {g : Z → ℝ} (m : Measurable g) {B : ℝ} (b : ∀ ζ, g ζ ∈ Icc 0 B) :
    ∃ f : ℕ → C(Z, ℝ), ∀ᵐ ζ, Tendsto (f · ζ) atTop (𝓝 (g ζ)) := by
  let μ := (volume : Measure Z).toFinite
  have i : MemLp g 1 μ := memLp_of_bounded (.of_forall b) m.aestronglyMeasurable 1
  obtain ⟨F, r, t⟩ := mem_closure_iff_seq_limit.1 (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top i.toLp)
  choose f e using r
  obtain ⟨n, -, h⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  refine ⟨fun k => (f (n k)).1, (absolutelyContinuous_toFinite _).ae_le ?_⟩
  filter_upwards [h, i.coeFn_toLp, ae_all_iff.2 fun k => (f k).coeFn_toLp 1 μ ℝ] with ζ h a b
  simpa [← e, a, b] using h

theorem IsNarrow.dense {κ : Z → ℝ} {δ : Z → Controls ℓ → UnitAddCircle} (h : IsNarrow κ δ) :
    ∃ (κ' : ℕ → Z → ℝ) (δ' : ℕ → Z → Controls ℓ → UnitAddCircle) (B : ℝ), (∀ i, IsNarrow (κ' i) (δ' i) ∧ Continuous (κ' i) ∧ Continuous (δ' i)) ∧
      (∀ i ζ, κ' i ζ ≤ B ∧ (κ' i ζ ≠ 0 → |Z.pos ζ| ≤ B)) ∧ ∀ᵐ ζ, Tendsto (κ' · ζ) atTop (𝓝 (κ ζ)) ∧ TendstoUniformly (δ' · ζ) (δ ζ) atTop := by
  obtain ⟨mκ, p, ⟨B, b⟩, mδ, K, k⟩ := h
  have B0 := (p 1).trans (b 1).1
  obtain ⟨f, hf⟩ := exists_continuous_tendsto mκ fun ζ => ⟨p ζ, (b ζ).1⟩
  let E := AddCircle.measurableEquivIco 1 0
  choose g hg using fun y : K → Fin ℓ => exists_continuous_tendsto (g := fun ζ => E (δ ζ (Function.updateFinset 0 K y)))
    (E.measurable.comp (mδ _)).subtype_val fun ζ => Ico_subset_Icc_self (E _).2
  let cut (ζ a) := max 0 (min a (min B (B * (B + 1 - |Z.pos ζ|))))
  have bd (ζ a) : cut ζ a ≤ B + 1 ∧ (cut ζ a ≠ 0 → |Z.pos ζ| ≤ B + 1) := ⟨by grind, fun n => le_of_not_gt fun l => by
    have := mul_nonpos_of_nonneg_of_nonpos B0 (sub_nonpos.2 l.le); grind⟩
  have cm := Z.measurable_pos
  have cc := Z.continuous_pos
  refine ⟨fun i ζ => cut ζ (f i ζ), fun i ζ x => g (K.restrict x) i ζ, B + 1, fun i => ⟨⟨by fun_prop, fun _ => le_max_left .., ⟨_, (bd · _)⟩,
    fun x => by fun_prop, K, fun ζ => Motives.dependsOn_map (Motives.dependsOn_digits K) fun y => (g y i ζ : UnitAddCircle)⟩,
    by fun_prop, by fun_prop⟩, fun _ _ => bd .., ?_⟩
  filter_upwards [hf, ae_all_iff.2 hg] with ζ hf hg
  constructor
  · have : cut ζ (κ ζ) = κ ζ := by
      by_cases n : κ ζ = 0
      · simp [cut, n]
      · have := (b ζ).2 n; have : B ≤ B * (B + 1 - |Z.pos ζ|) := by nlinarith
        simp [cut, this, (b ζ).1, p]
    exact this ▸ (Continuous.tendsto (f := cut ζ) (by fun_prop) _).comp hf
  · refine Metric.tendstoUniformly_iff.2 fun ε p => ?_
    filter_upwards [eventually_all.2 fun y => Metric.tendsto_nhds.1 (((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp (hg y)) ε p] with i h x
    rw [dist_comm]
    convert h (K.restrict x)
    exacts [rfl, (k ζ fun i m => by simp [Function.updateFinset, Finset.mem_coe.1 m]).trans (E.symm_apply_apply _).symm]

theorem exists_steps {t : ℕ} {τ : Z → Fin (t + 1)} (m : Measurable τ) :
    ∃ τ' : ℕ → Z → Fin (t + 1), (∀ i, Measurable (τ' i) ∧ ∀ᵐ ζ, ContinuousAt (τ' i) ζ) ∧ ∀ᵐ ζ, ∀ᶠ i in atTop, τ' i ζ = τ ζ := by
  obtain ⟨f, hf⟩ := exists_continuous_tendsto (g := fun ζ => (τ ζ).1) (B := t) (by fun_prop) fun ζ => by simp [Fin.is_le]
  obtain ⟨θ, n, a, b⟩ := ((countable_iUnion fun i => countable_iUnion fun k : ℤ => Measure.countable_meas_level_set_pos (μ := volume)
    (g := fun ζ => k - f i ζ) (by fun_prop)).dense_compl ℝ).exists_between zero_lt_one
  have loc {x : ℝ} (h : ⌊x⌋ ≠ x) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ :=
    eventually_of_mem (Ico_mem_nhds ((Int.floor_le x).lt_of_ne h) (Int.lt_floor_add_one x)) (Int.floor_eq_on_Ico _)
  let F (k : ℤ) := Fin.ofNat (t + 1) k.toNat
  refine ⟨fun i ζ => F ⌊f i ζ + θ⌋, fun i => ⟨(measurable_of_countable F).comp (by fun_prop), ?_⟩, hf.mono fun ζ h => ?_⟩
  · have (k : ℤ) : ∀ᵐ ζ, k - f i ζ ≠ θ := by simp at n; simpa [ae_iff] using n i k
    filter_upwards [ae_all_iff.2 this] with ζ h
    exact tendsto_nhds_of_eventually_eq (((((f i).continuous.tendsto ζ).add_const θ).eventually
      (loc fun e => h ⌊f i ζ + θ⌋ (by linarith))).mono fun _ => congrArg F)
  · have e : ⌊(τ ζ).1 + θ⌋ = (τ ζ).1 := by simp [a.le, b]
    filter_upwards [(h.add_const θ).eventually (loc (by simp [e, a.ne']))] with i h
    simp [h, e, F]

namespace Style

structure Converges (A' : ℕ → Style M Z) (A : Style M Z) : Prop where
  bounded : ∃ B, ∀ i ζ, (A' i).strength ζ ≤ B ∧ ((A' i).strength ζ ≠ 0 → |Z.pos ζ| ≤ B)
  tendsto : ∀ᵐ ζ, Tendsto (fun i => (A' i).strength ζ) atTop (𝓝 (A.strength ζ)) ∧
    TendstoUniformly (fun i => (A' i).shift ζ) (A.shift ζ) atTop ∧ ∀ᶠ i in atTop, (A' i).type ζ = A.type ζ

def AEContinuous (A : Style M Z) : Prop := ∀ᵐ ζ, ContinuousAt A.strength ζ ∧ ContinuousAt A.type ζ ∧ ContinuousAt A.shift ζ

theorem exists_converges (A : Style M Z) : ∃ A' : ℕ → Style M Z, Converges A' A ∧ ∀ i, (A' i).AEContinuous := by
  obtain ⟨κ, δ, B, h, b, t⟩ := A.narrow.dense
  obtain ⟨τ, k, s⟩ := exists_steps A.measurable_type
  exact ⟨fun i => ⟨κ i, τ i, δ i, (h i).1, (k i).1⟩, ⟨⟨B, b⟩, (t.and s).mono fun _ => and_assoc.1⟩,
    fun i => (k i).2.mono fun _ c => ⟨(h i).2.1.continuousAt, c, (h i).2.2.continuousAt⟩⟩

theorem Converges.shifted {A' A₁' : ℕ → Style M Z} {A A₁ δ} (h : Converges A' A) (s : A.Shifted A₁ δ) (s' : ∀ i, (A' i).Shifted (A₁' i) δ) :
    Converges A₁' A₁ := by
  refine ⟨by simpa only [(s' _).1] using h.1, h.2.mono fun ζ ⟨a, b, c⟩ => ?_⟩
  simp only [s.1, s.2, s.3, (s' _).1, (s' _).2, (s' _).3, Metric.tendstoUniformly_iff] at b ⊢
  exact ⟨a, fun ε p => ((b ε p).and c).mono fun i h => by simpa [h.2] using h.1, c⟩

end GaussianFoundations.SlidingFunctions.Style
end
end

-- SlidingFunctions/FunctionSpace/Continuous.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set Metric
open scoped CompactlySupported
variable {Z : Flow}

theorem ae_eq_zero_of_integral_mul_eq_zero {φ : Z → ℝ} (i : LocallyIntegrable φ) (h : ∀ g : C_c(Z, ℝ), ∫ ζ, φ ζ * g ζ = 0) : φ =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' i fun K k => ?_
  obtain ⟨r, -, p, t⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have c := k.cthickening (r := 1)
  have z (n ζ) (m : ζ ∉ cthickening 1 K) : (thickenedIndicator (p n).1 K ζ : ℝ) = 0 :=
    mod_cast thickenedIndicator_zero _ _ fun e => m (thickening_subset_cthickening_of_le (p n).2.le _ e)
  rw [← integral_indicator k.measurableSet]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (F := fun n ζ => φ ζ * thickenedIndicator (p n).1 K ζ) _
    (fun n => i.aestronglyMeasurable.mul (by fun_prop)) ((i.integrableOn_isCompact c).integrable_indicator c.measurableSet).norm
    (fun n => .of_forall fun ζ => ?_) (.of_forall fun ζ => ?_))
    (tendsto_const_nhds.congr fun n => (h ⟨⟨_, by fun_prop⟩, .intro c (z n)⟩).symm)
  · by_cases m : ζ ∈ cthickening 1 K
    · rw [indicator_of_mem m, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [NNReal.norm_eq]; exact thickenedIndicator_le_one ..)
    · rw [z n ζ m]; simp
  · convert (NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure (fun n => (p n).1) t K) ζ)).const_mul (φ ζ)
    by_cases m : ζ ∈ K <;> simp [k.isClosed.closure_eq, m]

theorem exists_continuous_of_translates (V : Submodule ℝ (Z → ℝ)) (d : ℕ) (m : ∀ φ ∈ V, Measurable φ ∧ IsLocallyBounded φ)
    (t : ∀ φ ∈ V, ∀ z, (fun ζ => φ (ζ * z)) ∈ V)
    (r : ∀ φ : Fin (d + 1) → Z → ℝ, (∀ k, φ k ∈ V) → ∃ a : Fin (d + 1) → ℝ, a ≠ 0 ∧ ∀ᵐ ζ, ∑ k, a k * φ k ζ = 0) {φ} (v : φ ∈ V) :
    ∃ ψ : C(Z, ℝ), φ =ᵐ[volume] ψ := by
  have li (f : V) := (m _ f.2).2.locallyIntegrable (m _ f.2).1.aestronglyMeasurable
  have i (f : V) (g : C_c(Z, ℝ)) : Integrable fun ζ => f.1 ζ * g ζ := (li f).integrable_smul_right_of_hasCompactSupport g.continuous g.2
  let Λ : V →ₗ[ℝ] C_c(Z, ℝ) → ℝ := ⟨⟨fun f g => ∫ ζ, f.1 ζ * g ζ, fun f f' => funext fun g => by simp [add_mul, integral_add, i]⟩,
    fun a f => funext fun g => by simp [mul_assoc, integral_const_mul]⟩
  obtain ⟨s, hs⟩ := Λ.rangeRestrict.exists_rightInverse_of_surjective Λ.range_rangeRestrict
  replace hs (w) : Λ (s w) = w := congr($hs w |>.1)
  have : FiniteDimensional ℝ Λ.range := by
    refine Module.rank_lt_aleph0_iff.1 (lt_of_not_ge fun l => ?_)
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank (n := d + 1) (Cardinal.natCast_le_aleph0.trans l)
    obtain ⟨a, n, e⟩ := r _ fun k => (s (w k)).2
    refine n (funext (Fintype.linearIndependent_iff.1 hw a (Subtype.ext ?_)))
    rw [← hs]
    exact funext fun g => integral_eq_zero_of_ae (e.mono fun ζ e => by simp [e])
  let b := Module.finBasis ℝ Λ.range
  let w (z) : Λ.range := Λ.rangeRestrict ⟨_, t φ v z⟩
  have cw : Continuous w := by
    refine continuous_induced_rng.2 (continuous_pi fun g => continuous_iff_continuousAt.2 fun z => ?_)
    have e (z) : (w z).1 g = ∫ ζ, φ ζ * g (ζ * z⁻¹) := by rw [← integral_mul_right_eq_self _ z]; simp [w, Λ]
    simp only [Function.comp, e]
    obtain ⟨C, hC⟩ := g.2.exists_bound_of_continuous g.continuous
    have c := IsCompact.mul g.2 (isCompact_closedBall z 1)
    refine continuousAt_of_dominated (.of_forall fun z => (li ⟨φ, v⟩).aestronglyMeasurable.mul (by fun_prop)) ?_
      ((((li ⟨φ, v⟩).integrableOn_isCompact c).integrable_indicator c.measurableSet).norm.mul_const C) (.of_forall fun ζ => by fun_prop)
    filter_upwards [closedBall_mem_nhds z one_pos] with y hy
    filter_upwards with ζ
    by_cases n : g (ζ * y⁻¹) = 0
    · have := (norm_nonneg _).trans (hC 1)
      simp only [n, mul_zero, norm_zero]; positivity
    · rw [indicator_of_mem (by simpa using mul_mem_mul (subset_tsupport g n) hy), norm_mul]
      gcongr; exact hC _
  have e (z) : ∀ᵐ ζ, φ (ζ * z) = ∑ k, b.repr (w z) k * (s (b k)).1 ζ := by
    have : Λ (⟨_, t φ v z⟩ - s (∑ k, b.repr (w z) k • b k)) = 0 := by rw [map_sub, hs, b.sum_repr]; exact sub_self _
    filter_upwards [ae_eq_zero_of_integral_mul_eq_zero (li _) (congrFun this)] with ζ e
    simpa [-Module.Basis.sum_repr, sub_eq_zero] using e
  have cb (k) : Continuous fun z => b.repr (w z) k := (b.coord k).continuous_of_finiteDimensional.comp cw
  have mφ := (m φ v).1
  have mb (k) := (m _ (s (b k)).2).1
  obtain ⟨ζ, e⟩ := ((Measure.ae_ae_comm (μ := volume) (p := fun z ζ => φ (ζ * z) = ∑ k, b.repr (w z) k * (s (b k)).1 ζ)
    (measurableSet_eq_fun (by fun_prop) (Finset.measurable_sum _ fun k _ =>
      (cb k).fst'.measurable.mul ((mb k).comp measurable_snd)))).1 (.of_forall e)).exists
  refine ⟨⟨fun z => ∑ k, b.repr (w (ζ⁻¹ * z)) k * (s (b k)).1 ζ,
    continuous_finsetSum _ fun k _ => ((cb k).comp (by fun_prop)).mul continuous_const⟩, ?_⟩
  filter_upwards [(measurePreserving_mul_left volume ζ⁻¹).quasiMeasurePreserving.ae e] with z e
  simpa using e

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/IntegerTraces/Defs.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Polynomial

class IntegerFacts : Prop where
  traces : IntegerTraces
  charpoly_pow {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {p j σ} : S.Good p → IsFrobMod p σ →
    ∀ h : σ ^ j ∈ k.fixingSubgroup, ∃ Q : ℤ[X], (S.ρ ⟨_, h⟩).charpoly = Q.map (Int.castRingHom _) ∧
      ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ ((p : ℝ) ^ β) ^ (j : ℕ)
  f_pow {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {p σ} : S.Good p → IsFrobMod p σ →
    ∀ j : ℕ, ∃ a : ℤ, S.f (σ ^ j) = a ∧ ∀ β, SmallTraces S.ρ β → |(a : ℝ)| ≤ S.r * ((p : ℝ) ^ β) ^ j
  induced {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {p σ} {I n : Type} [Fintype I] [Fintype n]
    [DecidableEq n] (g : I → GalQ) {A : Matrix n n ℚ_[ℓ]} : S.Good p → IsFrobMod p σ → (∀ j : ℕ, (A ^ j).trace = ∑ i, S.f (g i * σ ^ j * (g i)⁻¹)) →
      ∃ Q : ℤ[X], A.charpoly = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (p : ℝ) ^ β
  integral_of {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {M : Coefs ℓ} :
    M.IsModuleOfSystem S → M.IsIntegral M.f → M.Integral
  integral {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {M : Coefs ℓ} : M.IsModuleOfSystem S → M.t = 0 → M.Integral

end GaussianFoundations.SlidingFunctions
end

-- Motives/Readings/ExistenceClasses.lean
section
namespace GaussianFoundations.Motives
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace Readings

structure Rough (L : Lin) [World L] (ℓ : ℕ) where
  gate : ℕ → Gate ℕ (Fin ℓ) → Aut L
  gate_mul (γ δ) : ∀ᶠ n in atTop, gate n (γ * δ) = gate n γ * gate n δ
  up : ℕ → Finset ℕ → L.SubspaceFlag
  neutral (n T) : (up n T).In (Neutral ·)
  site : ℕ × ℕ ↪ Site
  on (n i) : (up n {i}).In (On (range fun j => site (i, j)) ·)
  gaussian (i) {f : ℝ → ℝ} (C : ℝ) : Continuous f → (∀ x, |f x| ≤ C * (x ^ 2 + 1)) →
    Tendsto (fun n => ∫ x, f x ∂(up n {i}).law) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1))
  add {T T'} : Disjoint T T' → Tendsto (fun n => (up n T + up n T').d2 (up n (T ∪ T'))) atTop (𝓝 0)
  same {γ : Gate ℕ (Fin ℓ)} {T T' : Finset ℕ} : (∀ x y, EqOn x y T ↔ EqOn (γ.1 x) (γ.1 y) T') →
    Tendsto (fun n => (gate n γ • up n T).d2 (up n T')) atTop (𝓝 0)

class HasRough : Prop where
  out {L : Lin} [World L] (B : Statement.BitPermutationGraphs L) (ℓ : ℕ) [Fact (1 < ℓ)] : Nonempty (Rough L ℓ)

class HasEntropy : Prop where
  out {L : Lin} [World L] {ℓ : ℕ} [Fact (1 < ℓ)] {I : Type} [Infinite I] (R : SitedCharts L ℓ I) {α β : Type} {k : _ → α} {k' : _ → β} {n n'} :
    Reads k n → Reads k' n' → (R.flag k).d2 (R.flag k') ≤ √(condEntropy k k') + √(condEntropy k' k)

end Readings

class ChargedBitReadingsExist : Prop where
  existsChargedWorld (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (C : ℝ),
    (∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)) ∧
      (Neutral : Class L).HasSwaps ∧ HasReadings L
  emb {L L' : Lin} [World L] [World L'] (φ : Emb L L') : (∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), φ (perm g X) = perm g (φ X)) →
    (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (φ X)) → HasReadings L → HasReadings L'
  limit {J : Type} {𝒰 : Ultrafilter J} {L : J → Lin} {c : J → ℝ} {L' : Lin} [∀ n, World (L n)] [World L'] :
    EquivariantLimit 𝒰 L c L' → (∀ n, HasReadings (L n)) → HasReadings L'

end GaussianFoundations.Motives
end


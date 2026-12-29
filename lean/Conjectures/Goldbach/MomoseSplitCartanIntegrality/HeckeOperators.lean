import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.OddPrimitives
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeDuality
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeOperators in the Goldbach archive (Apache-2.0).

section CuspOperatorsPrime

/-!
Prime Hecke operators on sequences. Slot i represents a_(i+1), including
slot 0 for a₁. At the level prime only the first term survives.
-/

noncomputable section

open PrincipalPart

namespace CuspOperators

def weight (p q : ℕ) : ℕ := if q = p then 0 else q

theorem weight_level (p : ℕ) : weight p p = 0 := by simp [weight]

/-- Extension by zero along i ↦ q(i+1)-1. -/
def down {A : Type*} [Zero A] (q : ℕ) (a : ℕ → A) (i : ℕ) : A :=
  if q ∣ i + 1 then a ((i + 1) / q - 1) else 0

theorem index_of_dvd {q i : ℕ} [NeZero q] (hd : q ∣ i + 1) :
    ∃ j, i = upIndex q j := by
  obtain ⟨j, hj⟩ := hd
  cases j with
  | zero => simp at hj
  | succ j => exact ⟨j, Nat.succ.inj (hj.trans (upIndex_succ q j).symm)⟩

theorem down_upIndex {A : Type*} [Zero A] (q : ℕ) [NeZero q] (a : ℕ → A) (i : ℕ) :
    down q a (upIndex q i) = a i := by
  rw [down, upIndex_succ, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (NeZero.pos q), Nat.add_sub_cancel]

theorem upIndex_comp (q r i : ℕ) [NeZero r] :
    upIndex q (upIndex r i) = upIndex (q * r) i := by
  unfold upIndex
  rw [Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos r) (Nat.succ_pos i)), Nat.mul_assoc]

variable {A : Type*} [AddCommMonoid A]

def primeSeq (p q : ℕ) (a : ℕ → A) (i : ℕ) : A :=
  a (upIndex q i) + weight p q • down q a i

theorem primeSeq_level (p : ℕ) (a : ℕ → A) : primeSeq p p a = up p a := by
  funext i
  rw [primeSeq, weight_level, zero_smul, add_zero, up]

theorem primeSeq_add (p q : ℕ) (a b : ℕ → A) :
    primeSeq p q (a + b) = primeSeq p q a + primeSeq p q b := by
  funext i
  by_cases h : q ∣ i + 1
  · simp only [primeSeq, down, ite_eq_left h, Pi.add_apply, smul_add]
    ac_rfl
  · simp only [primeSeq, down, ite_eq_right h, Pi.add_apply, smul_zero, add_zero]

theorem primeSeq_smul {R : Type*} [Semiring R] [Module R A] (p q : ℕ) (c : R) (a : ℕ → A) :
    primeSeq p q (c • a) = c • primeSeq p q a := by
  funext i
  by_cases h : q ∣ i + 1
  · simp only [primeSeq, down, ite_eq_left h, Pi.smul_apply, smul_add]
    rw [smul_comm (weight p q) c]
  · simp only [primeSeq, down, ite_eq_right h, Pi.smul_apply, smul_zero, add_zero]

private theorem down_mul (q r : ℕ) [NeZero q] (a : ℕ → A) (i : ℕ) :
    down q (down r a) i = down (q * r) a i := by
  by_cases h : q ∣ i + 1
  · obtain ⟨j, rfl⟩ := index_of_dvd h
    rw [down_upIndex]
    simp only [down, upIndex_succ, mul_dvd_mul_iff_left (NeZero.ne q),
      Nat.mul_div_mul_left _ _ (NeZero.pos q)]
  · have hn : ¬ q * r ∣ i + 1 := fun hd => h (dvd_trans (dvd_mul_right q r) hd)
    simp only [down, ite_eq_right h, ite_eq_right hn]

private theorem down_primeSeq {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (p : ℕ) (a : ℕ → A) (i : ℕ) :
    down q (primeSeq p r a) i =
      down q a (upIndex r i) + weight p r • down (q * r) a i := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  rw [← down_mul]
  by_cases h : q ∣ i + 1
  · obtain ⟨j, rfl⟩ := index_of_dvd h
    have he : upIndex r (upIndex q j) = upIndex q (upIndex r j) := by
      rw [upIndex_comp, upIndex_comp, Nat.mul_comm]
    rw [down_upIndex, down_upIndex, he, down_upIndex, primeSeq]
  · have hn : ¬ q ∣ upIndex r i + 1 := by
      rw [upIndex_succ, hq.dvd_mul]
      exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hd.resolve_right h))
    simp only [down, ite_eq_right h, ite_eq_right hn, smul_zero, add_zero]

theorem primeSeq_comm (p : ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (a : ℕ → A) :
    primeSeq p q (primeSeq p r a) = primeSeq p r (primeSeq p q a) := by
  by_cases h : q = r
  · subst r
    rfl
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  funext i
  change primeSeq p r a (upIndex q i) + weight p q • down q (primeSeq p r a) i =
    primeSeq p q a (upIndex r i) + weight p r • down r (primeSeq p q a) i
  rw [down_primeSeq hq hr h, down_primeSeq hr hq (Ne.symm h)]
  simp only [primeSeq, upIndex_comp, Nat.mul_comm r q, smul_add]
  rw [smul_comm (weight p q) (weight p r)]
  exact add_add_add_comm _ _ _ _

/-- The divisor-sum formula used by OddPrimitive and ColemanLog.
The row for the prime q has index q-1. -/
theorem primeSeq_hecke {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : ℕ → A) (i : ℕ) :
    primeSeq p q a i =
      ∑ d ∈ (Nat.gcd (q - 1 + 1) (i + 1)).divisors.filter (fun d => ¬ p ∣ d),
        d • a ((q - 1 + 1) * (i + 1) / d ^ 2 - 1) := by
  by_cases he : q = p
  · subst q
    rw [primeSeq_level, hecke_level_apply hp]
  have hnd : ¬ p ∣ q := fun hd => he ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
  have hg : Nat.gcd q (i + 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hq.pos).ne'
  rw [Nat.sub_add_cancel hq.pos]
  by_cases hd : q ∣ i + 1
  · have hs : (Nat.gcd q (i + 1)).divisors.filter (fun d => ¬ p ∣ d) = {1, q} := by
      ext d
      rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => (Nat.dvd_prime hq).mp (dvd_trans h.1.1 (Nat.gcd_dvd_left _ _))
      · rintro (rfl | rfl)
        · exact ⟨⟨one_dvd _, hg⟩, hp.not_dvd_one⟩
        · exact ⟨⟨Nat.dvd_gcd (dvd_refl _) hd, hg⟩, hnd⟩
    rw [hs, Finset.sum_pair hq.ne_one.symm, one_pow, Nat.div_one, one_smul,
      pow_two, Nat.mul_div_mul_left _ _ hq.pos, primeSeq, weight, ite_eq_right he, down, ite_eq_left hd,
      upIndex]
  · have hs : (Nat.gcd q (i + 1)).divisors.filter (fun d => ¬ p ∣ d) = {1} := by
      ext d
      rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h, _⟩, _⟩
        rcases (Nat.dvd_prime hq).mp (dvd_trans h (Nat.gcd_dvd_left _ _)) with e | e
        · exact e
        · subst d
          exact (hd (dvd_trans h (Nat.gcd_dvd_right _ _))).elim
      · rintro rfl
        exact ⟨⟨one_dvd _, hg⟩, hp.not_dvd_one⟩
    simp only [hs, Finset.sum_singleton, one_pow, Nat.div_one, one_smul, primeSeq,
      down, ite_eq_right hd, smul_zero, add_zero, upIndex]

end CuspOperators

end
end CuspOperatorsPrime

section CuspOperatorsTranspose

/-!
Transpose a weight-zero trace on principal parts. The two reindexings are
an embedding and a restriction of a finitely supported row. No bound on
the pole of the trace is needed.
-/

noncomputable section

open scoped LaurentSeries
open PrincipalPart

namespace CuspOperators

/-- The principal part of g = S_q f, with the level prime included. -/
def Formula (p q : ℕ) (f g : ℚ⸨X⸩) : Prop :=
  ∀ i, pp g i = down q (pp f) i + weight p q • pp f (upIndex q i)

/-- The witness g need only be specified on the test set. -/
def Stable (p : ℕ) (F : Set ℚ⸨X⸩) : Prop :=
  ∀ q : ℕ, q.Prime → ∀ f ∈ F, ∃ g ∈ F, Formula p q f g

variable {p q : ℕ} {f g : ℚ⸨X⸩} {F : Set ℚ⸨X⸩}

theorem formula_good (hne : q ≠ p) :
    Formula p q f g ↔ ∀ i, pp g i =
      (if q ∣ i + 1 then pp f ((i + 1) / q - 1) else 0) +
        q * pp f (upIndex q i) := by
  simp only [Formula, down, weight, ite_eq_right hne, nsmul_eq_mul]

theorem pp_dilate (q : ℕ) [NeZero q] (f : ℚ⸨X⸩) (i : ℕ) :
    pp (dilate q f) i = down q (pp f) i := by
  by_cases hd : q ∣ i + 1
  · obtain ⟨j, rfl⟩ := index_of_dvd hd
    rw [pp_dilate_upIndex, down_upIndex]
  · rw [down, ite_eq_right hd, pp_apply]
    exact coeff_dilate_zero (by simpa only [dvd_neg, Int.natCast_dvd_natCast] using hd)

theorem formula_level [NeZero p] :
    Formula p p f g ↔ pp g = pp (dilate p f) := by
  simp only [Formula, weight_level, zero_smul, add_zero, Finsupp.ext_iff, pp_dilate]

section Rows

variable (p q) [NeZero q]

private def shift : ℕ ↪ ℕ := ⟨upIndex q, upIndex_injective q⟩

private theorem outside {i : ℕ} (hd : ¬ q ∣ i + 1) : i ∉ Set.range (upIndex q) := by
  rintro ⟨j, rfl⟩
  exact hd ⟨j + 1, upIndex_succ q j⟩

private def row (c : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  Finsupp.embDomain (shift q) c +
    weight p q • Finsupp.comapDomain (upIndex q) c (upIndex_injective q).injOn

private theorem row_apply (c : ℕ →₀ ℚ) (i : ℕ) :
    row p q c i = down q c i + weight p q • c (upIndex q i) := by
  rw [row, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.comapDomain_apply]
  apply congrArg (· + weight p q • c (upIndex q i))
  by_cases hd : q ∣ i + 1
  · obtain ⟨j, rfl⟩ := index_of_dvd hd
    rw [down_upIndex]
    exact Finsupp.embDomain_apply_self (shift q) c j
  · rw [down, ite_eq_right hd]
    exact Finsupp.embDomain_of_notMem_range (shift q) c i (outside q hd)

private theorem row_add (c d : ℕ →₀ ℚ) :
    row p q (c + d) = row p q c + row p q d := by
  unfold row
  rw [Finsupp.embDomain_add, Finsupp.comapDomain_add_of_injective (upIndex_injective q),
    smul_add]
  exact add_add_add_comm _ _ _ _

private theorem transpose_row {K : Type*} [Field K] [CharZero K] (a : ℕ → K) (c : ℕ →₀ ℚ) :
    Finsupp.linearCombination ℚ a (row p q c) =
      Finsupp.linearCombination ℚ (primeSeq p q a) c := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [row, Finsupp.embDomain_zero, Finsupp.comapDomain_zero,
      smul_zero, add_zero, map_zero]
  | add c d hc hd => rw [row_add, map_add, map_add, hc, hd]
  | single i c =>
    simp only [row, map_add, map_nsmul, Finsupp.embDomain_single,
      Finsupp.linearCombination_single, primeSeq, smul_add]
    apply congrArg (fun z => c • a (upIndex q i) + z)
    by_cases hd : q ∣ i + 1
    · obtain ⟨j, rfl⟩ := index_of_dvd hd
      rw [Finsupp.comapDomain_single, Finsupp.linearCombination_single, down_upIndex,
        smul_comm (weight p q) c]
    · rw [Finsupp.comapDomain_single_of_notMem_range (outside q hd), map_zero,
        down, ite_eq_right hd, smul_zero, smul_zero]

end Rows

variable {K : Type*} [Field K] [CharZero K]

theorem Formula.pair_eq [NeZero q] (h : Formula p q f g) (a : ℕ → K) :
    pair g a = pair f (primeSeq p q a) := by
  have he : pp g = row p q (pp f) := Finsupp.ext fun i => (h i).trans (row_apply p q _ i).symm
  rw [pair_eq_linearCombination, pair_eq_linearCombination, he, transpose_row]

theorem Stable.mem (h : Stable p F) (hq : q.Prime) {a : ℕ → K}
    (ha : a ∈ orthogonal F K) : primeSeq p q a ∈ orthogonal F K := by
  have : NeZero q := ⟨hq.ne_zero⟩
  refine mem_orthogonal.mpr fun f hf => ?_
  obtain ⟨g, hg, he⟩ := h q hq f hf
  rw [← he.pair_eq a]
  exact mem_orthogonal.mp ha g hg

namespace Stable

variable (h : Stable p F) (K)

def prime (q : Nat.Primes) : Module.End K (orthogonal F K) where
  toFun a := ⟨primeSeq p q.val a.val, h.mem q.property a.property⟩
  map_add' a b := Subtype.ext (primeSeq_add p q.val a.val b.val)
  map_smul' c a := Subtype.ext (primeSeq_smul p q.val c a.val)

theorem prime_apply (q : Nat.Primes) (a : orthogonal F K) :
    (h.prime K q a).val = primeSeq p q.val a.val := rfl

theorem prime_comm (q r : Nat.Primes) : Commute (h.prime K q) (h.prime K r) := by
  apply LinearMap.ext
  intro a
  exact Subtype.ext (primeSeq_comm p q.property r.property a.val)

end Stable
end CuspOperators

end
end CuspOperatorsTranspose

section CuspOperatorsWords

/-!
Finite prime words act from left to right. The empty word detects a₁.
To detect a_(i+1), write i+1 = q(k+1) and apply the induction hypothesis
at k to T_q a. Its possible extra term has index at most k.
-/

noncomputable section

open scoped LaurentSeries
open PrincipalPart

namespace CuspOperators

abbrev Word := List Nat.Primes

namespace Stable

variable {p : ℕ} {F : Set ℚ⸨X⸩} (h : Stable p F) (K : Type*) [Field K] [CharZero K]

/-- The word [q₁, ..., qₖ] acts by T_(qₖ) ⋯ T_(q₁). -/
def word (w : Word) : Module.End K (orthogonal F K) :=
  w.foldr (fun q T => T * h.prime K q) 1

@[simp] theorem word_nil : h.word K [] = 1 := rfl

theorem word_cons (q : Nat.Primes) (w : Word) :
    h.word K (q :: w) = h.word K w * h.prime K q := rfl

@[simp] theorem word_cons_apply (q : Nat.Primes) (w : Word) (a : orthogonal F K) :
    h.word K (q :: w) a = h.word K w (h.prime K q a) := rfl

theorem word_append (v w : Word) : h.word K (v ++ w) = h.word K w * h.word K v := by
  induction v with
  | nil => rw [List.nil_append, word_nil, mul_one]
  | cons q v ih => rw [List.cons_append, word_cons, word_cons, ih, mul_assoc]

theorem prime_word_comm (q : Nat.Primes) (w : Word) :
    Commute (h.prime K q) (h.word K w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons r w ih => exact ih.mul_right (h.prime_comm K q r)

theorem word_comm (v w : Word) : Commute (h.word K v) (h.word K w) := by
  induction v with
  | nil => exact Commute.one_left _
  | cons q v ih => exact ih.mul_left (h.prime_word_comm K q w)

/-- The only scalar functional required in the duality argument is a₁. -/
def firstAfter (w : Word) : Module.Dual K (orthogonal F K) :=
  (coeff F K 0).comp (h.word K w)

theorem firstAfter_apply (w : Word) (a : orthogonal F K) :
    h.firstAfter K w a = (h.word K w a).val 0 := rfl

theorem coeff_zero (i : ℕ) (a : orthogonal F K) (ha : ∀ w, h.firstAfter K w a = 0) :
    a.val i = 0 := by
  induction i using Nat.strong_induction_on generalizing a with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      exact ha []
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show i + 1 ≠ 1 by omega)
    have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨k, hk⟩ := index_of_dvd hd
    have hki : k < i := by
      have he : i + 1 = q * (k + 1) := by rw [hk, upIndex_succ]
      have hle := Nat.mul_le_mul_right (k + 1) hq.two_le
      omega
    have ht := ih k hki (h.prime K ⟨q, hq⟩ a) (fun w => ha (⟨q, hq⟩ :: w))
    change a.val (upIndex q k) + weight p q • down q a.val k = 0 at ht
    have hz : down q a.val k = 0 := by
      unfold down
      split
      · have hle := Nat.div_le_self (k + 1) q
        exact ih ((k + 1) / q - 1) (by omega) a ha
      · rfl
    rw [hz, smul_zero, add_zero, ← hk] at ht
    exact ht

theorem detect (a : orthogonal F K) (ha : ∀ w, h.firstAfter K w a = 0) : a = 0 :=
  PrincipalPart.detect a fun i => h.coeff_zero K i a ha

theorem detect_iff (a : orthogonal F K) :
    (∀ w, (h.word K w a).val 0 = 0) ↔ a = 0 := by
  refine ⟨h.detect K a, ?_⟩
  rintro rfl w
  exact map_zero (h.firstAfter K w)

end Stable
end CuspOperators

end
end CuspOperatorsWords

section CuspOperatorsBaseChange

/-!
The rational action and its coefficientwise scalar extensions. The maps
to sequences and power series have the same zero-based indexing.
-/

noncomputable section

open scoped LaurentSeries TensorProduct
open PrincipalPart

namespace CuspOperators

section Expansions

variable (F : Set ℚ⸨X⸩) (K : Type*) [Field K] [CharZero K]

def sequence : (K ⊗[ℚ] (orthogonal F ℚ)) →ₗ[K] (ℕ → K) :=
  (orthogonal F K).subtype.comp (baseChange F K)

theorem sequence_injective : Function.Injective (sequence F K) :=
  fun _ _ he => baseChange_injective F K (Subtype.ext he)

def qexp : (K ⊗[ℚ] (orthogonal F ℚ)) →ₗ[K] PowerSeries K where
  toFun v := PowerSeries.mk (sequence F K v)
  map_add' u v := by
    ext i
    simp only [PowerSeries.coeff_mk, map_add, Pi.add_apply]
  map_smul' c v := by
    ext i
    simp only [PowerSeries.coeff_mk, map_smul, Pi.smul_apply, RingHom.id_apply]

@[simp] theorem coeff_qexp (v : K ⊗[ℚ] (orthogonal F ℚ)) (i : ℕ) :
    PowerSeries.coeff i (qexp F K v) = sequence F K v i := PowerSeries.coeff_mk _ _

theorem qexp_injective : Function.Injective (qexp F K) := by
  intro u v he
  apply sequence_injective F K
  funext i
  rw [← coeff_qexp, ← coeff_qexp, he]

end Expansions

namespace Stable

variable {p : ℕ} {F : Set ℚ⸨X⸩} (h : Stable p F)
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

theorem mapCoeffs_prime (φ : K →ₗ[ℚ] L) (q : Nat.Primes) (a : orthogonal F K) :
    mapCoeffs F φ (h.prime K q a) = h.prime L q (mapCoeffs F φ a) := by
  apply Subtype.ext
  funext i
  change φ (primeSeq p q.val a.val i) = primeSeq p q.val (fun j => φ (a.val j)) i
  by_cases hd : q.val ∣ i + 1
  · simp only [primeSeq, down, ite_eq_left hd, map_add, map_nsmul]
  · simp only [primeSeq, down, ite_eq_right hd, smul_zero, add_zero]

theorem mapCoeffs_word (φ : K →ₗ[ℚ] L) (w : Word) (a : orthogonal F K) :
    mapCoeffs F φ (h.word K w a) = h.word L w (mapCoeffs F φ a) := by
  induction w generalizing a with
  | nil => rfl
  | cons q w ih => rw [word_cons_apply, word_cons_apply, ih, h.mapCoeffs_prime]

theorem baseChange_word (w : Word) (v : K ⊗[ℚ] (orthogonal F ℚ)) :
    baseChange F K ((h.word ℚ w).baseChange K v) = h.word K w (baseChange F K v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c a =>
    rw [LinearMap.baseChange_tmul]
    change c • mapCoeffs F (Algebra.linearMap ℚ K) (h.word ℚ w a) =
      h.word K w (c • mapCoeffs F (Algebra.linearMap ℚ K) a)
    rw [h.mapCoeffs_word, map_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem sequence_word (w : Word) (v : K ⊗[ℚ] (orthogonal F ℚ)) :
    sequence F K ((h.word ℚ w).baseChange K v) = (h.word K w (baseChange F K v)).val :=
  congrArg Subtype.val (h.baseChange_word w v)

theorem sequence_prime (q : Nat.Primes) (v : K ⊗[ℚ] (orthogonal F ℚ)) :
    sequence F K ((h.prime ℚ q).baseChange K v) = primeSeq p q.val (sequence F K v) := by
  have he := h.sequence_word [q] v
  rw [word_cons, word_nil, one_mul, word_cons, word_nil, one_mul] at he
  exact he

theorem sequence_odd {ℓ : ℕ} [Fact ℓ.Prime] (hp : p.Prime) (q : Nat.Primes)
    (v : ℚ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :
    sequence F ℚ_[ℓ] ((h.prime ℚ q).baseChange ℚ_[ℓ] v) =
      OddPrimitive.hecke p (sequence F ℚ_[ℓ] v) (q.val - 1) := by
  rw [h.sequence_prime]
  exact funext (primeSeq_hecke hp q.property _)

end Stable
end CuspOperators

end
end CuspOperatorsBaseChange

section CuspOperatorsAssembly

/-!
The word algebra and the duality system of HeckeDualAssembly. Relations
can be tested after taking coefficients over the weight field. On divisors
the order of composition is reversed.
-/

noncomputable section

open scoped LaurentSeries TensorProduct
open PrincipalPart

namespace CuspOperators

/-- The transpose of [q₁, ..., qₖ] on divisors is C_(q₁) ⋯ C_(qₖ). -/
def onDivisors {D : Type*} (C : Nat.Primes → D → D) (w : Word) (d : D) : D :=
  w.foldr C d

theorem onDivisors_closed {D : Type*} {P : D → Prop} {C : Nat.Primes → D → D}
    (hc : ∀ d, P d → ∀ q, P (C q d)) (d : D) (hd : P d) (w : Word) :
    P (onDivisors C w d) := by
  induction w with
  | nil => exact hd
  | cons q w ih => exact hc _ ih q

namespace Stable

variable {p c : ℕ} {F : Set ℚ⸨X⸩} (h : Stable p F)

/-- Use this system directly when the relation theorem takes a HeckeDual.ActionSystem. -/
def algebra : Subalgebra ℚ (Module.End ℚ (orthogonal F ℚ)) :=
  Algebra.adjoin ℚ (Set.range (h.word ℚ))

instance algebra_comm : IsMulCommutative h.algebra :=
  Algebra.isMulCommutative_adjoin ℚ (s := Set.range (h.word ℚ)) (by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ _
    exact h.word_comm ℚ v w)

open scoped IsMulCommutative in
private abbrev commutingRing (A : Type*) [Ring A] [IsMulCommutative A] : CommRing A :=
  inferInstance

instance algebraCommRing : CommRing h.algebra :=
  @commutingRing h.algebra
    (Subalgebra.toRing (R := ℚ) (A := Module.End ℚ (orthogonal F ℚ)) h.algebra)
    h.algebra_comm

instance algebraRat : Algebra ℚ h.algebra := Subalgebra.algebra h.algebra

def system (hF : HasPoles F c) : HeckeDual.ActionSystem Word h.algebra (orthogonal F ℚ) :=
  letI := hF.finiteDimensional ℚ
  let T : Word → h.algebra := fun w =>
    ⟨h.word ℚ w, Algebra.subset_adjoin (Set.mem_range_self w)⟩
  HeckeDual.ActionSystem.ofCoefficients h.algebra.val Subtype.val_injective T
    (coeff F ℚ 0) (h.firstAfter ℚ) (fun _ _ => rfl) (h.detect ℚ)

theorem system_act (hF : HasPoles F c) (w : Word) :
    (h.system hF).act ((h.system hF).T w) = h.word ℚ w := rfl

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem system_actK (hF : HasPoles F c) (w : Word) :
    (h.system hF).actK K ((h.system hF).T w) = (h.word ℚ w).baseChange K := rfl

theorem relations_iff (hF : HasPoles F c) (ω : K ⊗[ℚ] (orthogonal F ℚ)) (Z : Word → V) :
    (h.system hF).Relations ω Z ↔
      ∀ (s : Finset Word) (a : Word → K),
        (∑ w ∈ s, a w • h.word K w (baseChange F K ω)) = 0 ↔
        (∑ w ∈ s, a w ⊗ₜ[ℚ] Z w) = 0 := by
  unfold HeckeDual.ActionSystem.Relations
  refine forall_congr' fun s => forall_congr' fun a => ?_
  rw [← (baseChange_injective F K).eq_iff, map_sum, map_zero]
  simp only [map_smul, h.system_actK, h.baseChange_word]

theorem pair_word {D : Type*} [AddCommGroup D] {P : D → Prop} {C : Nat.Primes → D → D}
    (J : D →+ Module.Dual K (K ⊗[ℚ] (orthogonal F ℚ)))
    (hc : ∀ d, P d → ∀ q, P (C q d))
    (hp : ∀ d, P d → ∀ q v, J (C q d) v = J d ((h.prime ℚ q).baseChange K v))
    (d : D) (hd : P d) (w : Word) (v : K ⊗[ℚ] (orthogonal F ℚ)) :
    J (onDivisors C w d) v = J d ((h.word ℚ w).baseChange K v) := by
  induction w generalizing v with
  | nil =>
    change J d v = _
    rw [word_nil, LinearMap.baseChange_one, one_apply_eq_self]
  | cons q w ih =>
    change J (C q (onDivisors C w d)) v = _
    rw [hp _ (onDivisors_closed hc d hd w), ih, word_cons, LinearMap.baseChange_mul,
      mul_apply_eq_comp]

/-- Specialize HeckeDual.assemble using only prime-level inputs on the
divisor side. The integral combination is uniform in the divisor. -/
theorem assemble (hF : HasPoles F c) (L : Type*) [Field L] [CharZero L] [Algebra K L]
    [IsScalarTower ℚ K L] (D : Type*) [AddCommGroup D]
    (ω : K ⊗[ℚ] (orthogonal F ℚ)) (hω : ω ≠ 0) (Z : Word → V)
    (hrel : (h.system hF).Relations ω Z) :
    ∃ (s : Finset Word) (b : Word → ℤ),
      (∑ w ∈ s, b w • h.word ℚ w) ≠ 0 ∧
      (∃ η : orthogonal F ℚ, (∑ w ∈ s, b w • h.word ℚ w) η ≠ 0) ∧
      ∀ (P : D → Prop) (C : Nat.Primes → D → D)
        (J : D →+ Module.Dual L (L ⊗[ℚ] (orthogonal F ℚ))),
        (∀ d, P d → ∀ q, P (C q d)) →
        (∀ d, P d → ∀ q v, J (C q d) v = J d ((h.prime ℚ q).baseChange L v)) →
        (∀ d, P d → J d (HeckeDual.liftWeight L ω) = 0) →
        ∀ d, P d → ∀ v, J (∑ w ∈ s, b w • onDivisors C w d) v = 0 := by
  letI := hF.finiteDimensional ℚ
  obtain ⟨s, b, hn, he, hall⟩ := HeckeDual.assemble L D (h.word ℚ) (h.word_comm ℚ)
    (coeff F ℚ 0) (h.firstAfter ℚ) (fun _ _ => rfl) (h.detect ℚ) ω hω Z hrel
  refine ⟨s, b, hn, he, ?_⟩
  intro P C J hc hp hv
  exact hall P (onDivisors C) J (onDivisors_closed hc) (h.pair_word J hc hp) hv

end Stable
end CuspOperators

end
end CuspOperatorsAssembly

section CuspOperatorsColeman

/-!
The divisor action in HeckeDualAssembly at a nonarchimedean place.
Prime q on differentials and on the disk uses row q-1 on both sides.
-/

noncomputable section

open scoped LaurentSeries TensorProduct IsMulCommutative
open PrincipalPart ColemanLog

namespace CuspOperators

variable {F : Set ℚ⸨X⸩} {c : ℕ}

theorem sequence_liftWeight {K : Type*} [Field K] [CharZero K]
    (L : Type*) [Field L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L]
    (v : K ⊗[ℚ] (orthogonal F ℚ)) (i : ℕ) :
    sequence F L (HeckeDual.liftWeight L v) i = algebraMap K L (sequence F K v i) := by
  induction v using TensorProduct.inductionOn with
  | tmul a u =>
    rw [HeckeDual.liftWeight_tmul]
    change algebraMap K L a * (u.val i : L) = algebraMap K L (a * (u.val i : K))
    rw [map_mul, map_ratCast]
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]

/-- Integer triangular elimination bounds the coefficients over ℂ_ℓ as well. -/
theorem sequence_bounded {L : Type*} [NormedField L] [CharZero L] [IsUltrametricDist L]
    (hF : HasPoles F c) (v : L ⊗[ℚ] (orthogonal F ℚ)) :
    ∃ B : ℝ, ∀ i, ‖sequence F L v i‖ ≤ B := by
  let a := baseChange F L v
  let B := ∑ i ∈ Finset.range c, ‖a.val i‖
  refine ⟨B, hF.propagate a.property (fun x => ‖x‖ ≤ B) ?_ ?_ ?_ ?_⟩
  · rw [norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  · intro z x hx
    rw [zsmul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one L z)).trans hx
  · intro i hi
    exact Finset.single_le_sum (f := fun j => ‖a.val j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hi)

def diskPairing (hF : HasPoles F c) (ℓ : ℕ) [Fact ℓ.Prime] :
    Divisor ℓ →+ Module.Dual ℂ_[ℓ] (ℂ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :=
  integral (sequence F ℂ_[ℓ]) (sequence_bounded hF)

variable {ℓ : ℕ} [Fact ℓ.Prime]

def diskPrime (p : ℕ) (q : Nat.Primes) : Divisor ℓ → Divisor ℓ :=
  heckeDivisor p (q.val - 1)

theorem liftWeight_coeffs (ω : ℚ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) (G : PowerSeries ℤ_[ℓ])
    (he : sequence F ℚ_[ℓ] ω = fun i => PadicInt.Coe.ringHom (PowerSeries.coeff i G)) :
    sequence F ℂ_[ℓ] (HeckeDual.liftWeight ℂ_[ℓ] ω) = coeffs G := by
  funext i
  rw [sequence_liftWeight, he]
  rfl

namespace Stable

variable {p : ℕ} (h : Stable p F)

theorem integral_prime (hF : HasPoles F c) (hp : p.Prime) (d : Divisor ℓ) (q : Nat.Primes)
    (v : ℂ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :
    diskPairing hF ℓ (diskPrime p q d) v =
      diskPairing hF ℓ d ((h.prime ℚ q).baseChange ℂ_[ℓ] v) := by
  refine integral_hecke (sequence F ℂ_[ℓ]) (sequence_bounded hF) p (q.val - 1)
    ((h.prime ℚ q).baseChange ℂ_[ℓ]) ?_ d v
  intro u
  rw [h.sequence_prime]
  exact funext (primeSeq_hecke hp q.property _)

/-- The remaining geometric input is a class of divisors closed under the
prime images and a product identity on that class for the chosen unit. -/
theorem assemble_coleman {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hF : HasPoles F c) (hp : p.Prime) (ω : ℚ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) (hω : ω ≠ 0)
    (Z : Word → V) (hrel : (h.system hF).Relations ω Z)
    {G : PowerSeries ℤ_[ℓ]} (hG : PowerSeries.constantCoeff G = 1)
    (he : sequence F ℚ_[ℓ] ω = fun i =>
      PadicInt.Coe.ringHom (PowerSeries.coeff i (YapNorm.logDerivative G))) :
    ∃ (s : Finset Word) (b : Word → ℤ),
      (∑ w ∈ s, b w • h.word ℚ w) ≠ 0 ∧
      (∃ η : orthogonal F ℚ, (∑ w ∈ s, b w • h.word ℚ w) η ≠ 0) ∧
      ∀ P : Divisor ℓ → Prop,
        (∀ d, P d → ∀ q, P (diskPrime p q d)) →
        (∀ d, P d → (∏ x ∈ d.support, YapNorm.value G x.val ^ d x) = 1) →
        ∀ d, P d → ∀ v, diskPairing hF ℓ (∑ w ∈ s, b w • onDivisors (diskPrime p) w d) v = 0 := by
  obtain ⟨s, b, hn, ha, hall⟩ := h.assemble hF ℂ_[ℓ] (Divisor ℓ) ω hω Z hrel
  refine ⟨s, b, hn, ha, ?_⟩
  intro P hc hprod
  refine hall P (diskPrime p) (diskPairing hF ℓ) hc (fun d _ => h.integral_prime hF hp d) ?_
  intro d hd
  exact integral_zero_of_prod (sequence F ℂ_[ℓ]) (sequence_bounded hF) hG
    (HeckeDual.liftWeight ℂ_[ℓ] ω) (liftWeight_coeffs ω _ he) d (hprod d hd)

end Stable
end CuspOperators

end
end CuspOperatorsColeman

section CuspOperators

/-!
Pass from weight-zero operators on the affine ring of a two-cusp field
to the commuting system on the orthogonal sequences.
-/

noncomputable section

open CuspField PrincipalPart

namespace CuspOperators

variable {p : ℕ} [NeZero p] {K : Type*} [Field K] [Algebra ℚ K] (D : Model p K)

/-- Only the image of each affine test and the principal part there are used. -/
theorem stable_of_affine (S : Nat.Primes → K →ₗ[ℚ] K)
    (hS : ∀ q z, z ∈ D.o.affineRing →
      S q z ∈ D.o.affineRing ∧ Formula p q.val (D.e z) (D.e (S q z))) :
    Stable p D.tests := by
  intro q hq f hf
  obtain ⟨z, hz, rfl⟩ := D.mem_tests.mp hf
  obtain ⟨ha, he⟩ := hS ⟨q, hq⟩ z hz
  exact ⟨D.e (S ⟨q, hq⟩ z), D.mem_tests.mpr ⟨_, ha, rfl⟩, he⟩

theorem prime_level_involution (r : Relation p D.x D.y) (h : Stable p D.tests)
    (hp : p.Prime) {L : Type*} [Field L] [CharZero L] (a : orthogonal D.tests L) :
    h.prime L ⟨p, hp⟩ (h.prime L ⟨p, hp⟩ a) = a := by
  apply Subtype.ext
  change primeSeq p p (primeSeq p p a.val) = a.val
  rw [primeSeq_level, primeSeq_level]
  exact D.up_involution r a.property

end CuspOperators

end
end CuspOperators

import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreExact
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Membership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Periodic
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RotateTrace

noncomputable section
open scoped Classical
namespace ACG

namespace RotateTrace

variable {A : Type} [DecidableEq A]

private abbrev Boundary (N : A → A → Prop) (S : Finset A) (n : ℕ) :=
  {w : List A // w.length = n ∧ w.toFinset = S ∧ closed N w}

private def rot (N : A → A → Prop) (S : Finset A) (n : ℕ) (i : ℕ) (w : Boundary N S n) :
    Boundary N S n :=
  ⟨w.val.rotate i, (List.length_rotate ..).trans w.property.1,
    (CoreWords.rotate_finset ..).trans w.property.2.1, CoreWords.closed_rotate w.property.2.2 i⟩

private def restrictTrace (K : Type) [Field K] (N : A → A → Prop) (S : Finset A) (n : ℕ) :
    CoreTrace K N S n →ₗ[K] invariant K n (rot N S n) :=
  LinearMap.codRestrict _
    ((LinearMap.funLeft K K (Subtype.val : Boundary N S n → List A)).comp
      (CoreTrace K N S n).subtype)
    (fun f => mem_invariant.mpr fun w => (mem_coreTrace.mp f.property).2.2 w.val)

variable {N : A → A → Prop} {S : Finset A} {n : ℕ}

private theorem extend (K : Type) [Field K] (hn : 0 < n)
    (b : invariant K n (rot N S n)) :
    ∃ f : List A → K, exactSupport n S f ∧ sing n f ∧
      ∀ w : Boundary N S n, f w.val = b.val w := by
  let P (w : List A) := w.length = n ∧ w.toFinset = S ∧ closed N w
  let f (w : List A) := if h : P w then b.val ⟨w, h⟩ else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w h
    by_cases hw : P w
    · exact ⟨hw.1, hw.2.1⟩
    · exact False.elim (h (dite_eq_right hw))
  · intro w
    by_cases hw : P w
    · let u : Boundary N S n := ⟨w, hw⟩
      have hr : P (w.rotate 1) := (rot N S n 1 u).property
      dsimp only [f]
      rw [dite_eq_left hw, dite_eq_left hr]
      exact mem_invariant.mp b.property u
    · have hr : ¬ P (w.rotate 1) := by
        intro h
        have hl := (List.length_rotate w 1).symm.trans h.1
        have hc := CoreWords.closed_rotate h.2.2 (n - 1)
        rw [List.rotate_rotate, show 1 + (n - 1) = w.length by omega, List.rotate_length] at hc
        exact hw ⟨hl, (CoreWords.rotate_finset w 1).symm.trans h.2.1, hc⟩
      dsimp only [f]
      rw [dite_eq_right hw, dite_eq_right hr, mul_zero]
  · intro w
    exact dite_eq_left w.property

variable [Fintype A]

private theorem restrict_bijective (K : Type) [Field K] [CharZero K] (hpos : Poset N)
    (hconn : connected N S) (hn : 3 ≤ n) : Function.Bijective (restrictTrace K N S n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨hs, hg, hr⟩ := mem_coreTrace.mp f.property
    apply Subtype.ext
    refine core_unique hpos hconn hn hs hg hr ?_
    intro w hw
    by_contra hnz
    obtain ⟨hl, hu⟩ := hs w hnz
    exact hnz (congrFun (congrArg Subtype.val hf) ⟨w, hl, hu, hw⟩)
  · intro b
    obtain ⟨g, hs, hr, hb⟩ := extend K (by omega) b
    obtain ⟨f, hf, hg, hrot, he⟩ := core_boundary hpos hconn hn g hs hr
    refine ⟨⟨f, mem_coreTrace.mpr ⟨hf, hg, hrot⟩⟩, Subtype.ext ?_⟩
    funext w
    exact (he w.val w.property.2.2).trans (hb w)

private theorem rot_bound (N : A → A → Prop) (S : Finset A)
    (i : ℕ) (hi : 0 < i) (hil : i < n) :
    Nat.card {w : Boundary N S n // rot N S n i w = w} ≤ (Fintype.card A)^(n/2) := by
  let := finite_words_where (A := A) n (fun w => w.rotate i = w)
  refine le_trans ?_ (periodic_card (A := A) hi hil)
  refine Nat.card_le_card_of_injective
    (fun w => ⟨w.val.val, w.val.property.1, congrArg Subtype.val w.property⟩) ?_
  intro u v huv
  have he := congrArg Subtype.val huv
  exact Subtype.ext (Subtype.ext he)

end RotateTrace

open RotateTrace

variable {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop} {S : Finset A} {n : ℕ}

theorem core_count_strong (K : Type) [Field K] [CharZero K] (hpos : Poset N)
    (hconn : connected N S) (hn : 3 ≤ n) :
    |(n : ℝ) * (Module.finrank K (CoreTrace K N S n) : ℝ) - (coreC N S n : ℝ)| ≤
      (n : ℝ) * (Fintype.card A : ℝ) ^ (n/2) := by
  let : Finite (Boundary N S n) := finite_words_where n (fun w => w.toFinset = S ∧ closed N w)
  have h0 (w : Boundary N S n) : rot N S n 0 w = w := Subtype.ext (List.rotate_zero _)
  have hs (j : ℕ) (w : Boundary N S n) : rot N S n (j+1) w = rot N S n j (rot N S n 1 w) := by
    apply Subtype.ext
    change w.val.rotate (j+1) = (w.val.rotate 1).rotate j
    rw [List.rotate_rotate, Nat.add_comm]
  have he (w : Boundary N S n) : rot N S n n w = w := by
    apply Subtype.ext
    change w.val.rotate n = w.val
    exact (congrArg w.val.rotate w.property.1.symm).trans (List.rotate_length _)
  have hr := (LinearEquiv.ofBijective _ (restrict_bijective K hpos hconn hn)).finrank_eq
  rw [hr]
  have h := invariant_bound K (by omega) h0 hs he (rot_bound N S)
  rw [Nat.cast_pow] at h
  exact h

theorem core_count (K : Type) [Field K] [CharZero K] (hpos : Poset N)
    (hconn : connected N S) (hn : 3 ≤ n) :
    |(n : ℝ) * (Module.finrank K (CoreTrace K N S n) : ℝ) - (coreC N S n : ℝ)| ≤
      (n : ℝ) * (n : ℝ) * (Fintype.card A : ℝ) ^ (n/2) := by
  refine (core_count_strong K hpos hconn hn).trans ?_
  gcongr
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ n by omega))

end ACG

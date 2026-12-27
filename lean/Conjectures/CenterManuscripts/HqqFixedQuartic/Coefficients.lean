import Conjectures.CenterManuscripts.HqqFixedQuartic.Specialization
import Conjectures.CenterManuscripts.HqqEnumeration

namespace HqqSpecialization

open Primrec

variable {σ : Type} {n : ℕ}

/-- The support list is fixed. Its indices require no computable structure on σ. -/
theorem mapped {α β : Type} [Primcodable β] (l : List α) (f : ℕ → α → β)
    (h : ∀ x, Primrec (fun e => f e x)) : Primrec (fun e => l.map (f e)) := by
  induction l with
  | nil => exact const []
  | cons x xs ih => exact list_cons.comp (h x) ih

theorem scale_primrec (a : ℕ → σ → ℤ) (ha : ∀ j, Primrec (fun e => a e j))
    (w : List (σ ⊕ Fin n)) : Primrec (fun e => scale (a e) w) := by
  induction w with
  | nil => exact const 1
  | cons j w ih =>
    cases j with
    | inl j => exact hqqE_prim_mul.comp (ha j) ih
    | inr _ => exact ih

theorem specialize_primrec (P : MvPolynomial (σ ⊕ Fin n) ℤ)
    (a : ℕ → σ → ℤ) (ha : ∀ j, Primrec (fun e => a e j)) :
    Primrec (fun e => specialize P (a e)) := by
  unfold specialize
  apply mapped
  intro d
  exact (hqqE_prim_mul.comp (const _) (scale_primrec a ha d.toMultiset.toList)).pair
    (const (indices d.toMultiset.toList))

end HqqSpecialization

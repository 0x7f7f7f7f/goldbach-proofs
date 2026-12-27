import Mathlib

namespace HqqGuard

open Primrec

theorem divides : PrimrecRel (fun a b : ℕ => a ∣ b) :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
    fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem prime : PrimrecPred Nat.Prime := by
  have test : PrimrecRel (fun k n : ℕ => ¬ k ∣ n ∨ k = 1) :=
    PrimrecPred.or (PrimrecPred.not divides) (Primrec.eq.comp fst (const 1))
  refine ((nat_le.comp (const 2) .id).and (test.forall_lt.comp .id .id)).of_eq ?_
  intro n
  simp only [Nat.prime_def_lt, or_iff_not_imp_left, not_not, id_eq]

end HqqGuard

import Conjectures.CenterManuscripts.HqqDenominatorGuard.Prime

namespace HqqGuard

/-- Check every candidate below a bound computed from the input. -/
theorem bounded {α : Type} [Primcodable α] (limit : α → ℕ) (test : α → ℕ → Bool)
    (hl : Computable limit) (ht : Computable₂ test) :
    ComputablePred (fun a => ∀ i < limit a, test a i = true) := by
  let scan := fun a => Nat.rec (motive := fun _ => Bool) true (fun i ok => ok && test a i)
  have hc : Computable (fun a => scan a (limit a)) := by
    refine Computable.nat_rec (h := fun (a : α) (s : ℕ × Bool) => s.2 && test a s.1)
      hl (Computable.const true) ?_
    exact (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (ht.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  have spec (a : α) (n : ℕ) : scan a n = true ↔ ∀ i < n, test a i = true := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      change (scan a n && test a n) = true ↔ _
      rw [Bool.and_eq_true, ih]
      exact ⟨fun h i hi => (Nat.lt_succ_iff.mp hi).eq_or_lt.elim
        (fun e => e.symm ▸ h.2) (h.1 i),
        fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self _)⟩⟩
  exact ComputablePred.computable_iff.mpr
    ⟨_, hc, funext fun a => propext (spec a (limit a)).symm⟩

/-- Test a potential denominator, including the requirement that it be nonzero. -/
theorem allowed {S : ℕ → Prop} (hs : ComputablePred S) :
    ComputablePred (fun d : ℕ => d ≠ 0 ∧ ∀ p ∈ d.primeFactors, S p) := by
  classical
  let test := fun d p : ℕ => (!decide (p.Prime ∧ p ∣ d)) || decide (S p)
  have ht : Computable₂ test := by
    have active : PrimrecRel (fun p n : ℕ => p.Prime ∧ p ∣ n) :=
      (prime.comp Primrec.fst).and divides
    exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp
      (active.decide.to_comp.comp Computable.snd Computable.fst))
      (hs.decide.comp Computable.snd)).to₂
  have scan := bounded Nat.succ test Primrec.succ.to_comp ht
  have nz : PrimrecPred (fun d : ℕ => d ≠ 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
  refine ComputablePred.computable_iff.mpr
    ⟨_, Primrec.and.to_comp.comp nz.decide.to_comp scan.decide, funext fun d => propext ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro hd
  have spec (p : ℕ) : test d p = true ↔ (p ∈ d.primeFactors → S p) := by
    rw [Nat.mem_primeFactors_of_ne_zero hd]
    simp [test, or_iff_not_imp_left]
  exact ⟨fun h p _ => (spec p).mpr (h p),
    fun h p hp => (spec p).mp (h p (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))) hp⟩

end HqqGuard

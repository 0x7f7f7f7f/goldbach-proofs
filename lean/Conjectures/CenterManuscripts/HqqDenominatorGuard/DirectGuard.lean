import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerWitnesses
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Support
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal

namespace HqqDirectGuard

open MvPolynomial HqqWitness

/-- A square denominator suffices for the certificate, since it need not be reduced. -/
theorem certificate (S : ℕ → Prop) (q : ℚ) :
    (∀ p ∈ q.den.primeFactors, S p) ↔
      ∃ a b : ℤ, q * (b : ℚ) ^ 2 = a ∧ b.natAbs ^ 2 ≠ 0 ∧
        ∀ p ∈ (b.natAbs ^ 2).primeFactors, S p := by
  constructor
  · intro h
    refine ⟨q.num * q.den, q.den, ?_, ?_, ?_⟩
    · rw [Int.cast_mul, Int.cast_natCast, sq, ← mul_assoc, Rat.mul_den_eq_num]
    · simpa only [Int.natAbs_natCast] using pow_ne_zero 2 q.den_ne_zero
    · simpa only [Int.natAbs_natCast, Nat.primeFactors_pow _ two_ne_zero] using h
  · rintro ⟨a,b,he,hn,h⟩
    have hd : q.den ∣ b.natAbs ^ 2 := by
      have hh : q * ((b.natAbs ^ 2 : ℕ) : ℚ) = a := by
        simpa only [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs] using he
      have hq : q = Rat.divInt a ((b.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Rat.divInt_eq_div, Int.cast_natCast]
        exact (eq_div_iff (Nat.cast_ne_zero.mpr hn)).mpr hh
      rw [hq]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
    exact fun p hp => h p (Nat.primeFactors_mono hd hn hp)

/-- The two additional integer coordinates hold a numerator and a square root
of a common denominator. The latter is passed squared to the DPRM test. -/
theorem direct (hZ : IntegerTest) (S : ℕ → Prop) (hs : ComputablePred S) :
    ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ,
      ∀ q : ℚ, (∀ p ∈ q.den.primeFactors, S p) ↔
        ∃ x : Fin m → ℚ, aeval (Fin.cons q x : Fin (m+1) → ℚ) P = 0 := by
  let V := fun v : Fin 1 → ℕ => v 0 ≠ 0 ∧ ∀ p ∈ (v 0).primeFactors, S p
  have hv : ComputablePred V := ComputablePred.computable_of_manyOneReducible
    ⟨fun v => v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
      fun _ => Iff.rfl⟩ (HqqGuard.allowed hs)
  obtain ⟨m, Q, hq⟩ := DprmCore.dprm_int' 1 V hv.to_re
  let sub : Fin 1 ⊕ Fin m → MvPolynomial (Fin 1 ⊕ (Fin 2 ⊕ Fin m)) ℤ :=
    Sum.elim (fun _ => X (Sum.inr (Sum.inl 1)) ^ 2) (fun j => X (Sum.inr (Sum.inr j)))
  let F : MvPolynomial (Fin 1 ⊕ (Fin 2 ⊕ Fin m)) ℤ :=
    (X (Sum.inl 0) * X (Sum.inr (Sum.inl 1)) ^ 2 - X (Sum.inr (Sum.inl 0))) ^ 2 +
      (bind₁ sub Q) ^ 2
  have key (q : ℚ) (z : Fin 2 ⊕ Fin m → ℤ) :
      aeval (Sum.elim (fun _ : Fin 1 => q) (fun j => (z j : ℚ))) F = 0 ↔
      q * (z (Sum.inl 1) : ℚ) ^ 2 = z (Sum.inl 0) ∧
        eval (Sum.elim (fun _ : Fin 1 => (((z (Sum.inl 1)).natAbs ^ 2 : ℕ) : ℤ))
          (fun j => z (Sum.inr j))) Q = 0 := by
    let v := Sum.elim (fun _ : Fin 1 => q) (fun j => (z j : ℚ))
    let y := Sum.elim (fun _ : Fin 1 => (((z (Sum.inl 1)).natAbs ^ 2 : ℕ) : ℤ))
      (fun j => z (Sum.inr j))
    have hy : (fun j => aeval v (sub j)) = (fun j => (y j : ℚ)) := by
      funext j
      cases j with
      | inl i => simp [v, sub, y, sq_abs]
      | inr i => simp [v, sub, y]
    change aeval v F = 0 ↔ _ ∧ eval y Q = 0
    unfold F
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero, map_sub,
      sub_eq_zero, map_mul, map_pow, aeval_X, aeval_X, aeval_X, aeval_bind₁, hy, eval_cast,
      Int.cast_eq_zero]
    rfl
  obtain ⟨B,hB,R,hr⟩ := restrict hZ F
  obtain ⟨k,P,hp⟩ := first R
  refine ⟨k,P, fun q => ?_⟩
  rw [hp, hr, certificate]
  constructor
  · rintro ⟨a,b,he,hn,h⟩
    obtain ⟨t, ht⟩ := (hq (fun _ => b.natAbs ^ 2)).mp ⟨hn,h⟩
    exact ⟨Sum.elim (![a,b] : Fin 2 → ℤ) t, (key _ _).mpr ⟨he,ht⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨he, ht⟩ := (key q z).mp hz
    exact ⟨z (Sum.inl 0), z (Sum.inl 1), he, (hq (fun _ => (z (Sum.inl 1)).natAbs ^ 2)).mpr
      ⟨fun j => z (Sum.inr j), ht⟩⟩

end HqqDirectGuard

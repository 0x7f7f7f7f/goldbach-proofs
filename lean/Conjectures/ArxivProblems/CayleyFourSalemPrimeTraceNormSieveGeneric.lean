import Mathlib

open Polynomial

theorem Conjectures.ArxivProblems.CayleyFourSalemPrimeTraceNormSieveGeneric : (∀ (p d : ℕ) (m α h : Polynomial ℤ) (sgn res : ℤ), p.Prime → 5 < p → Even d → m = (Polynomial.X - Polynomial.C 2) ^ d + Polynomial.C (p : ℤ) * h → α.natDegree ≤ d - 1 → (sgn = 1 ∨ sgn = -1) → ((α.eval 2 : ℤ) : ZMod p) = (sgn : ZMod p) → res = Polynomial.resultant m α d (d - 1) → (res = 1 ∨ res = -1 ∨ res = 2 ∨ res = -2 ∨ res = 5 ∨ res = -5) → res = 1) := by
  intro p d m α h sgn res hp hg hd hm ha hs he hr hw
  let φ := Int.castRingHom (ZMod p)
  have e : φ 2 = 2 := by simp [φ]
  have hpow : m.map φ = (X-C 2)^d := by
    rw [hm]
    simp [φ, map_ofNat]
  have hres : (res : ZMod p) = 1 := by
    rw [hr]
    change φ _ = 1
    rw [← resultant_map_map,hpow,resultant_X_sub_C_pow_left _ _ _ _ (natDegree_map_le.trans ha)]
    rw [← e,eval_map_apply,show φ (α.eval 2) = _ from he]
    rcases hs with rfl|rfl
    · simp
    · rw [Int.cast_neg,Int.cast_one,hd.neg_one_pow]
  have hz : ((res - 1 : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub,Int.cast_one,hres,sub_self]
  have hv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
  by_contra hf
  have hn := Nat.le_of_dvd (by omega : 0 < (res - 1).natAbs) hv
  have hp6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
  omega

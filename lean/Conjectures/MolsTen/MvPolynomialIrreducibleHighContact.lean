import Mathlib


open MvPolynomial

theorem Conjectures.MolsTen.MvPolynomialIrreducibleHighContact : (∀ (ι K L : Type) [Field K] [Field L] [Algebra K L] (p : MvPolynomial ι K) (g : ι → Polynomial L) (n : ℕ), (∀ i, (g i).natDegree ≤ n) → (p.totalDegree - 1) * n < (MvPolynomial.aeval g p).natTrailingDegree → ∀ i : ι, MvPolynomial.aeval (fun j => (g j).eval 0) (MvPolynomial.pderiv i p) ≠ 0 → Irreducible p) := by
  classical
  intro ι K L _ _ _ p g n hg h i hi
  have bound (q : MvPolynomial ι K) : (aeval g q).natTrailingDegree ≤ q.totalDegree * n := by
    refine (Polynomial.natTrailingDegree_le_natDegree _).trans ?_
    rw [← MvPolynomial.aeval_map_algebraMap L g q]
    refine MvPolynomial.aeval_natDegree_le _ ?_ g hg
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap K L) q)
  let z := fun j => (g j).eval 0
  have ev (q : MvPolynomial ι K) : (aeval g q).eval 0 = aeval z q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [Polynomial.algebraMap_apply]
    | add a b ha hb => simp [ha,hb]
    | mul_X a j ha => simp [ha,z]
  have hn : aeval g p ≠ 0 := by
    intro he
    rw [he, Polynomial.natTrailingDegree_zero] at h
    omega
  have pos (q : MvPolynomial ι K) (hq : q ≠ 0) (hu : ¬ IsUnit q) : 0 < q.totalDegree := by
    by_contra! hz
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have hc : q.coeff 0 ≠ 0 := fun hh => hq (he.trans (by rw [hh, map_zero]))
    apply hu
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have small (q : MvPolynomial ι K) (hq : aeval z q ≠ 0) :
      (aeval g q).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [Polynomial.coeff_zero_eq_eval_zero, ev]; exact hq))
  constructor
  · intro hu
    have hp := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hp, pderiv_C, map_zero] at hi
    exact hi rfl
  · intro a b he
    subst p
    by_contra! hab
    rw [map_mul] at hn h
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    have ha0 : a ≠ 0 := fun hh => ha (by rw [hh,map_zero])
    have hb0 : b ≠ 0 := fun hh => hb (by rw [hh,map_zero])
    have pa := pos a ha0 hab.1
    have pb := pos b hb0 hab.2
    rw [totalDegree_mul_of_isDomain ha0 hb0, Polynomial.natTrailingDegree_mul ha hb] at h
    change aeval z (pderiv i (a * b)) ≠ 0 at hi
    by_cases hz : aeval z a = 0
    · have hh : aeval z b ≠ 0 := by
        intro hh
        rw [pderiv_mul,map_add,map_mul,map_mul,hz,hh,mul_zero,zero_mul,add_zero] at hi
        exact hi rfl
      rw [small b hh, add_zero] at h
      exact h.not_ge ((bound a).trans (Nat.mul_le_mul_right n (by omega)))
    · rw [small a hz, zero_add] at h
      exact h.not_ge ((bound b).trans (Nat.mul_le_mul_right n (by omega)))

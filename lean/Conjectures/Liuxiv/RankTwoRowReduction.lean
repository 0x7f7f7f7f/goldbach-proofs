import Mathlib

namespace RankReduce

open Polynomial

variable {K : Type} [Field K]

private abbrev Two (K : Type) [Semiring K] := Matrix (Fin 2) (Fin 2) (Polynomial K)

private noncomputable def row (B : Two K) (i : Fin 2) :=
  max (B i 0).natDegree (B i 1).natDegree

/-- Ties in the sum of the row degrees favor the larger row first. -/
private noncomputable def weight (B : Two K) :=
  2 * (row B 0 + row B 1) + if row B 0 < row B 1 then 1 else 0

private theorem choose_basis (A : Two K) :
    ∃ U : Two K, U.det = 1 ∧ ∀ T : Two K, T.det = 1 →
      weight (U * A) ≤ weight (T * (U * A)) := by
  let f (U : Matrix.SpecialLinearGroup (Fin 2) (Polynomial K)) := weight (U.val * A)
  let V := Function.argmin f
  refine ⟨V.val, V.property, ?_⟩
  intro T ht
  rw [← Matrix.mul_assoc]
  exact Function.argmin_le f ⟨T * V.val, by rw [Matrix.det_mul, ht, V.property, one_mul]⟩

private theorem ordered (B : Two K)
    (hmin : ∀ T : Two K, T.det = 1 → weight B ≤ weight (T * B)) :
    row B 1 ≤ row B 0 := by
  let T : Two K := !![0, 1; -1, 0]
  have h := hmin T (by simp [T, Matrix.det_fin_two_of])
  have h0 : row (T * B) 0 = row B 1 := by
    simp [row, T, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : row (T * B) 1 = row B 0 := by
    simp [row, T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [weight, weight, h0, h1] at h
  split_ifs at h <;> omega

private theorem top_pair (p q : K[X]) (nz : p ≠ 0 ∨ q ≠ 0) :
    p.coeff (max p.natDegree q.natDegree) ≠ 0 ∨
    q.coeff (max p.natDegree q.natDegree) ≠ 0 := by
  by_cases hp : p = 0
  · subst p
    right
    simpa using nz
  by_cases hq : q = 0
  · subst q
    left
    simpa using hp
  rcases le_total p.natDegree q.natDegree with h | h
  · right
    simpa [max_eq_right h] using hq
  · left
    simpa [max_eq_left h] using hp

private theorem proportional {a b c d : K} (h : a*d = b*c) (nz : c ≠ 0 ∨ d ≠ 0) :
    ∃ k, a = k*c ∧ b = k*d := by
  rcases nz with hc | hd
  · refine ⟨a/c, (div_mul_cancel₀ _ hc).symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hc]
    exact h.symm
  · refine ⟨b/d, ?_, (div_mul_cancel₀ _ hd).symm⟩
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    exact h

private theorem below {p : K[X]} {n : ℕ} (hn : 0 < n) (hle : p.natDegree ≤ n)
    (hz : p.coeff n = 0) : p.natDegree < n := by
  rcases hle.lt_or_eq with lt | eq
  · exact lt
  rw [← eq, coeff_natDegree, leadingCoeff_eq_zero] at hz
  rw [hz, natDegree_zero] at eq
  omega

private theorem lower_entry {p q : K[X]} {a b : ℕ} {k : K}
    (ha : 0 < a) (hb : b ≤ a) (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b)
    (h : p.coeff a = k * q.coeff b) :
    (p - monomial (a-b) k * q).natDegree < a := by
  have deg := natDegree_mul_le_of_le (natDegree_monomial_le (m := a-b) k) hq
  rw [Nat.sub_add_cancel hb] at deg
  apply below ha ((natDegree_sub_le _ _).trans (max_le hp deg))
  have top := coeff_monomial_mul q (a-b) b k
  rw [Nat.add_sub_of_le hb] at top
  rw [coeff_sub, top, h, sub_self]

/-- A missing top determinant coefficient would allow a unimodular shear
strictly lowering both entries below the old first row degree. -/
private theorem reduced (B : Two K) (hn : B.det ≠ 0)
    (hmin : ∀ T : Two K, T.det = 1 → weight B ≤ weight (T * B))
    (ord : row B 1 ≤ row B 0) : row B 0 + row B 1 = B.det.natDegree := by
  have l (i : Fin 2) : (B i 0).natDegree ≤ row B i := le_max_left _ _
  have r (i : Fin 2) : (B i 1).natDegree ≤ row B i := le_max_right _ _
  have bound : B.det.natDegree ≤ row B 0 + row B 1 := by
    rw [Matrix.det_fin_two]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le (l 0) (r 1)) (natDegree_mul_le_of_le (r 0) (l 1)))
  refine le_antisymm ?_ bound
  by_contra! deficit
  have pos : 0 < row B 0 := by omega
  have zero := coeff_eq_zero_of_natDegree_lt deficit
  rw [Matrix.det_fin_two, coeff_sub, coeff_mul_add_eq_of_natDegree_le (l 0) (r 1),
    coeff_mul_add_eq_of_natDegree_le (r 0) (l 1), sub_eq_zero] at zero
  have nz : B 1 0 ≠ 0 ∨ B 1 1 ≠ 0 := by
    by_contra! bad
    exact hn (by simp [Matrix.det_fin_two, bad.1, bad.2])
  obtain ⟨k, h0, h1⟩ := proportional zero (top_pair _ _ nz)
  let z := monomial (row B 0 - row B 1) k
  let T : Two K := !![1, -z; 0, 1]
  have top (j : Fin 2) : (T * B) 0 j = B 0 j - z * B 1 j := by
    simp [T, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  have first : row (T * B) 0 < row B 0 := by
    rw [row, top, top]
    exact max_lt (lower_entry pos ord (l 0) (l 1) h0)
      (lower_entry pos ord (r 0) (r 1) h1)
  have second : row (T * B) 1 = row B 1 := by
    simp [row, T, Matrix.mul_apply, Fin.sum_univ_two]
  have h := hmin T (by simp [T, Matrix.det_fin_two_of])
  rw [weight, weight, second] at h
  split_ifs at h <;> omega

end RankReduce

open RankReduce

theorem Conjectures.Liuxiv.RankTwoRowReduction : (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) (Polynomial K)),
  A.det ≠ 0 →
  ∃ U : Matrix.GeneralLinearGroup (Fin 2) (Polynomial K),
    let B := U.val * A
    let d := fun i => max (B i 0).natDegree (B i 1).natDegree
    d 1 ≤ d 0 ∧ d 0 + d 1 = A.det.natDegree) := by
  intro K _ A hn
  obtain ⟨U, hu, hmin⟩ := choose_basis A
  have he : (U * A).det = A.det := by rw [Matrix.det_mul, hu, one_mul]
  have ord := ordered (U * A) hmin
  refine ⟨Matrix.GeneralLinearGroup.mk'' U (by rw [hu]; exact isUnit_one), ord, ?_⟩
  exact (reduced (U * A) (by rwa [he]) hmin ord).trans (congrArg Polynomial.natDegree he)

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.RingDivision

theorem Conjectures.Liuxiv.CyclicFrobeniusCharpolyTraces : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Module.End K V) (v : V) (P : Polynomial K),
  let n := Module.finrank K V
  let w := fun i : Fin n => (F ^ i.val) v
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    if j.val + 1 = n then -P.coeff i.val else if i.val = j.val + 1 then 1 else 0
  P.Monic → P.natDegree = n → Polynomial.aeval F P = 0 →
  LinearIndependent K w →
  LinearMap.charpoly F = P ∧
  (∀ Q : Polynomial K, (Polynomial.aeval F Q) v = 0 ↔ P ∣ Q) ∧
  (∃ b : Module.Basis (Fin n) K V, (∀ i, b i = w i) ∧ LinearMap.toMatrix b b F = C) ∧
  ∀ r : ℕ, LinearMap.trace K V (F ^ r) = Matrix.trace (C ^ r)) := by
  classical
  intro K V _ _ _ _ F v P n w C hp hd hz hw
  let b := basisOfLinearIndependentOfCardEqFinrank' w hw (Fintype.card_fin n)
  have hb (i : Fin n) : b i = (F ^ i.val) v := by simp [b, w]
  have hc (p : Polynomial K) (i : Fin n) :
      b.coord i ((∑ r ∈ Finset.range n, p.coeff r • F ^ r) v) = p.coeff i.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← hb, map_sum, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp
  have dvd (Q : Polynomial K) : (Polynomial.aeval F Q) v = 0 ↔ P ∣ Q := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hp,
      ← Polynomial.aeval_modByMonic_eq_self_of_root hz]
    constructor
    · intro hq
      by_contra hne
      have hp1 : P ≠ 1 := by intro he; apply hne; simp [he]
      have hlt := Polynomial.natDegree_modByMonic_lt Q hp hp1
      rw [hd] at hlt
      rw [Polynomial.aeval_eq_sum_range' hlt] at hq
      have he := hc (Q %ₘ P) ⟨_, hlt⟩
      rw [hq, map_zero] at he
      exact Polynomial.leadingCoeff_ne_zero.mpr hne he.symm
    · intro he
      rw [he, map_zero]
      rfl
  have hmat : LinearMap.toMatrix b b F = C := by
    ext i j
    rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
    change b.coord i (F (b j)) = if j.val + 1 = n then -P.coeff i.val else
      if i.val = j.val + 1 then 1 else 0
    rw [hb, ← Module.End.mul_apply, ← pow_succ']
    split
    next hj =>
      rw [hj]
      rw [Polynomial.aeval_eq_sum_range, hd, Finset.sum_range_succ, ← hd,
        hp.coeff_natDegree, one_smul, hd] at hz
      have he := congrArg (fun T : Module.End K V => b.coord i (T v)) hz
      change b.coord i ((_ + F^n : Module.End K V) v) = b.coord i 0 at he
      rw [LinearMap.add_apply, map_add, hc, map_zero] at he
      exact eq_neg_of_add_eq_zero_right he
    next hj =>
      let l : Fin n := ⟨j.val+1,by omega⟩
      change b.coord i ((F ^ l.val) v) = if i.val = l.val then 1 else 0
      rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [Fin.ext_iff,eq_comm]
  refine ⟨?_,dvd,⟨b,hb,hmat⟩,?_⟩
  · apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp (LinearMap.charpoly_monic F)
    · exact (dvd _).mp (by rw [LinearMap.aeval_self_charpoly]; rfl)
    · rw [LinearMap.charpoly_natDegree, hd]
  · intro r
    rw [LinearMap.trace_eq_matrix_trace K b, ← LinearMap.toMatrix_pow, hmat]


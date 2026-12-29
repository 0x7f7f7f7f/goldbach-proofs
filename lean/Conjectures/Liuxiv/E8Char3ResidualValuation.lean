import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

private theorem e8Det : (∀ (k : Type) [Field k] [CharP k 3] (n : ℕ), 0 < n →
    let O := PowerSeries k
    let X := PowerSeries.X (R := k)
    let A : Matrix (Fin 6) (Fin 6) O :=
      !![-1,-1,0,0,0,0; -1,0,-1,0,0,0; 0,-1,0,-1,0,0;
         0,-1,-1,0,-1,0; 0,0,0,-1,-1,0; 0,0,0,0,-1,1]
    let l : Fin 6 → O := ![1,-1,1,1,-1,0]
    let r : Fin 6 → O := ![1,-1,-1,1,-1,-1]
    let ρ := fun y : Fin 6 → O => ∑ i, l i * y i
    ∀ B : Matrix (Fin 6) (Fin 6) O,
      PowerSeries.constantCoeff (ρ (B.mulVec r)) ≠ 0 →
      let M := A + X^n • B
      M.det = X^n * (M.updateRow 0 (Matrix.vecMul l B)).det ∧
      ∀ z, ρ (M.mulVec z) = X^n * ((M.updateRow 0 (Matrix.vecMul l B)).mulVec z) 0) := by
  intro k _ _ n _ O X A l r ρ B _ M
  have h3 : (3 : O) = 0 := by
    have h : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
    simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := k)) h
  have hk : Matrix.vecMul l A = 0 := by
    funext i
    fin_cases i <;> simp [Matrix.vecMul_apply_eq_sum, A, l, Fin.sum_univ_succ]
    ring_nf
    simp [h3]
  have hm : Matrix.vecMul l M = X^n • Matrix.vecMul l B := by
    unfold M
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, hk, zero_add]
  constructor
  · have h := Matrix.det_updateRow_sum M 0 l
    rw [← Matrix.vecMul_eq_sum, hm, Matrix.det_updateRow_smul,
      show l 0 = 1 from rfl, one_smul] at h
    exact h.symm
  · intro z
    change dotProduct l (M.mulVec z) = X^n * dotProduct ((M.updateRow 0 (Matrix.vecMul l B)) 0) z
    rw [Matrix.dotProduct_mulVec, hm, smul_dotProduct, smul_eq_mul, Matrix.updateRow_self]







private theorem e8Unit : (∀ (k : Type) [Field k] [CharP k 3] (n : ℕ), 0 < n →
    let O := PowerSeries k
    let X := PowerSeries.X (R := k)
    let A : Matrix (Fin 6) (Fin 6) O :=
      !![-1,-1,0,0,0,0; -1,0,-1,0,0,0; 0,-1,0,-1,0,0;
         0,-1,-1,0,-1,0; 0,0,0,-1,-1,0; 0,0,0,0,-1,1]
    let l : Fin 6 → O := ![1,-1,1,1,-1,0]
    let r : Fin 6 → O := ![1,-1,-1,1,-1,-1]
    let ρ := fun y : Fin 6 → O => ∑ i, l i * y i
    ∀ B : Matrix (Fin 6) (Fin 6) O,
      PowerSeries.constantCoeff (ρ (B.mulVec r)) ≠ 0 →
      let M := A + X^n • B
      IsUnit ((M.updateRow 0 (Matrix.vecMul l B)).det)) := by
  intro k _ _ n hn O X A l r ρ B hB M
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, RingHom.map_det]
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let c := (PowerSeries.constantCoeff : O →+* k)
  have hrow (i : Fin 6) (hi : i ≠ 0) : dotProduct (c ∘ A i) v = 0 := by
    have he := congrFun hv0 i
    change dotProduct (c ∘ (M.updateRow 0 (Matrix.vecMul l B)) i) v = 0 at he
    rw [Matrix.updateRow_ne hi] at he
    have hc : c ∘ M i = c ∘ A i := by
      funext j
      simp [M, c, X, hn.ne']
    rw [hc] at he
    exact he
  have h1 := hrow 1 (by decide)
  have h2 := hrow 2 (by decide)
  have h3 := hrow 3 (by decide)
  have h4 := hrow 4 (by decide)
  have h5 := hrow 5 (by decide)
  simp [dotProduct, Fin.sum_univ_succ, A] at h1 h2 h3 h4 h5
  have hchar : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h24 : v 2 = v 4 := by linear_combination -h3 + h2 - h4 - v 4 * hchar
  have h14 : v 1 = v 4 := by linear_combination h4 - h2
  have h04 : v 0 = -v 4 := by linear_combination -h1 - h24
  have h34 : v 3 = -v 4 := by linear_combination -h4
  have h54 : v 5 = v 4 := by linear_combination h5
  have hv' : v = (-v 4) • (c ∘ r) := by
    funext i
    fin_cases i <;> simp [r, h14, h24, h04, h34, h54]
  have he := congrFun hv0 0
  change dotProduct (c ∘ (M.updateRow 0 (Matrix.vecMul l B)) 0) v = 0 at he
  rw [Matrix.updateRow_self, hv', dotProduct_smul, ← RingHom.map_dotProduct,
    ← Matrix.dotProduct_mulVec, smul_eq_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_right hB
  exact hv (hv'.trans (by rw [hz, zero_smul]))

set_option maxHeartbeats 900000 in
theorem Conjectures.Liuxiv.E8Char3ResidualValuation : (∀ (k : Type) [Field k] [CharP k 3] (n : ℕ), 0 < n →
    let O := PowerSeries k
    let X := PowerSeries.X (R := k)
    let A : Matrix (Fin 6) (Fin 6) O :=
      !![-1,-1,0,0,0,0; -1,0,-1,0,0,0; 0,-1,0,-1,0,0;
         0,-1,-1,0,-1,0; 0,0,0,-1,-1,0; 0,0,0,0,-1,1]
    let l : Fin 6 → O := ![1,-1,1,1,-1,0]
    let r : Fin 6 → O := ![1,-1,-1,1,-1,-1]
    let ρ := fun y : Fin 6 → O => ∑ i, l i * y i
    ∀ B : Matrix (Fin 6) (Fin 6) O,
      PowerSeries.constantCoeff (ρ (B.mulVec r)) ≠ 0 →
      let M := A + X^n • B
      M.det.order = n ∧
      ∀ y : Fin 6 → O, ((∃ z, M.mulVec z = y) ↔ X^n ∣ ρ y) ∧
        ∀ m : ℕ, m < n → (ρ y).order = m →
          ∀ z, ∃ i, l i ≠ 0 ∧ (y i - M.mulVec z i).order ≤ m) := by
  intro k _ _ n hn O X A l r ρ B hB M
  let N := M.updateRow 0 (Matrix.vecMul l B)
  have hu : IsUnit N.det := e8Unit k n hn B hB
  obtain ⟨hd,hr⟩ := e8Det k n hn B hB
  change ∀ z, ρ (M.mulVec z) = X^n * N.mulVec z 0 at hr
  constructor
  · change M.det.order = n
    change M.det = PowerSeries.X ^ n * N.det at hd
    rw [hd, PowerSeries.order_mul, PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit hu]
    simp
  intro y
  constructor
  · constructor
    · rintro ⟨z,rfl⟩
      exact ⟨N.mulVec z 0, hr z⟩
    · rintro ⟨t,ht⟩
      obtain ⟨z,hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det N).mpr hu)) (Function.update y 0 t)
      have he (i : Fin 6) (hi : i ≠ 0) : M.mulVec z i = y i := by
        have hg := congrFun hz i
        simpa only [N, Matrix.mulVec, Matrix.updateRow_ne hi, Function.update_of_ne hi] using hg
      have hy : ρ (M.mulVec z) = ρ y := by
        rw [hr, ht]
        change X^n * N.mulVec z 0 = _
        rw [hz, Function.update_self]
      refine ⟨z, funext fun i => ?_⟩
      by_cases hi : i = 0
      · subst i
        have h0 : ρ (M.mulVec z) - ρ y = 0 := sub_eq_zero.mpr hy
        unfold ρ at h0
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0] at h0
        · simpa [l, sub_eq_zero] using h0
        · intro j _ hj
          rw [he j hj, sub_self]
        · simp
      exact he i hi
  · intro m hm hy z
    by_contra! h
    have hz : PowerSeries.coeff m (ρ (M.mulVec z)) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp ⟨N.mulVec z 0, hr z⟩ m hm
    apply (PowerSeries.order_eq_nat.mp hy).1
    refine Eq.trans ?_ hz
    rw [← sub_eq_zero, ← map_sub]
    unfold ρ
    rw [← Finset.sum_sub_distrib, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← mul_sub]
    by_cases hi : l i = 0
    · rw [hi, zero_mul, map_zero]
    exact PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (h i hi)
      (le_trans le_add_self (PowerSeries.le_order_mul _ _)))

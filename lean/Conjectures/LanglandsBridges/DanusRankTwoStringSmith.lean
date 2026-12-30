import Mathlib

theorem Conjectures.LanglandsBridges.DanusRankTwoStringSmith : (by
  classical
  exact
    ∀ (k : Type) [Field k] (q j : ℕ) (r : PowerSeries k), j ≤ q →
      let t : PowerSeries k := PowerSeries.X
      let M := (!![t^q,r;0,t^q] : Matrix (Fin 2) (Fin 2) (PowerSeries k))
      (t^(q-j) ∣ r ↔
        (∃ l : ℕ, l ≤ j ∧ ∃ P Q : Matrix (Fin 2) (Fin 2) (PowerSeries k),
          IsUnit P ∧ IsUnit Q ∧ P * M * Q = !![t^(q-l),0;0,t^(q+l)]))) := by
  intro k _ q j r hj t M
  classical
  constructor
  · intro h
    have ex : ∃ l : ℕ, t^(q-l) ∣ r := ⟨j,h⟩
    let l := Nat.find ex
    have lj : l ≤ j := Nat.find_min' ex h
    obtain ⟨u,hu⟩ : t^(q-l) ∣ r := Nat.find_spec ex
    by_cases hl : l = 0
    · rw [hl,Nat.sub_zero] at hu
      refine ⟨0,Nat.zero_le _,1,!![1,-u;0,1],isUnit_one,?_,?_⟩
      · simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
      · simp [M,hu]
    have unit : IsUnit u := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro hzero
      obtain ⟨v,hv⟩ : t ∣ u := PowerSeries.X_dvd_iff.mpr hzero
      apply Nat.find_min ex (show l-1 < l by omega)
      refine ⟨v,?_⟩
      rw [hu,hv,show q - (l - 1) = q-l+1 by omega,pow_succ,mul_assoc]
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    let P : Matrix (Fin 2) (Fin 2) (PowerSeries k) := !![1,0;-(t^l*v),1]
    let Q : Matrix (Fin 2) (Fin 2) (PowerSeries k) := !![0,-u;v,t^l]
    refine ⟨l,lj,P,Q,?_,?_,?_⟩
    · simp [P,Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two_of]
    · simp [Q,Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two_of,hv]
    · have hq : t^q = t^(q-l) * t^l := by
        rw [← pow_add, Nat.sub_add_cancel (show l ≤ q by omega)]
      have h1 : r * v = t^(q-l) := by rw [hu,mul_assoc,hv,mul_one]
      have h2 : t^q * -u + r * t^l = 0 := by rw [hu,hq]; ring
      have h3 : -(t^l*v) * t^(q-l) + t^q*v = 0 := by rw [hq]; ring
      rw [mul_assoc]
      simp only [M,P,Q,Matrix.mul_fin_two,mul_zero,zero_mul,zero_add,add_zero,
        h1,h2,h3,one_mul,pow_add]
  · rintro ⟨l,lj,P,Q,⟨p,rfl⟩,⟨u,rfl⟩,he⟩
    let N : Matrix (Fin 2) (Fin 2) (PowerSeries k) := !![t^(q-l),0;0,t^(q+l)]
    have back : M = (↑p⁻¹ : Matrix (Fin 2) (Fin 2) (PowerSeries k)) * N * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) (PowerSeries k)) := by
      unfold N
      rw [← he,← mul_assoc,Units.inv_mul_cancel_left,mul_assoc,Units.mul_inv,mul_one]
    have nd (a b : Fin 2) : t^(q-j) ∣ N a b := by
      fin_cases a <;> fin_cases b <;> simp [N] <;> apply pow_dvd_pow <;> omega
    change t^(q-j) ∣ M 0 1
    rw [back,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro a _
    apply dvd_mul_of_dvd_left
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    exact fun b _ => dvd_mul_of_dvd_right (nd _ _) _

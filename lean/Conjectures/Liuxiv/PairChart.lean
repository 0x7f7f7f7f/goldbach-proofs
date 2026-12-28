import Mathlib

private theorem sqAux : (by
  classical
  exact ∀ {K : Type} [Field K] (C : Matrix (Fin 2) (Fin 2) K), (C ^ 2 = 0 ↔ C.trace = 0 ∧ C.det = 0)) := by
  intro K _ C
  constructor
  · intro h
    have d : C.det = 0 := by
      have e := congrArg Matrix.det h
      simpa [Matrix.det_pow] using e
    refine ⟨?_,d⟩
    have a := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X 0 0) h
    have b := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X 1 1) h
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two] at a b
    rw [Matrix.det_fin_two] at d
    simp [Matrix.trace,Fin.sum_univ_two]
    apply sq_eq_zero_iff.mp
    linear_combination a + b + 2*d
  · rintro ⟨t,d⟩
    simp [Matrix.trace,Fin.sum_univ_two] at t
    rw [Matrix.det_fin_two] at d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination C 0 0 * t - d
    · linear_combination C 0 1 * t
    · linear_combination C 1 0 * t
    · linear_combination C 1 1 * t - d

private theorem coneAux : (by
  classical
  exact ∀ {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (x y z : K), (x ^ 2 = y * z ↔ ∃! u : K × K, x = u.1 * u.2 ∧ y = u.1 ^ 2 ∧ z = u.2 ^ 2)) := by
  intro K _ _ _ x y z
  have inj (a b : K) (h : a^2 = b^2) : a = b := by
    have t : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [sub_sq,t,h]
    linear_combination b^2 * t
  constructor
  · intro e
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    refine ⟨(a,b),⟨inj _ _ (by simp [mul_pow,ha,hb,e]),ha.symm,hb.symm⟩,?_⟩
    rintro ⟨u,v⟩ ⟨_,hu,hv⟩
    exact Prod.ext (inj _ _ (hu.symm.trans ha.symm)) (inj _ _ (hv.symm.trans hb.symm))
  rintro ⟨u,⟨hx,hy,hz⟩,_⟩
  rw [hx,hy,hz,mul_pow]

theorem Conjectures.Liuxiv.PairChart : (by
  classical
  exact ∀ {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (C : Matrix (Fin 2) (Fin 2) K), (C ^ 2 = 0 ↔ ∃! u : K × K, C = !![u.1 * u.2, u.1 ^ 2; u.2 ^ 2, u.1 * u.2])) := by
  intro K _ _ _ C
  have t : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  rw [sqAux]
  constructor
  · rintro ⟨tr,det⟩
    simp [Matrix.trace,Fin.sum_univ_two] at tr
    rw [Matrix.det_fin_two] at det
    have eq : C 1 1 = C 0 0 := by linear_combination tr - C 0 0 * t
    have e : C 0 0 ^ 2 = C 0 1 * C 1 0 := by rw [eq] at det;linear_combination det
    obtain ⟨u,⟨x,y,z⟩,uni⟩ := (coneAux _ _ _).mp e
    refine ⟨u,?_,?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [eq,x,y,z]
    intro v ev
    apply uni
    rw [ev]
    simp
  · rintro ⟨u,rfl,_⟩
    simp [Matrix.trace,Fin.sum_univ_two,Matrix.det_fin_two]
    constructor
    · linear_combination u.1 * u.2 * t
    ring

import Mathlib

theorem Conjectures.GeneralizedRamanujan.UnitaryDiagonalGeneration : (by
  classical
  exact ∀ K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ), (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, g.val ∈ Matrix.unitaryGroup (Fin 2) ℂ → g ∈ K) → (∀ d : Matrix.SpecialLinearGroup (Fin 2) ℂ, d.val 0 1 = 0 → d.val 1 0 = 0 → d ∈ K) → K = ⊤) := by
  classical
  intro K hu hd
  have vm : ∀ a b : Matrix.SpecialLinearGroup (Fin 2) ℂ, (a*b).val = a.val*b.val := fun _ _ => rfl
  let U (x : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![1,x;0,1],by simp [Matrix.det_fin_two]⟩
  let R : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![4/5,3/5;-(3/5),4/5],by norm_num [Matrix.det_fin_two]⟩
  let S : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![3/5,-(4/5);4/5,3/5],by norm_num [Matrix.det_fin_two]⟩
  let D : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![4/3,0;0,3/4],by norm_num [Matrix.det_fin_two]⟩
  let W : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![0,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
  have hr : R ∈ K := by
    apply hu
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R,map_ofNat,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Matrix.one_apply]
  have hs : S ∈ K := by
    apply hu
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S,map_ofNat,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Matrix.one_apply]
  have hw : W ∈ K := by
    apply hu
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Matrix.one_apply]
  have h0 : U (-(7/12)) ∈ K := by
    have he : U (-(7/12)) = R*D*S := by
      apply Matrix.SpecialLinearGroup.ext
      rw [vm,vm]
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [U,R,D,S,Matrix.mul_apply,Fin.sum_univ_two]
    rw [he]
    exact K.mul_mem (K.mul_mem hr (hd D rfl rfl)) hs
  have shear : ∀ x, U x ∈ K := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact hd _ rfl rfl
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x / (-(7/12):ℂ)) (by decide : 0 < 2)
    have hn : z ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide)] at hz
      exact (div_ne_zero hx (by norm_num : (-(7/12):ℂ) ≠ 0)) hz.symm
    let A : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![z,0;0,z⁻¹],by simp [Matrix.det_fin_two,hn]⟩
    let B : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![z⁻¹,0;0,z],by simp [Matrix.det_fin_two,hn]⟩
    have he : U x = A*U (-(7/12))*B := by
      apply Matrix.SpecialLinearGroup.ext
      rw [vm,vm]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [U,A,B,Matrix.mul_apply,Fin.sum_univ_two,hn]
      linear_combination (7/12:ℂ) * hz
    rw [he]
    exact K.mul_mem (K.mul_mem (hd A rfl rfl) h0) (hd B rfl rfl)
  have cancel : ∀ g h : Matrix.SpecialLinearGroup (Fin 2) ℂ, g ∈ K → g*h ∈ K → h ∈ K := by
    intro g h hg hgh
    simpa using K.mul_mem (K.inv_mem hg) hgh
  have upper : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, g.val 1 0 = 0 → g ∈ K := by
    intro g hg
    have hn : g.val 1 1 ≠ 0 := by
      intro h
      have hh : g.val.det = 1 := g.property
      rw [Matrix.det_fin_two,hg,h] at hh
      norm_num at hh
    apply cancel _ _ (shear (-(g.val 0 1 / g.val 1 1)))
    apply hd
    · rw [vm];simp [U,Matrix.mul_apply,Fin.sum_univ_two,hn]
    · rw [vm];simp [U,Matrix.mul_apply,Fin.sum_univ_two,hg]
  apply K.eq_top_iff'.mpr
  intro g
  by_cases h : g.val 1 0 = 0
  · exact upper g h
  apply cancel _ _ (shear (-(g.val 0 0 / g.val 1 0)))
  apply cancel _ _ hw
  apply upper
  rw [vm,vm]
  simp [U,W,Matrix.mul_apply,Fin.sum_univ_two,h,Matrix.vecMul,dotProduct]

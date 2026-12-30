import Mathlib

theorem Conjectures.LanglandsBridges.V26Part4WhittakerNormPlanes : (by
  classical
  exact
    ∀ (k : Type) [Field k] (β : k),
      let Q := fun (c : k) (v : Fin 3 → k) => c*(v 0)^2 + v 1*v 2
      let B := fun (c : k) (x y : Fin 3 → k) => Q c (x+y) - Q c x - Q c y
      ((2 : k) ≠ 0 → β ≠ 0 →
        let E := QuadraticAlgebra k β 0
        let w : Fin 3 → k := ![0,β⁻¹,-1/2]
        ∃ (e : E →ₗ[k] (Fin 3 → k)) (u : Eˣ),
          Function.Injective e ∧
          (∀ v, Iff (v ∈ LinearMap.range e) (v 2 + β/2 * v 1 = 0)) ∧
          (∀ z, Q (1/2) (e z) = QuadraticAlgebra.norm z / 2 ∧
            B (1/2) (e z) w = QuadraticAlgebra.trace (u.val * z)) ∧
          Iff (∃ z : E, z ≠ 0 ∧ Q (1/2) (e z) = 0) (∃ a : k, a^2 = β)) ∧
      ((2 : k) = 0 →
        let E := QuadraticAlgebra k (β^2) 1
        let w : Fin 3 → k := ![1,1,0]
        ∃ e : E →ₗ[k] (Fin 3 → k), Function.Injective e ∧
          (∀ v, Iff (v ∈ LinearMap.range e) (v 0 + v 1 + β*v 2 = 0)) ∧
          (∀ z, Q 1 (e z) = QuadraticAlgebra.norm z ∧
            B 1 (e z) w = QuadraticAlgebra.trace z) ∧
          Iff (∃ z : E, z ≠ 0 ∧ Q 1 (e z) = 0) (∃ a : k, a^2 + a = β^2))) := by
  classical
  intro k _ β Q B
  constructor
  · intro h2 hb E w
    let e : E →ₗ[k] (Fin 3 → k) :=
      { toFun := fun z => ![z.re,z.im,-(β/2)*z.im]
        map_add' := by
          intro z t
          funext i
          fin_cases i <;> simp [E,mul_add]
        map_smul' := by
          intro a z
          funext i
          fin_cases i <;> simp [E,smul_eq_mul] <;> ring }
    let d : E := ⟨0,-1 / (2*β)⟩
    have hu : IsUnit d := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,isUnit_iff_ne_zero]
      simp [QuadraticAlgebra.norm_def,d,hb,h2]
    have hq (z : E) : Q (1/2) (e z) = QuadraticAlgebra.norm z / 2 := by
      simp [Q,e,QuadraticAlgebra.norm_def]
      ring
    refine ⟨e,hu.unit,?_,?_,?_,?_⟩
    · intro z t h
      exact QuadraticAlgebra.ext (congrFun h 0) (congrFun h 1)
    · intro v
      constructor
      · rintro ⟨z,rfl⟩
        simp [e]
      · intro hv
        refine ⟨⟨v 0,v 1⟩,?_⟩
        funext i
        fin_cases i <;> simp [e]
        linear_combination -hv
    · intro z
      refine ⟨hq z,?_⟩
      rw [hu.unit_spec]
      simp [QuadraticAlgebra.trace_def,B,Q,w,e,d,E]
      field_simp
      <;> ring
    · constructor
      · rintro ⟨z,hz,he⟩
        rw [hq,div_eq_zero_iff] at he
        have h := he.resolve_right h2
        simp [QuadraticAlgebra.norm_def] at h
        have hi : z.im ≠ 0 := by
          intro hi
          apply hz
          simp [hi] at h
          exact QuadraticAlgebra.ext h hi
        refine ⟨z.re/z.im,?_⟩
        field_simp
        linear_combination h
      · rintro ⟨a,ha⟩
        refine ⟨⟨a,1⟩,fun h => one_ne_zero (congrArg QuadraticAlgebra.im h),?_⟩
        rw [hq]
        simp [QuadraticAlgebra.norm_def,← pow_two,ha]
  · intro h2 E w
    let e : E →ₗ[k] (Fin 3 → k) :=
      { toFun := fun z => ![z.re+β*z.im,z.re,z.im]
        map_add' := by
          intro z t
          funext i
          fin_cases i <;> simp [E] <;> ring
        map_smul' := by
          intro a z
          funext i
          fin_cases i <;> simp [E,smul_eq_mul] <;> ring }
    have hq (z : E) : Q 1 (e z) = QuadraticAlgebra.norm z := by
      simp [Q,e,QuadraticAlgebra.norm_def]
      linear_combination (β*z.re*z.im + β^2*z.im^2)*h2
    refine ⟨e,?_,?_,?_,?_⟩
    · intro z t h
      exact QuadraticAlgebra.ext (congrFun h 1) (congrFun h 2)
    · intro v
      constructor
      · rintro ⟨z,rfl⟩
        simp [e]
        linear_combination (z.re+β*z.im)*h2
      · intro hv
        refine ⟨⟨v 1,v 2⟩,?_⟩
        funext i
        fin_cases i <;> simp [e]
        linear_combination hv - v 0 * h2
    · intro z
      refine ⟨hq z,?_⟩
      simp [QuadraticAlgebra.trace_def,B,Q,w,e]
      linear_combination β*z.im*h2
    · constructor
      · rintro ⟨z,hz,he⟩
        rw [hq,QuadraticAlgebra.norm_def] at he
        have hi : z.im ≠ 0 := by
          intro hi
          apply hz
          simp [hi] at he
          exact QuadraticAlgebra.ext he hi
        refine ⟨z.re/z.im,?_⟩
        field_simp
        linear_combination he
      · rintro ⟨a,ha⟩
        refine ⟨⟨a,1⟩,fun h => one_ne_zero (congrArg QuadraticAlgebra.im h),?_⟩
        rw [hq]
        simp [QuadraticAlgebra.norm_def,← pow_two,ha]


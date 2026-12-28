import Mathlib
import Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace

open scoped ComplexOrder in
set_option maxHeartbeats 1200000 in
theorem Conjectures.GeneralizedRamanujan.AdjointBracketPositive : (by
  classical
  exact ∀ (m : ℕ) (P : (Matrix (Fin m) (Fin m) ℂ)ˣ) (E N : Matrix (Fin m) (Fin m) ℂ) (c : ℂ),
    E ≠ 0 → IsNilpotent E →
    star E * (star P.val * P.val) = (star P.val * P.val) * N →
    (E * N - N * E) * E - E * (E * N - N * E) = c • E →
    ∃ a : ℝ, 0 < a ∧ (a : ℂ) = c) := by
  intro m P E N c hE hn hs h
  let D : Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun X => P.val * X * (P⁻¹).val
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by intros; simp [mul_assoc]
      map_add' := by intros; simp [mul_add, add_mul]
      commutes' := by
        intro r
        rw [← Algebra.commutes]
        simp [mul_assoc] }
  let X := D E
  have ne : X ≠ 0 := by
    intro he
    have := congrArg (fun Z => (P⁻¹).val * Z * P.val) he
    exact hE (by simpa [X,D,mul_assoc] using this)
  have ns : star X = D N := by
    change star (P.val * E * (P⁻¹).val) = P.val * N * (P⁻¹).val
    rw [star_mul,star_mul]
    have h₁ : star (P⁻¹).val * star P.val = 1 := by rw [← star_mul];simp
    have h₂ : star (P⁻¹).val * (star E * star P.val) * P.val = P.val * N := by
      rw [mul_assoc,mul_assoc,hs,← mul_assoc,← mul_assoc,h₁,one_mul]
    rw [← h₂, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  let Y := X * star X - star X * X
  have yy : star Y = Y := by simp [Y, star_mul]
  have hx : Y * X - X * Y = c • X := by
    have t := congrArg D h
    simpa only [map_sub,map_mul,map_smul,← ns] using t
  have pos (Z : Matrix (Fin m) (Fin m) ℂ) (nz : Z ≠ 0) :
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) = (Z * star Z).trace := by
    rw [Matrix.star_eq_conjTranspose]
    have h₁ := Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose Z).trace_nonneg
    have h₂ := mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp nz
    refine ⟨_,lt_of_le_of_ne h₁.1 ?_,Complex.ext rfl h₁.2⟩
    exact fun he => h₂ (Complex.ext he.symm h₁.2.symm)
  obtain ⟨x,xp,xe⟩ := pos X ne
  have ny : Y ≠ 0 := by
    intro h0
    let e : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'
    have eq : e X * e (star X) - e (star X) * e X = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, show X * star X - star X * X = 0 from h0,map_zero]
    have t := Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace _ (e X) (e (star X))
      ((hn.map D).map e) (by rw [eq, mul_zero, zero_mul])
    rw [← map_mul] at t
    change LinearMap.trace ℂ _ (Matrix.toLin' (X * star X)) = 0 at t
    rw [Matrix.trace_toLin'_eq,← xe] at t
    exact xp.ne' (Complex.ofReal_eq_zero.mp t)
  obtain ⟨y,yp,ye⟩ := pos Y ny
  have t : (y : ℂ) = c * x := by
    rw [ye,yy,xe,show Y * Y = Y * (X * star X - star X * X) from rfl,
      mul_sub,Matrix.trace_sub,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle Y (star X) X]
    rw [← Matrix.trace_sub,← sub_mul,hx,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  refine ⟨y/x,div_pos yp xp,?_⟩
  rw [Complex.ofReal_div,div_eq_iff (by exact_mod_cast xp.ne')]
  exact t

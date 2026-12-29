import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Setup

/-! On a preserved isotropic line the determinant of a lift is its
eigenvalue times a square. Both coordinate choices work in characteristic two. -/
namespace TJ.Spin

variable {k : Type} [Field k]

theorem isotropic_det {u : Vec k} (hn : u ≠ 0) (hu : Q 1 u = 0)
    {D : M2 k} {t : k} (h : D * ad 1 u = ad 1 (t • u) * D) :
    ∃ b : k, D.det = t * b^2 := by
  have he (i j : Fin 2) := congrArg (fun M : M2 k => M i j) h
  have he' : u 0 * u 1 + u 2 ^ 2 = 0 := by simpa only [Q,one_mul] using hu
  rw [Matrix.det_fin_two]
  by_cases ha : u 0 ≠ 0
  · have h₀ := he 0 1
    have h₁ := he 1 1
    simp [Matrix.mul_apply,Fin.sum_univ_two,ad] at h₀ h₁
    refine ⟨(u 2 * D 0 1 + u 0 * D 1 1) / u 0,?_⟩
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 2 ha)]
    linear_combination u 0 * D 1 1 * h₀ - u 0 * D 0 1 * h₁ - t * (D 0 1)^2 * he'
  have hb : u 1 ≠ 0 := by
    intro hz
    apply hn
    have hc : u 2 = 0 := by simpa [not_ne_iff.mp ha,hz] using he'
    funext i
    fin_cases i <;> simp [not_ne_iff.mp ha,hz,hc]
  have h₀ := he 0 0
  have h₁ := he 1 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,ad] at h₀ h₁
  refine ⟨(u 1 * D 0 0 - u 2 * D 1 0) / u 1,?_⟩
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 2 hb)]
  linear_combination u 1 * D 0 0 * h₁ - u 1 * D 1 0 * h₀ - t * (D 1 0)^2 * he'

theorem value_eigen {X : M3 k} {u : Vec k} (hn : u ≠ 0) (hu : Q 1 u = 0)
    {t : k} (he : X.mulVec u = t • u) (ord : k → ℤ)
    (ho : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
    (s : ℂ) (hs : s = 1 ∨ s = -1) {c : ℂ} (hv : value 1 X ord s c) :
    c = s ^ ord t := by
  obtain ⟨D,hD,rfl,h⟩ := hv
  have h' := h u
  rw [he] at h'
  obtain ⟨b,hb⟩ := isotropic_det hn hu h'
  have ht : t ≠ 0 := fun hz => hD (by rw [hb,hz,zero_mul])
  have hbn : b ≠ 0 := fun hz => hD (by rw [hb,hz];simp)
  have hs' : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsq : s ^ (2 : ℤ) = 1 := by rcases hs with rfl|rfl <;> norm_num
  rw [hb,ho t _ ht (pow_ne_zero _ hbn),sq,ho _ _ hbn hbn,← two_mul,
    zpow_add₀ hs',zpow_mul,hsq,one_zpow,mul_one]

end TJ.Spin

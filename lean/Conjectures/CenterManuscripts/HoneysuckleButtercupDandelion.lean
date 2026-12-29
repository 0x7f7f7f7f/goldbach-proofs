import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.HoneysuckleButtercupDandelion : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y u v U V : ℚ, b ≠ 0 → a ^ 2 - 4 * b ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (0, a, 0, b, 0)).toAffine.Equation x y → (W (0, a, 0, b, 0)).toAffine.Equation u v → (W (0, a, 0, b, 0)).toAffine.Equation U V → V ≠ 0 → (((W (0, a, 0, b, 0)).toAffine.Equation (((y + v) / (x - u)) ^ 2 - a - x - u) (((y + v) / (x - u)) * (x - (((y + v) / (x - u)) ^ 2 - a - x - u)) - y)) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (((y - v) / (x - u)) * (x - (((y - v) / (x - u)) ^ 2 - a - x - u)) - y)) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation (((y + v) / (x - u)) ^ 2 - a - x - u) (- (((y + v) / (x - u)) * (x - (((y + v) / (x - u)) ^ 2 - a - x - u)) - y))) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (- (((y - v) / (x - u)) * (x - (((y - v) / (x - u)) ^ 2 - a - x - u)) - y))) ∧ ((((y + v) / (x - u)) ^ 2 - a - x - u) * (((y - v) / (x - u)) ^ 2 - a - x - u) = ((x * u - b) / (x - u)) ^ 2) ∧ ((((y + v) / (x - u)) ^ 2 - a - x - u) - (((y - v) / (x - u)) ^ 2 - a - x - u) = 4 * y * v / (x - u) ^ 2) ∧ ((((y + v) / (x - u)) ^ 2 - a - x - u) + (((y - v) / (x - u)) ^ 2 - a - x - u) = 2 * (y ^ 2 + v ^ 2) / (x - u) ^ 2 - 2 * a - 2 * x - 2 * u) ∧ ((((y + v) / (x - u)) ^ 2 - a - x - u) - (((y - v) / (x - u)) ^ 2 - a - x - u) ≠ 0) ∧ (((((y + v) / (x - u)) ^ 2 - a - x - u) + a + x + u) * (x - u) ^ 2 = (y + v) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 - a - x - u) + a + x + u) * (x - u) ^ 2 = (y - v) ^ 2) ∧ ((((y + v) / (x - u)) * (x - (((y + v) / (x - u)) ^ 2 - a - x - u)) - y) + y = ((y + v) / (x - u)) * (x - (((y + v) / (x - u)) ^ 2 - a - x - u))) ∧ ((((y - v) / (x - u)) * (x - (((y - v) / (x - u)) ^ 2 - a - x - u)) - y) + y = ((y - v) / (x - u)) * (x - (((y - v) / (x - u)) ^ 2 - a - x - u))) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation 0 0) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation x (- y)) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation u (- v)) ∧ (V ^ 2 = U ^ 3 + a * U ^ 2 + b * U) ∧ ((W (0, a, 0, b, 0)).toAffine.Equation U (- V)) ∧ ((W (0, a, 0, b, 0)).b₂ = 4 * a) ∧ ((W (0, a, 0, b, 0)).b₄ = 2 * b) ∧ ((W (0, a, 0, b, 0)).b₆ = 0) ∧ ((W (0, a, 0, b, 0)).b₈ = - b ^ 2) ∧ ((W (0, a, 0, b, 0)).c₄ = 16 * (a ^ 2 - 3 * b)) ∧ ((W (0, a, 0, b, 0)).c₆ = 32 * a * (9 * b - 2 * a ^ 2)) ∧ ((W (0, a, 0, b, 0)).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b)) ∧ ((W (0, a, 0, b, 0)).Δ ≠ 0) ∧ ((W (0, a, 0, b, 0)).c₄ ^ 3 - (W (0, a, 0, b, 0)).c₆ ^ 2 = 1728 * (W (0, a, 0, b, 0)).Δ) ∧ (y ^ 2 = x * (x ^ 2 + a * x + b)) ∧ (v ^ 2 = u * (u ^ 2 + a * u + b)) ∧ (y = v → (((y - v) / (x - u)) ^ 2 - a - x - u) = - a - x - u) ∧ (y = - v → (((y + v) / (x - u)) ^ 2 - a - x - u) = - a - x - u) ∧ ((((y + v) / (x - u)) ^ 2 - a - x - u) * (x - u) ^ 2 = (y + v) ^ 2 - (a + x + u) * (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) * (x - u) ^ 2 = (y - v) ^ 2 - (a + x + u) * (x - u) ^ 2))) := by
  intro W a b x y u v U V hb hdisc hxu hy hv hPx hQu hUV hV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
    linear_combination hPx
  have hQ : v ^ 2 = u ^ 3 + a * u ^ 2 + b * u := by
    linear_combination hQu
  have hUVeq : V ^ 2 = U ^ 3 + a * U ^ 2 + b * U := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 = u ^ 3 + a * u ^ 2 + b * u →
      (W (0, a, 0, b, 0)).toAffine.Equation (((y + w) / (x - u)) ^ 2 - a - x - u)
        (((y + w) / (x - u)) * (x - (((y + w) / (x - u)) ^ 2 - a - x - u)) - y) := by
    intro w hw
    set m := (y + w) / (x - u) with hm_def
    set s := m ^ 2 - a - x - u with hs_def
    have hm : m * (x - u) = y + w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (w - y) = - (x ^ 2 + x * u + u ^ 2 + a * (x + u) + b) := by
      apply mul_left_cancel₀ hxu'
      linear_combination (w - y) * hm + hw - hP
    have hcoeff : b + 2 * m ^ 2 * x - 2 * m * y = x * u + s * (x + u) := by
      linear_combination m * hm + hmv - (x + u) * hs_def
    have hconst : (y - m * x) ^ 2 = x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = - (u * y + x * w) := by
        linear_combination - x * hm
      have hsq : ((x - u) * (y - m * x)) ^ 2 = (u * y + x * w) ^ 2 := by
        rw [hlin]
        ring
      have hright : (x - u) ^ 2 * (x * u * s) =
          x * u * (y + w) ^ 2 - x * u * (a + x + u) * (x - u) ^ 2 := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * (m * (x - u) + (y + w)) * hm
      have hmid : (u * y + x * w) ^ 2 =
          x * u * (y + w) ^ 2 - x * u * (a + x + u) * (x - u) ^ 2 := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * (y - m * x) ^ 2 = ((x - u) * (y - m * x)) ^ 2 := by ring
        _ = (u * y + x * w) ^ 2 := hsq
        _ = x * u * (y + w) ^ 2 - x * u * (a + x + u) * (x - u) ^ 2 := hmid
        _ = (x - u) ^ 2 * (x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + a * z ^ 2 + b * z - (m * (z - x) + y) ^ 2 =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def + z * hcoeff - hconst
    have hseq : s ^ 3 + a * s ^ 2 + b * s = (m * (x - s) - y) ^ 2 := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (x - s) - y) ^ 2 + 0 * s * (m * (x - s) - y) + 0 * (m * (x - s) - y) =
      s ^ 3 + a * s ^ 2 + b * s + 0
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (0, a, 0, b, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (((y - v) / (x - u)) * (x - (((y - v) / (x - u)) ^ 2 - a - x - u)) - y) := by
    have h := key (- v) (by linear_combination hQ)
    rwa [show y + - v = y - v by ring] at h
  have hneg : ∀ p q : ℚ, (W (0, a, 0, b, 0)).toAffine.Equation p q → (W (0, a, 0, b, 0)).toAffine.Equation p (- q) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q) ^ 2 + 0 * p * (- q) + 0 * (- q) = p ^ 3 + a * p ^ 2 + b * p + 0
    linear_combination hpq
  have hAplus : (y + v) ^ 2 - (a + x + u) * (x - u) ^ 2 =
      ((x + u) * (x * u + b) + 2 * a * x * u) + 2 * y * v := by
    linear_combination hP + hQ
  have hAminus : (y - v) ^ 2 - (a + x + u) * (x - u) ^ 2 =
      ((x + u) * (x * u + b) + 2 * a * x * u) - 2 * y * v := by
    linear_combination hP + hQ
  have hSform : (((y + v) / (x - u)) ^ 2 - a - x - u) =
      (((x + u) * (x * u + b) + 2 * a * x * u) + 2 * y * v) / (x - u) ^ 2 := by
    calc (((y + v) / (x - u)) ^ 2 - a - x - u) = ((y + v) ^ 2 - (a + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (((x + u) * (x * u + b) + 2 * a * x * u) + 2 * y * v) / (x - u) ^ 2 := by
          rw [hAplus]
  have hTform : (((y - v) / (x - u)) ^ 2 - a - x - u) =
      (((x + u) * (x * u + b) + 2 * a * x * u) - 2 * y * v) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 - a - x - u) = ((y - v) ^ 2 - (a + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (((x + u) * (x * u + b) + 2 * a * x * u) - 2 * y * v) / (x - u) ^ 2 := by
          rw [hAminus]
  have hprod : (((x + u) * (x * u + b) + 2 * a * x * u) + 2 * y * v) *
      (((x + u) * (x * u + b) + 2 * a * x * u) - 2 * y * v) =
      (x * u - b) ^ 2 * (x - u) ^ 2 := by
    have hyv : y ^ 2 * v ^ 2 = (x ^ 3 + a * x ^ 2 + b * x) * (u ^ 3 + a * u ^ 2 + b * u) := by
      rw [hP, hQ]
    linear_combination - 4 * hyv
  have hdiff : (((y + v) / (x - u)) ^ 2 - a - x - u) - (((y - v) / (x - u)) ^ 2 - a - x - u) = 4 * y * v / (x - u) ^ 2 := by
    field_simp [hxu'] <;> ring
  have hs2 : (W (0, a, 0, b, 0)).b₂ = 4 * a := by
    show (0 : ℚ) ^ 2 + 4 * a = 4 * a
    ring
  have hs4 : (W (0, a, 0, b, 0)).b₄ = 2 * b := by
    show 2 * b + 0 * 0 = 2 * b
    ring
  have hs6 : (W (0, a, 0, b, 0)).b₆ = 0 := by
    show (0 : ℚ) ^ 2 + 4 * 0 = 0
    ring
  have hs8 : (W (0, a, 0, b, 0)).b₈ = - b ^ 2 := by
    show (0 : ℚ) ^ 2 * 0 + 4 * a * 0 - 0 * 0 * b + a * (0 : ℚ) ^ 2 - b ^ 2 = - b ^ 2
    ring
  have hsc4 : (W (0, a, 0, b, 0)).c₄ = 16 * (a ^ 2 - 3 * b) := by
    show (W (0, a, 0, b, 0)).b₂ ^ 2 - 24 * (W (0, a, 0, b, 0)).b₄ = 16 * (a ^ 2 - 3 * b)
    rw [hs2, hs4]
    ring
  have hsc6 : (W (0, a, 0, b, 0)).c₆ = 32 * a * (9 * b - 2 * a ^ 2) := by
    show - (W (0, a, 0, b, 0)).b₂ ^ 3 + 36 * (W (0, a, 0, b, 0)).b₂ * (W (0, a, 0, b, 0)).b₄ - 216 * (W (0, a, 0, b, 0)).b₆ =
      32 * a * (9 * b - 2 * a ^ 2)
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (0, a, 0, b, 0)).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
    show - (W (0, a, 0, b, 0)).b₂ ^ 2 * (W (0, a, 0, b, 0)).b₈ - 8 * (W (0, a, 0, b, 0)).b₄ ^ 3 - 27 * (W (0, a, 0, b, 0)).b₆ ^ 2 +
      9 * (W (0, a, 0, b, 0)).b₂ * (W (0, a, 0, b, 0)).b₄ * (W (0, a, 0, b, 0)).b₆ = 16 * b ^ 2 * (a ^ 2 - 4 * b)
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, hdiff, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + a * x ^ 2 + b * x + 0
      linear_combination hP), hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show v ^ 2 + 0 * u * v + 0 * v = u ^ 3 + a * u ^ 2 + b * u + 0
      linear_combination hQ), hUVeq, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show V ^ 2 + 0 * U * V + 0 * V = U ^ 3 + a * U ^ 2 + b * U + 0
      linear_combination hUVeq), hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSform, hTform, div_mul_div_comm, hprod]
    field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · rw [hdiff]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hy) hv)
      (pow_ne_zero 2 hxu')
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · ring
  · ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + a * (0 : ℚ) ^ 2 + b * 0 + 0
    ring
  · rw [hsD]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hdisc
  · rw [hsc4, hsc6, hsD]
    ring
  · linear_combination hP
  · linear_combination hQ
  · intro h
    rw [h]
    simp
  · intro h
    have h2 : y + v = 0 := by linear_combination h
    rw [h2]
    simp
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring

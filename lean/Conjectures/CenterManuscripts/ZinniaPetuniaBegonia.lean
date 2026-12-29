import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.ZinniaPetuniaBegonia : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y u v U V : ℚ, b ≠ 0 → 16 * a ^ 3 + 27 * b ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (0, a, b, 0, 0)).toAffine.Equation x y → (W (0, a, b, 0, 0)).toAffine.Equation u v → (W (0, a, b, 0, 0)).toAffine.Equation U V → V ≠ 0 → (((W (0, a, b, 0, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - a - x - u) - x) + y)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation (((y + v + b) / (x - u)) ^ 2 - a - x - u) (((y + v + b) / (x - u)) * ((((y + v + b) / (x - u)) ^ 2 - a - x - u) - x) + y)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - a - x - u) - x) + y) - b)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation (((y + v + b) / (x - u)) ^ 2 - a - x - u) (- (((y + v + b) / (x - u)) * ((((y + v + b) / (x - u)) ^ 2 - a - x - u) - x) + y) - b)) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) * (((y + v + b) / (x - u)) ^ 2 - a - x - u) = (x ^ 2 * u ^ 2 - b ^ 2 * (a + x + u)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) - (((y + v + b) / (x - u)) ^ 2 - a - x - u) = (- 4 * y * v - 2 * b * (y + v) - b ^ 2) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) + (((y + v + b) / (x - u)) ^ 2 - a - x - u) = (2 * y ^ 2 + 2 * v ^ 2 + 2 * b * (y + v) + b ^ 2) / (x - u) ^ 2 - 2 * a - 2 * x - 2 * u) ∧ (((((y - v) / (x - u)) ^ 2 - a - x - u) + a + x + u) * (x - u) ^ 2 = (y - v) ^ 2) ∧ (((((y + v + b) / (x - u)) ^ 2 - a - x - u) + a + x + u) * (x - u) ^ 2 = (y + v + b) ^ 2) ∧ ((((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - a - x - u) - x) + y) - y = ((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - a - x - u) - x)) ∧ ((((y + v + b) / (x - u)) * ((((y + v + b) / (x - u)) ^ 2 - a - x - u) - x) + y) - y = ((y + v + b) / (x - u)) * ((((y + v + b) / (x - u)) ^ 2 - a - x - u) - x)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation 0 0) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation 0 (- b)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation (- a) (- b)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation x (- y - b)) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation u (- v - b)) ∧ (V ^ 2 + b * V = U ^ 3 + a * U ^ 2) ∧ ((W (0, a, b, 0, 0)).toAffine.Equation U (- V - b)) ∧ ((W (0, a, b, 0, 0)).b₂ = 4 * a) ∧ ((W (0, a, b, 0, 0)).b₄ = 0) ∧ ((W (0, a, b, 0, 0)).b₆ = b ^ 2) ∧ ((W (0, a, b, 0, 0)).b₈ = a * b ^ 2) ∧ ((W (0, a, b, 0, 0)).c₄ = 16 * a ^ 2) ∧ ((W (0, a, b, 0, 0)).c₆ = - 64 * a ^ 3 - 216 * b ^ 2) ∧ ((W (0, a, b, 0, 0)).Δ = - b ^ 2 * (16 * a ^ 3 + 27 * b ^ 2)) ∧ ((W (0, a, b, 0, 0)).Δ ≠ 0) ∧ ((W (0, a, b, 0, 0)).c₄ ^ 3 - (W (0, a, b, 0, 0)).c₆ ^ 2 = 1728 * (W (0, a, b, 0, 0)).Δ) ∧ (y ^ 2 + b * y = x ^ 2 * (x + a)) ∧ (v ^ 2 + b * v = u ^ 2 * (u + a)) ∧ (y = v → (((y - v) / (x - u)) ^ 2 - a - x - u) = - a - x - u) ∧ (y = - v - b → (((y + v + b) / (x - u)) ^ 2 - a - x - u) = - a - x - u) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) * (x - u) ^ 2 = (y - v) ^ 2 - (a + x + u) * (x - u) ^ 2) ∧ ((((y + v + b) / (x - u)) ^ 2 - a - x - u) * (x - u) ^ 2 = (y + v + b) ^ 2 - (a + x + u) * (x - u) ^ 2) ∧ (((y - v) / (x - u)) * (x - u) = y - v) ∧ (((y + v + b) / (x - u)) * (x - u) = y + v + b))) := by
  intro W a b x y u v U V hb hdisc hxu hy hv hPx hQu hUV hV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 + b * y = x ^ 3 + a * x ^ 2 := by
    linear_combination hPx
  have hQ : v ^ 2 + b * v = u ^ 3 + a * u ^ 2 := by
    linear_combination hQu
  have hUVeq : V ^ 2 + b * V = U ^ 3 + a * U ^ 2 := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 + b * w = u ^ 3 + a * u ^ 2 →
      (W (0, a, b, 0, 0)).toAffine.Equation (((y - w) / (x - u)) ^ 2 - a - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 - a - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 - a - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w + b) = x ^ 2 + x * u + u ^ 2 + a * (x + u) := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w + b) * hm + hP - hw
    have hcoeff : 2 * m ^ 2 * x - 2 * m * y - b * m = x * u + s * (x + u) := by
      linear_combination m * hm - hmv - (x + u) * hs_def
    have hconst : (y - m * x) ^ 2 + b * (y - m * x) = x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (x * u * s) =
          x * u * (y - w) ^ 2 - x * u * (a + x + u) * (x - u) ^ 2 := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * (m * (x - u) + (y - w)) * hm
      have hmid : (x * w - u * y) ^ 2 + b * (x - u) * (x * w - u * y) =
          x * u * (y - w) ^ 2 - x * u * (a + x + u) * (x - u) ^ 2 := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * ((y - m * x) ^ 2 + b * (y - m * x)) =
            ((x - u) * (y - m * x)) ^ 2 +
              b * (x - u) * ((x - u) * (y - m * x)) := by ring
        _ = (x * w - u * y) ^ 2 + b * (x - u) * (x * w - u * y) := by rw [hlin]
        _ = x * u * (y - w) ^ 2 - x * u * (a + x + u) * (x - u) ^ 2 := hmid
        _ = (x - u) ^ 2 * (x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + a * z ^ 2 -
        ((m * (z - x) + y) ^ 2 + b * (m * (z - x) + y)) =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def + z * hcoeff - hconst
    have hseq : s ^ 3 + a * s ^ 2 =
        (m * (s - x) + y) ^ 2 + b * (m * (s - x) + y) := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + 0 * s * (m * (s - x) + y) +
        b * (m * (s - x) + y) = s ^ 3 + a * s ^ 2 + 0 * s + 0
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (0, a, b, 0, 0)).toAffine.Equation (((y + v + b) / (x - u)) ^ 2 - a - x - u) (((y + v + b) / (x - u)) * ((((y + v + b) / (x - u)) ^ 2 - a - x - u) - x) + y) := by
    have h := key (- v - b) (by linear_combination hQ)
    rwa [show y - (- v - b) = y + v + b by ring] at h
  have hneg : ∀ p q : ℚ, (W (0, a, b, 0, 0)).toAffine.Equation p q →
      (W (0, a, b, 0, 0)).toAffine.Equation p (- q - b) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q - b) ^ 2 + 0 * p * (- q - b) + b * (- q - b) =
      p ^ 3 + a * p ^ 2 + 0 * p + 0
    linear_combination hpq
  have hAminus : (y - v) ^ 2 - (a + x + u) * (x - u) ^ 2 = (x * u * (x + u) + 2 * a * x * u) - (2 * y * v + b * (y + v)) := by
    linear_combination hP + hQ
  have hAplus : (y + v + b) ^ 2 - (a + x + u) * (x - u) ^ 2 =
      (x * u * (x + u) + 2 * a * x * u) + (2 * y * v + b * (y + v)) + b ^ 2 := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 - a - x - u) = ((x * u * (x + u) + 2 * a * x * u) - (2 * y * v + b * (y + v))) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 - a - x - u) = ((y - v) ^ 2 - (a + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * a * x * u) - (2 * y * v + b * (y + v))) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v + b) / (x - u)) ^ 2 - a - x - u) = ((x * u * (x + u) + 2 * a * x * u) + (2 * y * v + b * (y + v)) + b ^ 2) / (x - u) ^ 2 := by
    calc (((y + v + b) / (x - u)) ^ 2 - a - x - u) = ((y + v + b) ^ 2 - (a + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * a * x * u) + (2 * y * v + b * (y + v)) + b ^ 2) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : ((x * u * (x + u) + 2 * a * x * u) - (2 * y * v + b * (y + v))) * ((x * u * (x + u) + 2 * a * x * u) + (2 * y * v + b * (y + v)) + b ^ 2) =
      (x - u) ^ 2 * (x ^ 2 * u ^ 2 - b ^ 2 * (a + x + u)) := by
    linear_combination - (b ^ 2 + 4 * u ^ 3 + 4 * a * u ^ 2) * hP -
      (b ^ 2 + 4 * y ^ 2 + 4 * b * y) * hQ
  have heq00 : (W (0, a, b, 0, 0)).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + b * 0 = (0 : ℚ) ^ 3 + a * (0 : ℚ) ^ 2 + 0 * 0 + 0
    ring
  have heq0b : (W (0, a, b, 0, 0)).toAffine.Equation 0 (- b) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- b) ^ 2 + 0 * 0 * (- b) + b * (- b) =
      (0 : ℚ) ^ 3 + a * (0 : ℚ) ^ 2 + 0 * 0 + 0
    ring
  have heqab : (W (0, a, b, 0, 0)).toAffine.Equation (- a) (- b) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- b) ^ 2 + 0 * (- a) * (- b) + b * (- b) =
      (- a) ^ 3 + a * (- a) ^ 2 + 0 * (- a) + 0
    ring
  have hs2 : (W (0, a, b, 0, 0)).b₂ = 4 * a := by
    show (0 : ℚ) ^ 2 + 4 * a = 4 * a
    ring
  have hs4 : (W (0, a, b, 0, 0)).b₄ = 0 := by
    show 2 * (0 : ℚ) + 0 * b = 0
    ring
  have hs6 : (W (0, a, b, 0, 0)).b₆ = b ^ 2 := by
    show b ^ 2 + 4 * (0 : ℚ) = b ^ 2
    ring
  have hs8 : (W (0, a, b, 0, 0)).b₈ = a * b ^ 2 := by
    show (0 : ℚ) ^ 2 * 0 + 4 * a * 0 - 0 * b * 0 + a * b ^ 2 - (0 : ℚ) ^ 2 =
      a * b ^ 2
    ring
  have hsc4 : (W (0, a, b, 0, 0)).c₄ = 16 * a ^ 2 := by
    show (W (0, a, b, 0, 0)).b₂ ^ 2 - 24 * (W (0, a, b, 0, 0)).b₄ = 16 * a ^ 2
    rw [hs2, hs4]
    ring
  have hsc6 : (W (0, a, b, 0, 0)).c₆ = - 64 * a ^ 3 - 216 * b ^ 2 := by
    show - (W (0, a, b, 0, 0)).b₂ ^ 3 + 36 * (W (0, a, b, 0, 0)).b₂ * (W (0, a, b, 0, 0)).b₄ - 216 * (W (0, a, b, 0, 0)).b₆ =
      - 64 * a ^ 3 - 216 * b ^ 2
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (0, a, b, 0, 0)).Δ = - b ^ 2 * (16 * a ^ 3 + 27 * b ^ 2) := by
    show - (W (0, a, b, 0, 0)).b₂ ^ 2 * (W (0, a, b, 0, 0)).b₈ - 8 * (W (0, a, b, 0, 0)).b₄ ^ 3 - 27 * (W (0, a, b, 0, 0)).b₆ ^ 2 +
      9 * (W (0, a, b, 0, 0)).b₂ * (W (0, a, b, 0, 0)).b₄ * (W (0, a, b, 0, 0)).b₆ = - b ^ 2 * (16 * a ^ 3 + 27 * b ^ 2)
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    heq00, heq0b, heqab, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show y ^ 2 + 0 * x * y + b * y = x ^ 3 + a * x ^ 2 + 0 * x + 0
      linear_combination hP), hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show v ^ 2 + 0 * u * v + b * v = u ^ 3 + a * u ^ 2 + 0 * u + 0
      linear_combination hQ), hUVeq, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show V ^ 2 + 0 * U * V + b * V = U ^ 3 + a * U ^ 2 + 0 * U + 0
      linear_combination hUVeq), hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPform, hQform, div_mul_div_comm, hprod]
    field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · ring
  · ring
  · rw [hsD]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb)) hdisc
  · rw [hsc4, hsc6, hsD]
    ring
  · linear_combination hP
  · linear_combination hQ
  · intro h
    rw [h]
    simp
  · intro h
    have h2 : y + v + b = 0 := by linear_combination h
    rw [h2]
    simp
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring

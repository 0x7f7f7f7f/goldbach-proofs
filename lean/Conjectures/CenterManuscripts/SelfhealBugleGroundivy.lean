import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.SelfhealBugleGroundivy : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y u v U V : ℚ, - 64 * a ^ 3 * c + 16 * a ^ 2 * b ^ 2 + 288 * a * b * c - 64 * b ^ 3 - 432 * c ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (0, a, 0, b, c)).toAffine.Equation x y → (W (0, a, 0, b, c)).toAffine.Equation u v → (W (0, a, 0, b, c)).toAffine.Equation U V → V ≠ 0 → (((W (0, a, 0, b, c)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - a - x - u) - x) + y)) ∧ ((W (0, a, 0, b, c)).toAffine.Equation (((y + v) / (x - u)) ^ 2 - a - x - u) (((y + v) / (x - u)) * ((((y + v) / (x - u)) ^ 2 - a - x - u) - x) + y)) ∧ ((W (0, a, 0, b, c)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - a - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - a - x - u) - x) + y))) ∧ ((W (0, a, 0, b, c)).toAffine.Equation (((y + v) / (x - u)) ^ 2 - a - x - u) (- (((y + v) / (x - u)) * ((((y + v) / (x - u)) ^ 2 - a - x - u) - x) + y))) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) * (((y + v) / (x - u)) ^ 2 - a - x - u) = ((x * u) ^ 2 - 2 * b * x * u - 4 * c * (x + u) - 4 * a * c + b ^ 2) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) - (((y + v) / (x - u)) ^ 2 - a - x - u) = - (4 * (y * v)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - a - x - u) + (((y + v) / (x - u)) ^ 2 - a - x - u) = (2 * x * u * (x + u) + 4 * a * x * u + 2 * b * (x + u) + 4 * c) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 - a - x - u) + a + x + u) * (x - u) ^ 2 = (y - v) ^ 2) ∧ (((((y + v) / (x - u)) ^ 2 - a - x - u) + a + x + u) * (x - u) ^ 2 = (y + v) ^ 2) ∧ ((W (0, a, 0, b, c)).toAffine.Equation x (- y)) ∧ ((W (0, a, 0, b, c)).toAffine.Equation u (- v)) ∧ (V ^ 2 = U ^ 3 + a * U ^ 2 + b * U + c) ∧ ((W (0, a, 0, b, c)).toAffine.Equation U (- V)) ∧ ((W (0, a, 0, b, c)).b₂ = 4 * a) ∧ ((W (0, a, 0, b, c)).b₄ = 2 * b) ∧ ((W (0, a, 0, b, c)).b₆ = 4 * c) ∧ ((W (0, a, 0, b, c)).b₈ = 4 * a * c - b ^ 2) ∧ ((W (0, a, 0, b, c)).c₄ = 16 * a ^ 2 - 24 * (2 * b)) ∧ ((W (0, a, 0, b, c)).c₆ = - 64 * a ^ 3 + 288 * a * b - 864 * c) ∧ ((W (0, a, 0, b, c)).Δ = - 64 * a ^ 3 * c + 16 * a ^ 2 * b ^ 2 + 288 * a * b * c - 64 * b ^ 3 - 432 * c ^ 2) ∧ ((W (0, a, 0, b, c)).Δ ≠ 0) ∧ ((W (0, a, 0, b, c)).c₄ ^ 3 - (W (0, a, 0, b, c)).c₆ ^ 2 = 1728 * (W (0, a, 0, b, c)).Δ) ∧ (y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) ∧ (v ^ 2 = u ^ 3 + a * u ^ 2 + b * u + c) ∧ (((y - v) / (x - u)) * (y + v) = x ^ 2 + x * u + u ^ 2 + a * (x + u) + b))) := by
  intro W a b c x y u v U V hdisc hxu hy hv hPx hQu hUV hV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c := by
    linear_combination hPx
  have hQ : v ^ 2 = u ^ 3 + a * u ^ 2 + b * u + c := by
    linear_combination hQu
  have hUVeq : V ^ 2 = U ^ 3 + a * U ^ 2 + b * U + c := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 = u ^ 3 + a * u ^ 2 + b * u + c →
      (W (0, a, 0, b, c)).toAffine.Equation (((y - w) / (x - u)) ^ 2 - a - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 - a - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 - a - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w) = x ^ 2 + x * u + u ^ 2 + a * (x + u) + b := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w) * hm + hP - hw
    have hcoeff : 2 * m * (y - m * x) = b - x * u - s * (x + u) := by
      linear_combination (x + u) * hs_def + hmv - m * hm
    have hconst : (y - m * x) ^ 2 = c + x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (c + x * u * s) =
          (x - u) ^ 2 * c + x * u * ((y - w) ^ 2 -
            (a + x + u) * (x - u) ^ 2) := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * ((x - u) * m + (y - w)) * hm
      have hmid : (x * w - u * y) ^ 2 =
          (x - u) ^ 2 * c + x * u * ((y - w) ^ 2 -
            (a + x + u) * (x - u) ^ 2) := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * ((y - m * x) ^ 2) =
            ((x - u) * (y - m * x)) ^ 2 := by ring
        _ = (x * w - u * y) ^ 2 := by rw [hlin]
        _ = (x - u) ^ 2 * c +
              x * u * ((y - w) ^ 2 - (a + x + u) * (x - u) ^ 2) := hmid
        _ = (x - u) ^ 2 * (c + x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + a * z ^ 2 + b * z + c -
        (m * (z - x) + y) ^ 2 = (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def - z * hcoeff - hconst
    have hseq : s ^ 3 + a * s ^ 2 + b * s + c =
        (m * (s - x) + y) ^ 2 := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + 0 * s * (m * (s - x) + y) +
        0 * (m * (s - x) + y) = s ^ 3 + a * s ^ 2 + b * s + c
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (0, a, 0, b, c)).toAffine.Equation (((y + v) / (x - u)) ^ 2 - a - x - u) (((y + v) / (x - u)) * ((((y + v) / (x - u)) ^ 2 - a - x - u) - x) + y) := by
    have h := key (- v) (by linear_combination hQ)
    rwa [show y - (- v) = y + v by ring] at h
  have hneg : ∀ p q : ℚ, (W (0, a, 0, b, c)).toAffine.Equation p q →
      (W (0, a, 0, b, c)).toAffine.Equation p (- q) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q) ^ 2 + 0 * p * (- q) + 0 * (- q) =
      p ^ 3 + a * p ^ 2 + b * p + c
    linear_combination hpq
  have hAminus : (y - v) ^ 2 - (a + x + u) * (x - u) ^ 2 =
      (x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) - (2 * y * v) := by
    linear_combination hP + hQ
  have hAplus : (y + v) ^ 2 - (a + x + u) * (x - u) ^ 2 =
      (x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) + (2 * y * v) := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 - a - x - u) = ((x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) - (2 * y * v)) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 - a - x - u) = ((y - v) ^ 2 - (a + x + u) * (x - u) ^ 2) /
          (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) - (2 * y * v)) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v) / (x - u)) ^ 2 - a - x - u) = ((x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) + (2 * y * v)) / (x - u) ^ 2 := by
    calc (((y + v) / (x - u)) ^ 2 - a - x - u) = ((y + v) ^ 2 - (a + x + u) * (x - u) ^ 2) /
          (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) + (2 * y * v)) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : ((x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) - (2 * y * v)) * ((x * u * (x + u) + 2 * a * x * u + b * (x + u) + 2 * c) + (2 * y * v)) =
      (x - u) ^ 2 * ((x * u) ^ 2 - 2 * b * x * u - 4 * c * (x + u) -
        4 * a * c + b ^ 2) := by
    linear_combination - (4 * v ^ 2) * hP -
      (4 * (x ^ 3 + a * x ^ 2 + b * x + c)) * hQ
  have hs2 : (W (0, a, 0, b, c)).b₂ = 4 * a := by
    show (0 : ℚ) ^ 2 + 4 * a = 4 * a
    ring
  have hs4 : (W (0, a, 0, b, c)).b₄ = 2 * b := by
    show 2 * b + (0 : ℚ) * (0 : ℚ) = 2 * b
    ring
  have hs6 : (W (0, a, 0, b, c)).b₆ = 4 * c := by
    show (0 : ℚ) ^ 2 + 4 * c = 4 * c
    ring
  have hs8 : (W (0, a, 0, b, c)).b₈ = 4 * a * c - b ^ 2 := by
    show (0 : ℚ) ^ 2 * c + 4 * a * c - (0 : ℚ) * (0 : ℚ) * b +
        a * (0 : ℚ) ^ 2 - b ^ 2 = 4 * a * c - b ^ 2
    ring
  have hsc4 : (W (0, a, 0, b, c)).c₄ = 16 * a ^ 2 - 24 * (2 * b) := by
    show (W (0, a, 0, b, c)).b₂ ^ 2 - 24 * (W (0, a, 0, b, c)).b₄ = 16 * a ^ 2 - 24 * (2 * b)
    rw [hs2, hs4]
    ring
  have hsc6 : (W (0, a, 0, b, c)).c₆ = - 64 * a ^ 3 + 288 * a * b - 864 * c := by
    show - (W (0, a, 0, b, c)).b₂ ^ 3 + 36 * (W (0, a, 0, b, c)).b₂ * (W (0, a, 0, b, c)).b₄ - 216 * (W (0, a, 0, b, c)).b₆ =
      - 64 * a ^ 3 + 288 * a * b - 864 * c
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (0, a, 0, b, c)).Δ =
      - 64 * a ^ 3 * c + 16 * a ^ 2 * b ^ 2 + 288 * a * b * c -
        64 * b ^ 3 - 432 * c ^ 2 := by
    show - (W (0, a, 0, b, c)).b₂ ^ 2 * (W (0, a, 0, b, c)).b₈ - 8 * (W (0, a, 0, b, c)).b₄ ^ 3 - 27 * (W (0, a, 0, b, c)).b₆ ^ 2 +
      9 * (W (0, a, 0, b, c)).b₂ * (W (0, a, 0, b, c)).b₄ * (W (0, a, 0, b, c)).b₆ =
      - 64 * a ^ 3 * c + 16 * a ^ 2 * b ^ 2 + 288 * a * b * c -
        64 * b ^ 3 - 432 * c ^ 2
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, ?_, ?_, ?_, ?_,
    hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + a * x ^ 2 + b * x + c
      linear_combination hP), hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show v ^ 2 + 0 * u * v + 0 * v = u ^ 3 + a * u ^ 2 + b * u + c
      linear_combination hQ), hUVeq, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show V ^ 2 + 0 * U * V + 0 * V = U ^ 3 + a * U ^ 2 + b * U + c
      linear_combination hUVeq), hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hPform, hQform, div_mul_div_comm, hprod]
    field_simp [hxu'] <;> ring
  · rw [hPform, hQform]
    field_simp [hxu'] <;> ring
  · rw [hPform, hQform]
    field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · rw [hsD]
    exact hdisc
  · rw [hsc4, hsc6, hsD]
    ring
  · linear_combination hP
  · linear_combination hQ
  · field_simp [hxu']
    linear_combination hP - hQ

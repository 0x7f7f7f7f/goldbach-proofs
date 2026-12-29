import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.MaukaAchiraCubio : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d x y u v U V : ℚ, -(a ^ 2 + 4 * b) ^ 2 * (-a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * c ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, b, c, d, 0)).toAffine.Equation x y → (W (a, b, c, d, 0)).toAffine.Equation u v → (W (a, b, c, d, 0)).toAffine.Equation U V → V ≠ 0 → (((W (a, b, c, d, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, c, d, 0)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, c, d, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - c)) ∧ ((W (a, b, c, d, 0)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (- (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y) - a * (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - c)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) * (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (x ^ 2 * u ^ 2 - 2 * d * x * u - a * c * x * u - c ^ 2 * x - c ^ 2 * u + a * c * d - b * c ^ 2 + d ^ 2) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = - (a ^ 2 * x * u + a * c * x + a * c * u + c ^ 2 + 2 * a * u * y + 2 * a * x * v + 2 * c * y + 2 * c * v + 4 * y * v) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (2 * x * u * (x + u) + a ^ 2 * x * u + a * c * x + a * c * u + 4 * b * x * u + c ^ 2 + 2 * d * x + 2 * d * u) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y + v + a * u + c) ^ 2 + a * (y + v + a * u + c) * (x - u)) ∧ ((W (a, b, c, d, 0)).toAffine.Equation x (- y - a * x - c)) ∧ ((W (a, b, c, d, 0)).toAffine.Equation u (- v - a * u - c)) ∧ (V ^ 2 + a * U * V + c * V = U ^ 3 + b * U ^ 2 + d * U) ∧ ((W (a, b, c, d, 0)).toAffine.Equation U (- V - a * U - c)) ∧ ((W (a, b, c, d, 0)).b₂ = a ^ 2 + 4 * b) ∧ ((W (a, b, c, d, 0)).b₄ = a * c + 2 * d) ∧ ((W (a, b, c, d, 0)).b₆ = c ^ 2) ∧ ((W (a, b, c, d, 0)).b₈ = -a * c * d + b * c ^ 2 - d ^ 2) ∧ ((W (a, b, c, d, 0)).c₄ = (a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)) ∧ ((W (a, b, c, d, 0)).c₆ = -(a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * c ^ 2) ∧ ((W (a, b, c, d, 0)).Δ = -(a ^ 2 + 4 * b) ^ 2 * (-a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * c ^ 2) ∧ ((W (a, b, c, d, 0)).Δ ≠ 0) ∧ ((W (a, b, c, d, 0)).c₄ ^ 3 - (W (a, b, c, d, 0)).c₆ ^ 2 = 1728 * (W (a, b, c, d, 0)).Δ) ∧ (y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x) ∧ (v ^ 2 + a * u * v + c * v = u ^ 3 + b * u ^ 2 + d * u) ∧ (((y - v) / (x - u)) * (y + v + a * u + c) + a * y = x ^ 2 + x * u + u ^ 2 + b * (x + u) + d))) := by
  intro W a b c d x y u v U V hdisc hxu hy hv hPx hQu hUV hV
  have hPx0 := hPx
  have hQu0 := hQu
  have hUV0 := hUV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x := by
    linear_combination hPx
  have hQ : v ^ 2 + a * u * v + c * v = u ^ 3 + b * u ^ 2 + d * u := by
    linear_combination hQu
  have hUVeq : V ^ 2 + a * U * V + c * V = U ^ 3 + b * U ^ 2 + d * U := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 + a * u * w + c * w = u ^ 3 + b * u ^ 2 + d * u →
      (W (a, b, c, d, 0)).toAffine.Equation (((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - b - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - b - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 + a * m - b - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w + a * u + c) + a * y =
        x ^ 2 + x * u + u ^ 2 + b * (x + u) + d := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w + a * u + c) * hm + hP - hw
    have hcoeff : 2 * m * (y - m * x) + a * (y - m * x) + c * m =
        d - x * u - s * (x + u) := by
      linear_combination (x + u) * hs_def + hmv - m * hm
    have hconst : (y - m * x) ^ 2 + c * (y - m * x) = x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (x * u * s) =
          x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
            (b + x + u) * (x - u) ^ 2) := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * ((x - u) * m + (y - w) + a * (x - u)) * hm
      have hmid : (x * w - u * y) ^ 2 + c * (x - u) * (x * w - u * y) =
          x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
            (b + x + u) * (x - u) ^ 2) := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * ((y - m * x) ^ 2 + c * (y - m * x)) =
            ((x - u) * (y - m * x)) ^ 2 +
              c * (x - u) * ((x - u) * (y - m * x)) := by ring
        _ = (x * w - u * y) ^ 2 + c * (x - u) * (x * w - u * y) := by
            rw [hlin]
        _ = x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
              (b + x + u) * (x - u) ^ 2) := hmid
        _ = (x - u) ^ 2 * (x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + b * z ^ 2 + d * z -
        ((m * (z - x) + y) ^ 2 + a * z * (m * (z - x) + y) +
          c * (m * (z - x) + y)) =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def - z * hcoeff - hconst
    have hseq : s ^ 3 + b * s ^ 2 + d * s =
        (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) +
          c * (m * (s - x) + y) := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) +
        c * (m * (s - x) + y) = s ^ 3 + b * s ^ 2 + d * s + 0
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (a, b, c, d, 0)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y) := by
    have h := key (- v - a * u - c) (by linear_combination hQ)
    rwa [show y - (- v - a * u - c) = y + v + a * u + c by ring] at h
  have hneg : ∀ p q : ℚ, (W (a, b, c, d, 0)).toAffine.Equation p q →
      (W (a, b, c, d, 0)).toAffine.Equation p (- q - a * p - c) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q - a * p - c) ^ 2 + a * p * (- q - a * p - c) +
        c * (- q - a * p - c) =
      p ^ 3 + b * p ^ 2 + d * p + 0
    linear_combination hpq
  have hAminus : (y - v) ^ 2 + a * (y - v) * (x - u) -
      (b + x + u) * (x - u) ^ 2 = (x * u * (x + u) + 2 * b * x * u + d * (x + u) - a * u * y - a * x * v - c * y - c * v - 2 * y * v) := by
    linear_combination hP + hQ
  have hAplus : (y + v + a * u + c) ^ 2 + a * (y + v + a * u + c) * (x - u) -
      (b + x + u) * (x - u) ^ 2 = (x * u * (x + u) + 2 * b * x * u + d * (x + u) + a ^ 2 * x * u + a * c * (x + u) + c ^ 2 + a * u * y + a * x * v + c * y + c * v + 2 * y * v) := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) = (x * u * (x + u) + 2 * b * x * u + d * (x + u) - a * u * y - a * x * v - c * y - c * v - 2 * y * v) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) = ((y - v) ^ 2 + a * (y - v) * (x - u) -
          (b + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (x * u * (x + u) + 2 * b * x * u + d * (x + u) - a * u * y - a * x * v - c * y - c * v - 2 * y * v) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (x * u * (x + u) + 2 * b * x * u + d * (x + u) + a ^ 2 * x * u + a * c * (x + u) + c ^ 2 + a * u * y + a * x * v + c * y + c * v + 2 * y * v) / (x - u) ^ 2 := by
    calc (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = ((y + v + a * u + c) ^ 2 + a * (y + v + a * u + c) * (x - u) -
          (b + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (x * u * (x + u) + 2 * b * x * u + d * (x + u) + a ^ 2 * x * u + a * c * (x + u) + c ^ 2 + a * u * y + a * x * v + c * y + c * v + 2 * y * v) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : (x * u * (x + u) + 2 * b * x * u + d * (x + u) - a * u * y - a * x * v - c * y - c * v - 2 * y * v) * (x * u * (x + u) + 2 * b * x * u + d * (x + u) + a ^ 2 * x * u + a * c * (x + u) + c ^ 2 + a * u * y + a * x * v + c * y + c * v + 2 * y * v) =
      (x - u) ^ 2 * (x ^ 2 * u ^ 2 - 2 * d * x * u - a * c * x * u -
        c ^ 2 * x - c ^ 2 * u + a * c * d - b * c ^ 2 + d ^ 2) := by
    linear_combination (- (a * u + c) ^ 2 - 4 * b * u ^ 2 - 4 * d * u -
      4 * u ^ 3) * hP + (- (2 * y + a * x + c) ^ 2) * hQ
  have hs2 : (W (a, b, c, d, 0)).b₂ = a ^ 2 + 4 * b := by
    show a ^ 2 + 4 * b = a ^ 2 + 4 * b
    ring
  have hs4 : (W (a, b, c, d, 0)).b₄ = a * c + 2 * d := by
    show 2 * d + a * c = a * c + 2 * d
    ring
  have hs6 : (W (a, b, c, d, 0)).b₆ = c ^ 2 := by
    show c ^ 2 + 4 * 0 = c ^ 2
    ring
  have hs8 : (W (a, b, c, d, 0)).b₈ = -a * c * d + b * c ^ 2 - d ^ 2 := by
    show a ^ 2 * 0 + 4 * b * 0 - a * c * d + b * c ^ 2 - d ^ 2 =
      -a * c * d + b * c ^ 2 - d ^ 2
    ring
  have hsc4 : (W (a, b, c, d, 0)).c₄ = (a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d) := by
    show (W (a, b, c, d, 0)).b₂ ^ 2 - 24 * (W (a, b, c, d, 0)).b₄ = (a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)
    rw [hs2, hs4]
  have hsc6 : (W (a, b, c, d, 0)).c₆ =
      -(a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * c ^ 2 := by
    show - (W (a, b, c, d, 0)).b₂ ^ 3 + 36 * (W (a, b, c, d, 0)).b₂ * (W (a, b, c, d, 0)).b₄ - 216 * (W (a, b, c, d, 0)).b₆ =
      -(a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * c ^ 2
    rw [hs2, hs4, hs6]
  have hsD : (W (a, b, c, d, 0)).Δ =
      -(a ^ 2 + 4 * b) ^ 2 * (-a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * c ^ 2 := by
    show - (W (a, b, c, d, 0)).b₂ ^ 2 * (W (a, b, c, d, 0)).b₈ - 8 * (W (a, b, c, d, 0)).b₄ ^ 3 - 27 * (W (a, b, c, d, 0)).b₆ ^ 2 +
      9 * (W (a, b, c, d, 0)).b₂ * (W (a, b, c, d, 0)).b₄ * (W (a, b, c, d, 0)).b₆ =
      -(a ^ 2 + 4 * b) ^ 2 * (-a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * c ^ 2
    rw [hs2, hs8, hs4, hs6]
  have hb8rel : (W (a, b, c, d, 0)).b₈ = ((W (a, b, c, d, 0)).b₂ * (W (a, b, c, d, 0)).b₆ - (W (a, b, c, d, 0)).b₄ ^ 2) / 4 := by
    rw [hs2, hs4, hs6, hs8]
    ring
  have hident : (W (a, b, c, d, 0)).c₄ ^ 3 - (W (a, b, c, d, 0)).c₆ ^ 2 = 1728 * (W (a, b, c, d, 0)).Δ := by
    show ((W (a, b, c, d, 0)).b₂ ^ 2 - 24 * (W (a, b, c, d, 0)).b₄) ^ 3 -
        (- (W (a, b, c, d, 0)).b₂ ^ 3 + 36 * (W (a, b, c, d, 0)).b₂ * (W (a, b, c, d, 0)).b₄ - 216 * (W (a, b, c, d, 0)).b₆) ^ 2 =
      1728 * (- (W (a, b, c, d, 0)).b₂ ^ 2 * (W (a, b, c, d, 0)).b₈ - 8 * (W (a, b, c, d, 0)).b₄ ^ 3 - 27 * (W (a, b, c, d, 0)).b₆ ^ 2 +
        9 * (W (a, b, c, d, 0)).b₂ * (W (a, b, c, d, 0)).b₄ * (W (a, b, c, d, 0)).b₆)
    rw [hb8rel]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, ?_, ?_, ?_, ?_,
    hneg _ _ hPx0, hneg _ _ hQu0, hUVeq, hneg _ _ hUV0,
    hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPform, hQform, div_mul_div_comm, hprod]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hxu')
  · rw [hPform, hQform, ← sub_div]
    congr 1
    ring
  · rw [hPform, hQform]
    field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · rw [hsD]
    exact hdisc
  · exact hident
  · linear_combination hP
  · linear_combination hQ
  · field_simp [hxu']
    linear_combination hP - hQ

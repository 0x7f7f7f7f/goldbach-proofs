import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.PurslaneAmaranthOrach : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y u v U V : ℚ, a ^ 5 * b * c + a ^ 4 * c ^ 2 + a ^ 3 * b ^ 3 - 30 * a ^ 2 * b ^ 2 * c - 96 * a * b * c ^ 2 - 27 * b ^ 4 - 64 * c ^ 3 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, 0, b, c, 0)).toAffine.Equation x y → (W (a, 0, b, c, 0)).toAffine.Equation u v → (W (a, 0, b, c, 0)).toAffine.Equation U V → V ≠ 0 → (((W (a, 0, b, c, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - b)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (- (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y) - a * (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - b)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) * (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = ((x * u) ^ 2 - a * b * x * u - 2 * c * x * u + a * b * c + c ^ 2 - b ^ 2 * (x + u)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = - (a ^ 2 * x * u + a * b * x + 2 * a * x * v + a * b * u + b ^ 2 + 2 * b * v + 2 * a * u * y + 2 * b * y + 4 * y * v) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = (a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + 2 * c * (x + u) + 2 * x * u * (x + u)) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y + v + a * u + b) ^ 2 + a * (y + v + a * u + b) * (x - u)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation x (- y - a * x - b)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation u (- v - a * u - b)) ∧ (V ^ 2 + a * U * V + b * V = U ^ 3 + c * U) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation U (- V - a * U - b)) ∧ ((W (a, 0, b, c, 0)).b₂ = a ^ 2) ∧ ((W (a, 0, b, c, 0)).b₄ = a * b + 2 * c) ∧ ((W (a, 0, b, c, 0)).b₆ = b ^ 2) ∧ ((W (a, 0, b, c, 0)).b₈ = - a * b * c - c ^ 2) ∧ ((W (a, 0, b, c, 0)).c₄ = a ^ 4 - 24 * a * b - 48 * c) ∧ ((W (a, 0, b, c, 0)).c₆ = 36 * a ^ 3 * b + 72 * a ^ 2 * c - 216 * b ^ 2 - a ^ 6) ∧ ((W (a, 0, b, c, 0)).Δ = a ^ 5 * b * c + a ^ 4 * c ^ 2 + a ^ 3 * b ^ 3 - 30 * a ^ 2 * b ^ 2 * c - 96 * a * b * c ^ 2 - 27 * b ^ 4 - 64 * c ^ 3) ∧ ((W (a, 0, b, c, 0)).Δ ≠ 0) ∧ ((W (a, 0, b, c, 0)).c₄ ^ 3 - (W (a, 0, b, c, 0)).c₆ ^ 2 = 1728 * (W (a, 0, b, c, 0)).Δ) ∧ (y ^ 2 + a * x * y + b * y = x ^ 3 + c * x) ∧ (v ^ 2 + a * u * v + b * v = u ^ 3 + c * u) ∧ (((y - v) / (x - u)) * (y + v + a * x + b) = x ^ 2 + x * u + u ^ 2 + c - a * v))) := by
  intro W a b c x y u v U V hdisc hxu hy hv hPx hQu hUV hV
  have hPx0 := hPx
  have hQu0 := hQu
  have hUV0 := hUV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 + a * x * y + b * y = x ^ 3 + c * x := by
    linear_combination hPx
  have hQ : v ^ 2 + a * u * v + b * v = u ^ 3 + c * u := by
    linear_combination hQu
  have hUVeq : V ^ 2 + a * U * V + b * V = U ^ 3 + c * U := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 + a * u * w + b * w = u ^ 3 + c * u →
      (W (a, 0, b, c, 0)).toAffine.Equation (((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 + a * m - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w + a * x + b) = x ^ 2 + x * u + u ^ 2 + c - a * w := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w + a * x + b) * hm + hP - hw
    have hcoeff : 2 * m * (y - m * x) + a * (y - m * x) + b * m = c - x * u - s * (x + u) := by
      linear_combination (x + u) * hs_def + hmv - (a + m) * hm
    have hconst : (y - m * x) ^ 2 + b * (y - m * x) = x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (x * u * s) =
          x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
            (x + u) * (x - u) ^ 2) := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * ((x - u) * m + (y - w) + a * (x - u)) * hm
      have hmid : (x * w - u * y) ^ 2 + b * (x - u) * (x * w - u * y) =
          x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
            (x + u) * (x - u) ^ 2) := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * ((y - m * x) ^ 2 + b * (y - m * x)) =
            ((x - u) * (y - m * x)) ^ 2 + b * (x - u) * ((x - u) * (y - m * x)) := by ring
        _ = (x * w - u * y) ^ 2 + b * (x - u) * (x * w - u * y) := by
            rw [hlin]
        _ = x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
              (x + u) * (x - u) ^ 2) := hmid
        _ = (x - u) ^ 2 * (x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + c * z -
        ((m * (z - x) + y) ^ 2 + a * z * (m * (z - x) + y) + b * (m * (z - x) + y)) =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def - z * hcoeff - hconst
    have hseq : s ^ 3 + c * s =
        (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) + b * (m * (s - x) + y) := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) +
        b * (m * (s - x) + y) = s ^ 3 + 0 * s ^ 2 + c * s + 0
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (a, 0, b, c, 0)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y) := by
    have h := key (- v - a * u - b) (by linear_combination hQ)
    rwa [show y - (- v - a * u - b) = y + v + a * u + b by ring] at h
  have hneg : ∀ p q : ℚ, (W (a, 0, b, c, 0)).toAffine.Equation p q →
      (W (a, 0, b, c, 0)).toAffine.Equation p (- q - a * p - b) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q - a * p - b) ^ 2 + a * p * (- q - a * p - b) + b * (- q - a * p - b) =
      p ^ 3 + 0 * p ^ 2 + c * p + 0
    linear_combination hpq
  have hAminus : (y - v) ^ 2 + a * (y - v) * (x - u) - (x + u) * (x - u) ^ 2 = (x * u * (x + u) + c * (x + u) - a * (u * y + v * x) - b * (y + v) - 2 * y * v) := by
    linear_combination hP + hQ
  have hAplus : (y + v + a * u + b) ^ 2 + a * (y + v + a * u + b) * (x - u) - (x + u) * (x - u) ^ 2 = (x * u * (x + u) + c * (x + u) + a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + a * (u * y + v * x) + b * (y + v) + 2 * y * v) := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) = (x * u * (x + u) + c * (x + u) - a * (u * y + v * x) - b * (y + v) - 2 * y * v) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) = ((y - v) ^ 2 + a * (y - v) * (x - u) - (x + u) * (x - u) ^ 2) /
          (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (x * u * (x + u) + c * (x + u) - a * (u * y + v * x) - b * (y + v) - 2 * y * v) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = (x * u * (x + u) + c * (x + u) + a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + a * (u * y + v * x) + b * (y + v) + 2 * y * v) / (x - u) ^ 2 := by
    calc (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = ((y + v + a * u + b) ^ 2 + a * (y + v + a * u + b) * (x - u) - (x + u) * (x - u) ^ 2) /
          (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (x * u * (x + u) + c * (x + u) + a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + a * (u * y + v * x) + b * (y + v) + 2 * y * v) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : (x * u * (x + u) + c * (x + u) - a * (u * y + v * x) - b * (y + v) - 2 * y * v) * (x * u * (x + u) + c * (x + u) + a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + a * (u * y + v * x) + b * (y + v) + 2 * y * v) =
      (x - u) ^ 2 * ((x * u) ^ 2 - a * b * x * u - 2 * c * x * u + a * b * c + c ^ 2 - b ^ 2 * (x + u)) := by
    linear_combination (- a ^ 2 * u ^ 2 - 2 * a * b * u - 4 * a * u * v - b ^ 2 - 4 * b * v - 4 * v ^ 2) * hP +
      (- a ^ 2 * x ^ 2 - 2 * a * b * x - b ^ 2 - 4 * c * x - 4 * x ^ 3) * hQ
  have hs2 : (W (a, 0, b, c, 0)).b₂ = a ^ 2 := by
    show a ^ 2 + 4 * 0 = a ^ 2
    ring
  have hs4 : (W (a, 0, b, c, 0)).b₄ = a * b + 2 * c := by
    show 2 * c + a * b = a * b + 2 * c
    ring
  have hs6 : (W (a, 0, b, c, 0)).b₆ = b ^ 2 := by
    show b ^ 2 + 4 * 0 = b ^ 2
    ring
  have hs8 : (W (a, 0, b, c, 0)).b₈ = - a * b * c - c ^ 2 := by
    show a ^ 2 * 0 + 4 * 0 * 0 - a * b * c + 0 * b ^ 2 - c ^ 2 =
      - a * b * c - c ^ 2
    ring
  have hsc4 : (W (a, 0, b, c, 0)).c₄ = a ^ 4 - 24 * a * b - 48 * c := by
    show (W (a, 0, b, c, 0)).b₂ ^ 2 - 24 * (W (a, 0, b, c, 0)).b₄ = a ^ 4 - 24 * a * b - 48 * c
    rw [hs2, hs4]
    ring
  have hsc6 : (W (a, 0, b, c, 0)).c₆ = 36 * a ^ 3 * b + 72 * a ^ 2 * c - 216 * b ^ 2 - a ^ 6 := by
    show - (W (a, 0, b, c, 0)).b₂ ^ 3 + 36 * (W (a, 0, b, c, 0)).b₂ * (W (a, 0, b, c, 0)).b₄ - 216 * (W (a, 0, b, c, 0)).b₆ =
      36 * a ^ 3 * b + 72 * a ^ 2 * c - 216 * b ^ 2 - a ^ 6
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (a, 0, b, c, 0)).Δ =
      a ^ 5 * b * c + a ^ 4 * c ^ 2 + a ^ 3 * b ^ 3 - 30 * a ^ 2 * b ^ 2 * c - 96 * a * b * c ^ 2 - 27 * b ^ 4 - 64 * c ^ 3 := by
    show - (W (a, 0, b, c, 0)).b₂ ^ 2 * (W (a, 0, b, c, 0)).b₈ - 8 * (W (a, 0, b, c, 0)).b₄ ^ 3 - 27 * (W (a, 0, b, c, 0)).b₆ ^ 2 +
      9 * (W (a, 0, b, c, 0)).b₂ * (W (a, 0, b, c, 0)).b₄ * (W (a, 0, b, c, 0)).b₆ =
      a ^ 5 * b * c + a ^ 4 * c ^ 2 + a ^ 3 * b ^ 3 - 30 * a ^ 2 * b ^ 2 * c - 96 * a * b * c ^ 2 - 27 * b ^ 4 - 64 * c ^ 3
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, ?_, ?_, ?_, ?_,
    hneg _ _ hPx0, hneg _ _ hQu0, hUVeq, hneg _ _ hUV0,
    hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_, ?_, ?_, ?_⟩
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

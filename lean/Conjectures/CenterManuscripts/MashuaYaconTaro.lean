import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.MashuaYaconTaro : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d x y u v U V : ℚ, -a ^ 6 * d - 12 * a ^ 4 * b * d + a ^ 4 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 8 * a ^ 2 * b * c ^ 2 + 72 * a ^ 2 * c * d - 64 * b ^ 3 * d + 16 * b ^ 2 * c ^ 2 + 288 * b * c * d - 64 * c ^ 3 - 432 * d ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, b, 0, c, d)).toAffine.Equation x y → (W (a, b, 0, c, d)).toAffine.Equation u v → (W (a, b, 0, c, d)).toAffine.Equation U V → V ≠ 0 → (((W (a, b, 0, c, d)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, 0, c, d)).toAffine.Equation (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) (((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, 0, c, d)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u))) ∧ ((W (a, b, 0, c, d)).toAffine.Equation (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) (- (((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) - x) + y) - a * (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u))) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) * (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) = ((x * u - c) ^ 2 - (a ^ 2 + 4 * b + 4 * x + 4 * u) * d) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) = - (a ^ 2 * x * u + 2 * a * u * y + 2 * a * x * v + 4 * y * v) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) = (2 * x * u * (x + u) + a ^ 2 * x * u + 4 * b * x * u + 2 * c * (x + u) + 4 * d) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y + v + a * u) ^ 2 + a * (y + v + a * u) * (x - u)) ∧ ((W (a, b, 0, c, d)).toAffine.Equation x (- y - a * x)) ∧ ((W (a, b, 0, c, d)).toAffine.Equation u (- v - a * u)) ∧ (V ^ 2 + a * U * V = U ^ 3 + b * U ^ 2 + c * U + d) ∧ ((W (a, b, 0, c, d)).toAffine.Equation U (- V - a * U)) ∧ ((W (a, b, 0, c, d)).b₂ = a ^ 2 + 4 * b) ∧ ((W (a, b, 0, c, d)).b₄ = 2 * c) ∧ ((W (a, b, 0, c, d)).b₆ = 4 * d) ∧ ((W (a, b, 0, c, d)).b₈ = a ^ 2 * d + 4 * b * d - c ^ 2) ∧ ((W (a, b, 0, c, d)).c₄ = a ^ 4 + 8 * a ^ 2 * b + 16 * b ^ 2 - 48 * c) ∧ ((W (a, b, 0, c, d)).c₆ = -a ^ 6 - 12 * a ^ 4 * b - 48 * a ^ 2 * b ^ 2 + 72 * a ^ 2 * c - 64 * b ^ 3 + 288 * b * c - 864 * d) ∧ ((W (a, b, 0, c, d)).Δ = -a ^ 6 * d - 12 * a ^ 4 * b * d + a ^ 4 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 8 * a ^ 2 * b * c ^ 2 + 72 * a ^ 2 * c * d - 64 * b ^ 3 * d + 16 * b ^ 2 * c ^ 2 + 288 * b * c * d - 64 * c ^ 3 - 432 * d ^ 2) ∧ ((W (a, b, 0, c, d)).Δ ≠ 0) ∧ ((W (a, b, 0, c, d)).c₄ ^ 3 - (W (a, b, 0, c, d)).c₆ ^ 2 = 1728 * (W (a, b, 0, c, d)).Δ) ∧ (y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + c * x + d) ∧ (v ^ 2 + a * u * v = u ^ 3 + b * u ^ 2 + c * u + d) ∧ (((y - v) / (x - u)) * (y + v + a * u) + a * y = x ^ 2 + x * u + u ^ 2 + b * (x + u) + c))) := by
  intro W a b c d x y u v U V hdisc hxu hy hv hPx hQu hUV hV
  have hPx0 := hPx
  have hQu0 := hQu
  have hUV0 := hUV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + c * x + d := by
    linear_combination hPx
  have hQ : v ^ 2 + a * u * v = u ^ 3 + b * u ^ 2 + c * u + d := by
    linear_combination hQu
  have hUVeq : V ^ 2 + a * U * V = U ^ 3 + b * U ^ 2 + c * U + d := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 + a * u * w = u ^ 3 + b * u ^ 2 + c * u + d →
      (W (a, b, 0, c, d)).toAffine.Equation (((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - b - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - b - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 + a * m - b - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w + a * u) + a * y =
        x ^ 2 + x * u + u ^ 2 + b * (x + u) + c := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w + a * u) * hm + hP - hw
    have hcoeff : 2 * m * (y - m * x) + a * (y - m * x) =
        c - x * u - s * (x + u) := by
      linear_combination (x + u) * hs_def + hmv - m * hm
    have hconst : (y - m * x) ^ 2 = d + x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (d + x * u * s) =
          (x - u) ^ 2 * d + x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
            (b + x + u) * (x - u) ^ 2) := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * ((x - u) * m + (y - w) + a * (x - u)) * hm
      have hmid : (x * w - u * y) ^ 2 =
          (x - u) ^ 2 * d + x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
            (b + x + u) * (x - u) ^ 2) := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * (y - m * x) ^ 2 =
            ((x - u) * (y - m * x)) ^ 2 := by ring
        _ = (x * w - u * y) ^ 2 := by
            rw [hlin]
        _ = (x - u) ^ 2 * d + x * u * ((y - w) ^ 2 + a * (y - w) * (x - u) -
              (b + x + u) * (x - u) ^ 2) := hmid
        _ = (x - u) ^ 2 * (d + x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + b * z ^ 2 + c * z + d -
        ((m * (z - x) + y) ^ 2 + a * z * (m * (z - x) + y)) =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def - z * hcoeff - hconst
    have hseq : s ^ 3 + b * s ^ 2 + c * s + d =
        (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) +
        0 * (m * (s - x) + y) = s ^ 3 + b * s ^ 2 + c * s + d
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (a, b, 0, c, d)).toAffine.Equation (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) (((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) - x) + y) := by
    have h := key (- v - a * u) (by linear_combination hQ)
    rwa [show y - (- v - a * u) = y + v + a * u by ring] at h
  have hneg : ∀ p q : ℚ, (W (a, b, 0, c, d)).toAffine.Equation p q →
      (W (a, b, 0, c, d)).toAffine.Equation p (- q - a * p) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q - a * p) ^ 2 + a * p * (- q - a * p) + 0 * (- q - a * p) =
      p ^ 3 + b * p ^ 2 + c * p + d
    linear_combination hpq
  have hAminus : (y - v) ^ 2 + a * (y - v) * (x - u) -
      (b + x + u) * (x - u) ^ 2 = (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d - a * u * y - a * x * v - 2 * y * v) := by
    linear_combination hP + hQ
  have hAplus : (y + v + a * u) ^ 2 + a * (y + v + a * u) * (x - u) -
      (b + x + u) * (x - u) ^ 2 = (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d + a ^ 2 * x * u + a * u * y + a * x * v + 2 * y * v) := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) = (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d - a * u * y - a * x * v - 2 * y * v) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) = ((y - v) ^ 2 + a * (y - v) * (x - u) -
          (b + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d - a * u * y - a * x * v - 2 * y * v) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) = (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d + a ^ 2 * x * u + a * u * y + a * x * v + 2 * y * v) / (x - u) ^ 2 := by
    calc (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - b - x - u) = ((y + v + a * u) ^ 2 + a * (y + v + a * u) * (x - u) -
          (b + x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d + a ^ 2 * x * u + a * u * y + a * x * v + 2 * y * v) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d - a * u * y - a * x * v - 2 * y * v) * (x * u * (x + u) + 2 * b * x * u + c * (x + u) + 2 * d + a ^ 2 * x * u + a * u * y + a * x * v + 2 * y * v) =
      (x - u) ^ 2 * ((x * u - c) ^ 2 - (a ^ 2 + 4 * b + 4 * x + 4 * u) * d) := by
    linear_combination (- a ^ 2 * u ^ 2 - 4 * b * u ^ 2 - 4 * c * u - 4 * d -
      4 * u ^ 3) * hP + (- (2 * y + a * x) ^ 2) * hQ
  have hs2 : (W (a, b, 0, c, d)).b₂ = a ^ 2 + 4 * b := by
    show a ^ 2 + 4 * b = a ^ 2 + 4 * b
    ring
  have hs4 : (W (a, b, 0, c, d)).b₄ = 2 * c := by
    show 2 * c + a * 0 = 2 * c
    ring
  have hs6 : (W (a, b, 0, c, d)).b₆ = 4 * d := by
    show 0 ^ 2 + 4 * d = 4 * d
    ring
  have hs8 : (W (a, b, 0, c, d)).b₈ = a ^ 2 * d + 4 * b * d - c ^ 2 := by
    show a ^ 2 * d + 4 * b * d - a * 0 * c + b * 0 ^ 2 - c ^ 2 =
      a ^ 2 * d + 4 * b * d - c ^ 2
    ring
  have hsc4 : (W (a, b, 0, c, d)).c₄ = a ^ 4 + 8 * a ^ 2 * b + 16 * b ^ 2 - 48 * c := by
    show (W (a, b, 0, c, d)).b₂ ^ 2 - 24 * (W (a, b, 0, c, d)).b₄ =
      a ^ 4 + 8 * a ^ 2 * b + 16 * b ^ 2 - 48 * c
    rw [hs2, hs4]
    ring
  have hsc6 : (W (a, b, 0, c, d)).c₆ =
      -a ^ 6 - 12 * a ^ 4 * b - 48 * a ^ 2 * b ^ 2 + 72 * a ^ 2 * c -
      64 * b ^ 3 + 288 * b * c - 864 * d := by
    show - (W (a, b, 0, c, d)).b₂ ^ 3 + 36 * (W (a, b, 0, c, d)).b₂ * (W (a, b, 0, c, d)).b₄ - 216 * (W (a, b, 0, c, d)).b₆ =
      -a ^ 6 - 12 * a ^ 4 * b - 48 * a ^ 2 * b ^ 2 + 72 * a ^ 2 * c -
      64 * b ^ 3 + 288 * b * c - 864 * d
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (a, b, 0, c, d)).Δ =
      -a ^ 6 * d - 12 * a ^ 4 * b * d + a ^ 4 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 8 * a ^ 2 * b * c ^ 2 + 72 * a ^ 2 * c * d - 64 * b ^ 3 * d + 16 * b ^ 2 * c ^ 2 + 288 * b * c * d - 64 * c ^ 3 - 432 * d ^ 2 := by
    show - (W (a, b, 0, c, d)).b₂ ^ 2 * (W (a, b, 0, c, d)).b₈ - 8 * (W (a, b, 0, c, d)).b₄ ^ 3 - 27 * (W (a, b, 0, c, d)).b₆ ^ 2 +
      9 * (W (a, b, 0, c, d)).b₂ * (W (a, b, 0, c, d)).b₄ * (W (a, b, 0, c, d)).b₆ =
      -a ^ 6 * d - 12 * a ^ 4 * b * d + a ^ 4 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 8 * a ^ 2 * b * c ^ 2 + 72 * a ^ 2 * c * d - 64 * b ^ 3 * d + 16 * b ^ 2 * c ^ 2 + 288 * b * c * d - 64 * c ^ 3 - 432 * d ^ 2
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

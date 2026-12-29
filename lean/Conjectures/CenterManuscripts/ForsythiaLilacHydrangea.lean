import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.ForsythiaLilacHydrangea : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y u v U V : ℚ, b ≠ 0 → a ^ 6 + 432 * b ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, 0, 0, 0, b)).toAffine.Equation x y → (W (a, 0, 0, 0, b)).toAffine.Equation u v → (W (a, 0, 0, 0, b)).toAffine.Equation U V → V ≠ 0 → (((W (a, 0, 0, 0, b)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, 0, 0, b)).toAffine.Equation (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) (((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, 0, 0, b)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u))) ∧ ((W (a, 0, 0, 0, b)).toAffine.Equation (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) (- (((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) - x) + y) - a * (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u))) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) * (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) = ((x * u) ^ 2 - 4 * b * (x + u) - a ^ 2 * b) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) = - ((a * u + 2 * v) * (a * x + 2 * y)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) = (a ^ 2 * x * u + 4 * b + 2 * x * u * (x + u)) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y - v) * (y - v + a * (x - u))) ∧ (((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y + v + a * u) * (y + v + a * x)) ∧ ((((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y) - y = ((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x)) ∧ ((((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) - x) + y) - y = ((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) - x)) ∧ ((W (a, 0, 0, 0, b)).toAffine.Equation x (- y - a * x)) ∧ ((W (a, 0, 0, 0, b)).toAffine.Equation u (- v - a * u)) ∧ (V ^ 2 + a * U * V = U ^ 3 + b) ∧ ((W (a, 0, 0, 0, b)).toAffine.Equation U (- V - a * U)) ∧ ((W (a, 0, 0, 0, b)).b₂ = a ^ 2) ∧ ((W (a, 0, 0, 0, b)).b₄ = 0) ∧ ((W (a, 0, 0, 0, b)).b₆ = 4 * b) ∧ ((W (a, 0, 0, 0, b)).b₈ = a ^ 2 * b) ∧ ((W (a, 0, 0, 0, b)).c₄ = a ^ 4) ∧ ((W (a, 0, 0, 0, b)).c₆ = - a ^ 6 - 864 * b) ∧ ((W (a, 0, 0, 0, b)).Δ = - b * (a ^ 6 + 432 * b)) ∧ ((W (a, 0, 0, 0, b)).Δ ≠ 0) ∧ ((W (a, 0, 0, 0, b)).c₄ ^ 3 - (W (a, 0, 0, 0, b)).c₆ ^ 2 = 1728 * (W (a, 0, 0, 0, b)).Δ) ∧ (y ^ 2 + a * x * y = x ^ 3 + b) ∧ (v ^ 2 + a * u * v = u ^ 3 + b) ∧ (y = v → (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) = - x - u) ∧ (y = - v - a * u → (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) = - x - u) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u) - (x + u) * (x - u) ^ 2) ∧ ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) * (x - u) ^ 2 = (y + v + a * u) ^ 2 + a * (y + v + a * u) * (x - u) - (x + u) * (x - u) ^ 2) ∧ (((y - v) / (x - u)) * (x - u) = y - v) ∧ (((y + v + a * u) / (x - u)) * (x - u) = y + v + a * u) ∧ (((y - v) / (x - u)) + ((y + v + a * u) / (x - u)) = (2 * y + a * u) / (x - u)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) * (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) * (x - u) ^ 2 = (x * u) ^ 2 - 4 * b * (x + u) - a ^ 2 * b) ∧ ((x - u) ^ 2 * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u)) = - ((a * u + 2 * v) * (a * x + 2 * y))))) := by
  intro W a b x y u v U V hb hdisc hxu hy hv hPx hQu hUV hV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 + a * x * y = x ^ 3 + b := by
    linear_combination hPx
  have hQ : v ^ 2 + a * u * v = u ^ 3 + b := by
    linear_combination hQu
  have hUVeq : V ^ 2 + a * U * V = U ^ 3 + b := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 + a * u * w = u ^ 3 + b →
      (W (a, 0, 0, 0, b)).toAffine.Equation (((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 + a * ((y - w) / (x - u)) - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 + a * m - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w + a * x) + a * w = x ^ 2 + x * u + u ^ 2 := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w + a * x) * hm + hP - hw
    have hcoeff : 2 * m * (y - m * x) + a * (y - m * x) =
        - x * u - s * (x + u) := by
      linear_combination (x + u) * hs_def + hmv - (a + m) * hm
    have hconst : (y - m * x) ^ 2 = b + x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (b + x * u * s) =
          x * u * (y - w) ^ 2 + a * x * u * (y - w) * (x - u) -
            x * u * (x + u) * (x - u) ^ 2 + b * (x - u) ^ 2 := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * (m * (x - u) + (y - w) + a * (x - u)) * hm
      have hmid : (x * w - u * y) ^ 2 =
          x * u * (y - w) ^ 2 + a * x * u * (y - w) * (x - u) -
            x * u * (x + u) * (x - u) ^ 2 + b * (x - u) ^ 2 := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * (y - m * x) ^ 2 =
            ((x - u) * (y - m * x)) ^ 2 := by ring
        _ = (x * w - u * y) ^ 2 := by rw [hlin]
        _ = x * u * (y - w) ^ 2 + a * x * u * (y - w) * (x - u) -
              x * u * (x + u) * (x - u) ^ 2 + b * (x - u) ^ 2 := hmid
        _ = (x - u) ^ 2 * (b + x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + b -
        ((m * (z - x) + y) ^ 2 + a * z * (m * (z - x) + y)) =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def - z * hcoeff - hconst
    have hseq : s ^ 3 + b =
        (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + a * s * (m * (s - x) + y) +
        0 * (m * (s - x) + y) = s ^ 3 + 0 * s ^ 2 + 0 * s + b
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (a, 0, 0, 0, b)).toAffine.Equation (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) (((y + v + a * u) / (x - u)) * ((((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) - x) + y) := by
    have h := key (- v - a * u) (by linear_combination hQ)
    rwa [show y - (- v - a * u) = y + v + a * u by ring] at h
  have hneg : ∀ p q : ℚ, (W (a, 0, 0, 0, b)).toAffine.Equation p q →
      (W (a, 0, 0, 0, b)).toAffine.Equation p (- q - a * p) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q - a * p) ^ 2 + a * p * (- q - a * p) + 0 * (- q - a * p) =
      p ^ 3 + 0 * p ^ 2 + 0 * p + b
    linear_combination hpq
  have hAminus : (y - v) ^ 2 + a * (y - v) * (x - u) - (x + u) * (x - u) ^ 2 =
      (x * u * (x + u) + 2 * b) - (2 * y * v + a * (u * y + v * x)) := by
    linear_combination hP + hQ
  have hAplus : (y + v + a * u) ^ 2 + a * (y + v + a * u) * (x - u) -
      (x + u) * (x - u) ^ 2 = (x * u * (x + u) + 2 * b) + (2 * y * v + a * (u * y + v * x)) + (a ^ 2 * x * u) := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) = ((x * u * (x + u) + 2 * b) - (2 * y * v + a * (u * y + v * x))) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) = ((y - v) ^ 2 + a * (y - v) * (x - u) -
          (x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * b) - (2 * y * v + a * (u * y + v * x))) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) = ((x * u * (x + u) + 2 * b) + (2 * y * v + a * (u * y + v * x)) + (a ^ 2 * x * u)) / (x - u) ^ 2 := by
    calc (((y + v + a * u) / (x - u)) ^ 2 + a * ((y + v + a * u) / (x - u)) - x - u) = ((y + v + a * u) ^ 2 + a * (y + v + a * u) * (x - u) -
          (x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * b) + (2 * y * v + a * (u * y + v * x)) + (a ^ 2 * x * u)) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : ((x * u * (x + u) + 2 * b) - (2 * y * v + a * (u * y + v * x))) * ((x * u * (x + u) + 2 * b) + (2 * y * v + a * (u * y + v * x)) + (a ^ 2 * x * u)) =
      (x - u) ^ 2 * ((x * u) ^ 2 - 4 * b * (x + u) - a ^ 2 * b) := by
    linear_combination (- (a * u + 2 * v) ^ 2) * hP -
      (a ^ 2 * x ^ 2 + 4 * x ^ 3 + 4 * b) * hQ
  have hs2 : (W (a, 0, 0, 0, b)).b₂ = a ^ 2 := by
    show a ^ 2 + 4 * (0 : ℚ) = a ^ 2
    ring
  have hs4 : (W (a, 0, 0, 0, b)).b₄ = 0 := by
    show 2 * (0 : ℚ) + a * (0 : ℚ) = 0
    ring
  have hs6 : (W (a, 0, 0, 0, b)).b₆ = 4 * b := by
    show (0 : ℚ) ^ 2 + 4 * b = 4 * b
    ring
  have hs8 : (W (a, 0, 0, 0, b)).b₈ = a ^ 2 * b := by
    show a ^ 2 * b + 4 * (0 : ℚ) * b - a * (0 : ℚ) * (0 : ℚ) +
        (0 : ℚ) * (0 : ℚ) ^ 2 - (0 : ℚ) ^ 2 = a ^ 2 * b
    ring
  have hsc4 : (W (a, 0, 0, 0, b)).c₄ = a ^ 4 := by
    show (W (a, 0, 0, 0, b)).b₂ ^ 2 - 24 * (W (a, 0, 0, 0, b)).b₄ = a ^ 4
    rw [hs2, hs4]
    ring
  have hsc6 : (W (a, 0, 0, 0, b)).c₆ = - a ^ 6 - 864 * b := by
    show - (W (a, 0, 0, 0, b)).b₂ ^ 3 + 36 * (W (a, 0, 0, 0, b)).b₂ * (W (a, 0, 0, 0, b)).b₄ - 216 * (W (a, 0, 0, 0, b)).b₆ =
      - a ^ 6 - 864 * b
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (a, 0, 0, 0, b)).Δ = - b * (a ^ 6 + 432 * b) := by
    show - (W (a, 0, 0, 0, b)).b₂ ^ 2 * (W (a, 0, 0, 0, b)).b₈ - 8 * (W (a, 0, 0, 0, b)).b₄ ^ 3 - 27 * (W (a, 0, 0, 0, b)).b₆ ^ 2 +
      9 * (W (a, 0, 0, 0, b)).b₂ * (W (a, 0, 0, 0, b)).b₄ * (W (a, 0, 0, 0, b)).b₆ = - b * (a ^ 6 + 432 * b)
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show y ^ 2 + a * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + b
      linear_combination hP), hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show v ^ 2 + a * u * v + 0 * v = u ^ 3 + 0 * u ^ 2 + 0 * u + b
      linear_combination hQ), hUVeq, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show V ^ 2 + a * U * V + 0 * V = U ^ 3 + 0 * U ^ 2 + 0 * U + b
      linear_combination hUVeq), hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPform, hQform, div_mul_div_comm, hprod]
    field_simp [hxu'] <;> ring
  · rw [hPform, hQform]
    field_simp [hxu'] <;> ring
  · rw [hPform, hQform]
    field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · ring
  · ring
  · rw [hsD]
    exact mul_ne_zero (neg_ne_zero.mpr hb) hdisc
  · rw [hsc4, hsc6, hsD]
    ring
  · linear_combination hP
  · linear_combination hQ
  · intro h
    rw [h]
    simp
  · intro h
    have h2 : y + v + a * u = 0 := by linear_combination h
    rw [h2]
    simp
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · field_simp [hxu'] <;> ring
  · rw [hPform, hQform, div_mul_div_comm, hprod]
    field_simp [hxu'] <;> ring
  · rw [hPform, hQform]
    field_simp [hxu'] <;> ring

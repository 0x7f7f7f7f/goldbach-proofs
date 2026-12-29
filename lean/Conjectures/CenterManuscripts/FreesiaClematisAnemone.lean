import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.FreesiaClematisAnemone : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y u v U V : ℚ, b ≠ 0 → a ^ 4 + 8 * a ^ 2 * b + 16 * b ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (0, 0, a, 0, b)).toAffine.Equation x y → (W (0, 0, a, 0, b)).toAffine.Equation u v → (W (0, 0, a, 0, b)).toAffine.Equation U V → V ≠ 0 → (((W (0, 0, a, 0, b)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - x - u) - x) + y)) ∧ ((W (0, 0, a, 0, b)).toAffine.Equation (((y + v + a) / (x - u)) ^ 2 - x - u) (((y + v + a) / (x - u)) * ((((y + v + a) / (x - u)) ^ 2 - x - u) - x) + y)) ∧ ((W (0, 0, a, 0, b)).toAffine.Equation (((y - v) / (x - u)) ^ 2 - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - x - u) - x) + y) - a)) ∧ ((W (0, 0, a, 0, b)).toAffine.Equation (((y + v + a) / (x - u)) ^ 2 - x - u) (- (((y + v + a) / (x - u)) * ((((y + v + a) / (x - u)) ^ 2 - x - u) - x) + y) - a)) ∧ ((((y - v) / (x - u)) ^ 2 - x - u) * (((y + v + a) / (x - u)) ^ 2 - x - u) = ((x * u) ^ 2 - a ^ 2 * (x + u) - 4 * b * (x + u)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - x - u) - (((y + v + a) / (x - u)) ^ 2 - x - u) = - ((2 * y + a) * (2 * v + a)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 - x - u) + (((y + v + a) / (x - u)) ^ 2 - x - u) = (2 * x * u * (x + u) + 4 * b + a ^ 2) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 - x - u) + x + u) * (x - u) ^ 2 = (y - v) ^ 2) ∧ (((((y + v + a) / (x - u)) ^ 2 - x - u) + x + u) * (x - u) ^ 2 = (y + v + a) ^ 2) ∧ ((((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - x - u) - x) + y) - y = ((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 - x - u) - x)) ∧ ((((y + v + a) / (x - u)) * ((((y + v + a) / (x - u)) ^ 2 - x - u) - x) + y) - y = ((y + v + a) / (x - u)) * ((((y + v + a) / (x - u)) ^ 2 - x - u) - x)) ∧ ((W (0, 0, a, 0, b)).toAffine.Equation x (- y - a)) ∧ ((W (0, 0, a, 0, b)).toAffine.Equation u (- v - a)) ∧ (V ^ 2 + a * V = U ^ 3 + b) ∧ ((W (0, 0, a, 0, b)).toAffine.Equation U (- V - a)) ∧ ((W (0, 0, a, 0, b)).b₂ = 0) ∧ ((W (0, 0, a, 0, b)).b₄ = 0) ∧ ((W (0, 0, a, 0, b)).b₆ = 4 * b + a ^ 2) ∧ ((W (0, 0, a, 0, b)).b₈ = 0) ∧ ((W (0, 0, a, 0, b)).c₄ = 0) ∧ ((W (0, 0, a, 0, b)).c₆ = - 216 * a ^ 2 - 864 * b) ∧ ((W (0, 0, a, 0, b)).Δ = - 27 * a ^ 4 - 216 * a ^ 2 * b - 432 * b ^ 2) ∧ ((W (0, 0, a, 0, b)).Δ ≠ 0) ∧ ((W (0, 0, a, 0, b)).c₄ ^ 3 - (W (0, 0, a, 0, b)).c₆ ^ 2 = 1728 * (W (0, 0, a, 0, b)).Δ) ∧ (y ^ 2 + a * y = x ^ 3 + b) ∧ (v ^ 2 + a * v = u ^ 3 + b) ∧ (y = v → (((y - v) / (x - u)) ^ 2 - x - u) = - x - u) ∧ (y = - v - a → (((y + v + a) / (x - u)) ^ 2 - x - u) = - x - u) ∧ ((((y - v) / (x - u)) ^ 2 - x - u) * (x - u) ^ 2 = (y - v) ^ 2 - (x + u) * (x - u) ^ 2) ∧ ((((y + v + a) / (x - u)) ^ 2 - x - u) * (x - u) ^ 2 = (y + v + a) ^ 2 - (x + u) * (x - u) ^ 2) ∧ (((y - v) / (x - u)) * (x - u) = y - v) ∧ (((y + v + a) / (x - u)) * (x - u) = y + v + a) ∧ (((y - v) / (x - u)) + ((y + v + a) / (x - u)) = (2 * y + a) / (x - u)) ∧ ((((y - v) / (x - u)) ^ 2 - x - u) * (((y + v + a) / (x - u)) ^ 2 - x - u) * (x - u) ^ 2 = (x * u) ^ 2 - a ^ 2 * (x + u) - 4 * b * (x + u)) ∧ ((x - u) ^ 2 * ((((y - v) / (x - u)) ^ 2 - x - u) - (((y + v + a) / (x - u)) ^ 2 - x - u)) = - ((2 * y + a) * (2 * v + a))))) := by
  intro W a b x y u v U V hb hdisc hxu hy hv hPx hQu hUV hV
  have hxu' : x - u ≠ 0 := sub_ne_zero.mpr hxu
  rw [WeierstrassCurve.Affine.equation_iff] at hPx hQu hUV
  have hP : y ^ 2 + a * y = x ^ 3 + b := by
    linear_combination hPx
  have hQ : v ^ 2 + a * v = u ^ 3 + b := by
    linear_combination hQu
  have hUVeq : V ^ 2 + a * V = U ^ 3 + b := by
    linear_combination hUV
  have key : ∀ w : ℚ, w ^ 2 + a * w = u ^ 3 + b →
      (W (0, 0, a, 0, b)).toAffine.Equation (((y - w) / (x - u)) ^ 2 - x - u)
        (((y - w) / (x - u)) * ((((y - w) / (x - u)) ^ 2 - x - u) - x) + y) := by
    intro w hw
    set m := (y - w) / (x - u) with hm_def
    set s := m ^ 2 - x - u with hs_def
    have hm : m * (x - u) = y - w := by
      rw [hm_def]
      field_simp [hxu']
    have hmv : m * (y + w + a) = x ^ 2 + x * u + u ^ 2 := by
      apply mul_left_cancel₀ hxu'
      linear_combination (y + w + a) * hm + hP - hw
    have hcoeff : 2 * m * (y - m * x) + a * m =
        - x * u - s * (x + u) := by
      linear_combination (x + u) * hs_def + hmv - m * hm
    have hconst : (y - m * x) ^ 2 + a * (y - m * x) = b + x * u * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hxu')
      have hlin : (x - u) * (y - m * x) = x * w - u * y := by
        linear_combination - x * hm
      have hright : (x - u) ^ 2 * (b + x * u * s) =
          x * u * (y - w) ^ 2 - x * u * (x + u) * (x - u) ^ 2 +
            b * (x - u) ^ 2 := by
        linear_combination x * u * (x - u) ^ 2 * hs_def +
          x * u * (m * (x - u) + (y - w)) * hm
      have hmid : (x * w - u * y) ^ 2 + a * (x - u) * (x * w - u * y) =
          x * u * (y - w) ^ 2 - x * u * (x + u) * (x - u) ^ 2 +
            b * (x - u) ^ 2 := by
        linear_combination - (x - u) * (u * hP - x * hw)
      calc (x - u) ^ 2 * ((y - m * x) ^ 2 + a * (y - m * x)) =
            ((x - u) * (y - m * x)) ^ 2 +
              a * (x - u) * ((x - u) * (y - m * x)) := by ring
        _ = (x * w - u * y) ^ 2 + a * (x - u) * (x * w - u * y) := by
              rw [hlin]
        _ = x * u * (y - w) ^ 2 - x * u * (x + u) * (x - u) ^ 2 +
              b * (x - u) ^ 2 := hmid
        _ = (x - u) ^ 2 * (b + x * u * s) := hright.symm
    have hfactor : ∀ z : ℚ, z ^ 3 + b -
        ((m * (z - x) + y) ^ 2 + a * (m * (z - x) + y)) =
        (z - x) * (z - u) * (z - s) := by
      intro z
      linear_combination z ^ 2 * hs_def - z * hcoeff - hconst
    have hseq : s ^ 3 + b =
        (m * (s - x) + y) ^ 2 + a * (m * (s - x) + y) := by
      linear_combination hfactor s
    rw [WeierstrassCurve.Affine.equation_iff]
    show (m * (s - x) + y) ^ 2 + 0 * s * (m * (s - x) + y) +
        a * (m * (s - x) + y) = s ^ 3 + 0 * s ^ 2 + 0 * s + b
    linear_combination - hseq
  have hSeq := key v hQ
  have hTeq : (W (0, 0, a, 0, b)).toAffine.Equation (((y + v + a) / (x - u)) ^ 2 - x - u) (((y + v + a) / (x - u)) * ((((y + v + a) / (x - u)) ^ 2 - x - u) - x) + y) := by
    have h := key (- v - a) (by linear_combination hQ)
    rwa [show y - (- v - a) = y + v + a by ring] at h
  have hneg : ∀ p q : ℚ, (W (0, 0, a, 0, b)).toAffine.Equation p q →
      (W (0, 0, a, 0, b)).toAffine.Equation p (- q - a) := by
    intro p q hpq
    rw [WeierstrassCurve.Affine.equation_iff] at hpq ⊢
    show (- q - a) ^ 2 + 0 * p * (- q - a) + a * (- q - a) =
      p ^ 3 + 0 * p ^ 2 + 0 * p + b
    linear_combination hpq
  have hAminus : (y - v) ^ 2 - (x + u) * (x - u) ^ 2 =
      (x * u * (x + u) + 2 * b) - (2 * y * v + a * (y + v)) := by
    linear_combination hP + hQ
  have hAplus : (y + v + a) ^ 2 - (x + u) * (x - u) ^ 2 =
      (x * u * (x + u) + 2 * b) + (2 * y * v + a * (y + v)) + (a ^ 2) := by
    linear_combination hP + hQ
  have hPform : (((y - v) / (x - u)) ^ 2 - x - u) = ((x * u * (x + u) + 2 * b) - (2 * y * v + a * (y + v))) / (x - u) ^ 2 := by
    calc (((y - v) / (x - u)) ^ 2 - x - u) = ((y - v) ^ 2 - (x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * b) - (2 * y * v + a * (y + v))) / (x - u) ^ 2 := by rw [hAminus]
  have hQform : (((y + v + a) / (x - u)) ^ 2 - x - u) = ((x * u * (x + u) + 2 * b) + (2 * y * v + a * (y + v)) + (a ^ 2)) / (x - u) ^ 2 := by
    calc (((y + v + a) / (x - u)) ^ 2 - x - u) = ((y + v + a) ^ 2 - (x + u) * (x - u) ^ 2) / (x - u) ^ 2 := by
          field_simp [hxu'] <;> ring
      _ = ((x * u * (x + u) + 2 * b) + (2 * y * v + a * (y + v)) + (a ^ 2)) / (x - u) ^ 2 := by rw [hAplus]
  have hprod : ((x * u * (x + u) + 2 * b) - (2 * y * v + a * (y + v))) * ((x * u * (x + u) + 2 * b) + (2 * y * v + a * (y + v)) + (a ^ 2)) =
      (x - u) ^ 2 * ((x * u) ^ 2 - a ^ 2 * (x + u) - 4 * b * (x + u)) := by
    linear_combination (- (2 * v + a) ^ 2) * hP -
      (a ^ 2 + 4 * x ^ 3 + 4 * b) * hQ
  have hs2 : (W (0, 0, a, 0, b)).b₂ = 0 := by
    show (0 : ℚ) ^ 2 + 4 * (0 : ℚ) = 0
    ring
  have hs4 : (W (0, 0, a, 0, b)).b₄ = 0 := by
    show 2 * (0 : ℚ) + (0 : ℚ) * a = 0
    ring
  have hs6 : (W (0, 0, a, 0, b)).b₆ = 4 * b + a ^ 2 := by
    show a ^ 2 + 4 * b = 4 * b + a ^ 2
    ring
  have hs8 : (W (0, 0, a, 0, b)).b₈ = 0 := by
    show (0 : ℚ) ^ 2 * b + 4 * (0 : ℚ) * b - (0 : ℚ) * a * (0 : ℚ) +
        (0 : ℚ) * a ^ 2 - (0 : ℚ) ^ 2 = 0
    ring
  have hsc4 : (W (0, 0, a, 0, b)).c₄ = 0 := by
    show (W (0, 0, a, 0, b)).b₂ ^ 2 - 24 * (W (0, 0, a, 0, b)).b₄ = 0
    rw [hs2, hs4]
    ring
  have hsc6 : (W (0, 0, a, 0, b)).c₆ = - 216 * a ^ 2 - 864 * b := by
    show - (W (0, 0, a, 0, b)).b₂ ^ 3 + 36 * (W (0, 0, a, 0, b)).b₂ * (W (0, 0, a, 0, b)).b₄ - 216 * (W (0, 0, a, 0, b)).b₆ =
      - 216 * a ^ 2 - 864 * b
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (0, 0, a, 0, b)).Δ = - 27 * a ^ 4 - 216 * a ^ 2 * b - 432 * b ^ 2 := by
    show - (W (0, 0, a, 0, b)).b₂ ^ 2 * (W (0, 0, a, 0, b)).b₈ - 8 * (W (0, 0, a, 0, b)).b₄ ^ 3 - 27 * (W (0, 0, a, 0, b)).b₆ ^ 2 +
      9 * (W (0, 0, a, 0, b)).b₂ * (W (0, 0, a, 0, b)).b₄ * (W (0, 0, a, 0, b)).b₆ =
      - 27 * a ^ 4 - 216 * a ^ 2 * b - 432 * b ^ 2
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨hSeq, hTeq, hneg _ _ hSeq, hneg _ _ hTeq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show y ^ 2 + 0 * x * y + a * y = x ^ 3 + 0 * x ^ 2 + 0 * x + b
      linear_combination hP), hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show v ^ 2 + 0 * u * v + a * v = u ^ 3 + 0 * u ^ 2 + 0 * u + b
      linear_combination hQ), hUVeq, hneg _ _ (by
      rw [WeierstrassCurve.Affine.equation_iff]
      show V ^ 2 + 0 * U * V + a * V = U ^ 3 + 0 * U ^ 2 + 0 * U + b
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
    have h27 : (-27 : ℚ) ≠ 0 := by norm_num
    have heq : - 27 * a ^ 4 - 216 * a ^ 2 * b - 432 * b ^ 2 =
        -27 * (a ^ 4 + 8 * a ^ 2 * b + 16 * b ^ 2) := by ring
    rw [heq]
    exact mul_ne_zero h27 hdisc
  · rw [hsc4, hsc6, hsD]
    ring
  · linear_combination hP
  · linear_combination hQ
  · intro h
    rw [h]
    simp
  · intro h
    have h2 : y + v + a = 0 := by linear_combination h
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

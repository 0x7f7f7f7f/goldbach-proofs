import Mathlib

theorem Conjectures.CenterManuscripts.QuassiaMyrrhLabdanum : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d e x y U V s : ℚ, 4 * c ^ 3 * e - c ^ 2 * d ^ 2 - 18 * c * d * e + 4 * d ^ 3 + 27 * e ^ 2 ≠ 0 → y ≠ 0 → y ^ 2 = (x ^ 2 + a * x + b) ^ 3 + c * (x ^ 2 + a * x + b) ^ 2 + d * (x ^ 2 + a * x + b) + e → (W (0, c, 0, d, e)).toAffine.Equation U V → V ≠ 0 → U = s ^ 2 + a * s + b → ((W (0, c, 0, d, e)).toAffine.Equation (x ^ 2 + a * x + b) y ∧ (W (0, c, 0, d, e)).toAffine.Equation (x ^ 2 + a * x + b) (- y) ∧ y ^ 2 = ((- a - x) ^ 2 + a * (- a - x) + b) ^ 3 + c * ((- a - x) ^ 2 + a * (- a - x) + b) ^ 2 + d * ((- a - x) ^ 2 + a * (- a - x) + b) + e ∧ (- y) ^ 2 = ((- a - x) ^ 2 + a * (- a - x) + b) ^ 3 + c * ((- a - x) ^ 2 + a * (- a - x) + b) ^ 2 + d * ((- a - x) ^ 2 + a * (- a - x) + b) + e ∧ x ^ 2 + a * x + b = (- a - x) ^ 2 + a * (- a - x) + b ∧ (x ^ 2 + a * x + b) ^ 3 + c * (x ^ 2 + a * x + b) ^ 2 + d * (x ^ 2 + a * x + b) + e ≠ 0 ∧ y ^ 2 = x ^ 6 + 3 * a * x ^ 5 + (3 * a ^ 2 + 3 * b + c) * x ^ 4 + a * (a ^ 2 + 6 * b + 2 * c) * x ^ 3 + (3 * a ^ 2 * b + a ^ 2 * c + 3 * b ^ 2 + 2 * b * c + d) * x ^ 2 + a * (3 * b ^ 2 + 2 * b * c + d) * x + (b ^ 3 + b ^ 2 * c + b * d + e) ∧ V ^ 2 = U ^ 3 + c * U ^ 2 + d * U + e ∧ (W (0, c, 0, d, e)).toAffine.Equation U (- V) ∧ (W (0, c, 0, d, e)).toAffine.Equation (s ^ 2 + a * s + b) V ∧ (W (0, c, 0, d, e)).toAffine.Equation (s ^ 2 + a * s + b) (- V) ∧ V ^ 2 = (s ^ 2 + a * s + b) ^ 3 + c * (s ^ 2 + a * s + b) ^ 2 + d * (s ^ 2 + a * s + b) + e ∧ (- V) ^ 2 = (s ^ 2 + a * s + b) ^ 3 + c * (s ^ 2 + a * s + b) ^ 2 + d * (s ^ 2 + a * s + b) + e ∧ V ^ 2 = ((- a - s) ^ 2 + a * (- a - s) + b) ^ 3 + c * ((- a - s) ^ 2 + a * (- a - s) + b) ^ 2 + d * ((- a - s) ^ 2 + a * (- a - s) + b) + e ∧ (- V) ^ 2 = ((- a - s) ^ 2 + a * (- a - s) + b) ^ 3 + c * ((- a - s) ^ 2 + a * (- a - s) + b) ^ 2 + d * ((- a - s) ^ 2 + a * (- a - s) + b) + e ∧ s ^ 2 + a * s + b = (- a - s) ^ 2 + a * (- a - s) + b ∧ U ^ 3 + c * U ^ 2 + d * U + e ≠ 0 ∧ (W (0, c, 0, d, e)).b₂ = 4 * c ∧ (W (0, c, 0, d, e)).b₄ = 2 * d ∧ (W (0, c, 0, d, e)).b₆ = 4 * e ∧ (W (0, c, 0, d, e)).b₈ = 4 * c * e - d ^ 2 ∧ (W (0, c, 0, d, e)).c₄ = 16 * (c ^ 2 - 3 * d) ∧ (W (0, c, 0, d, e)).c₆ = - 64 * c ^ 3 + 288 * c * d - 864 * e ∧ (W (0, c, 0, d, e)).Δ = - 16 * (4 * c ^ 3 * e - c ^ 2 * d ^ 2 - 18 * c * d * e + 4 * d ^ 3 + 27 * e ^ 2) ∧ (W (0, c, 0, d, e)).Δ ≠ 0)) := by
  intro W a b c d e x y U V s h hy eq eqv hv hu
  subst U
  have ref (z : ℚ) : (-a-z)^2 + a * (-a-z) + b = z^2 + a*z+b := by ring
  have hd : (W (0,c,0,d,e)).Δ = -16 * (4*c^3*e-c^2*d^2-18*c*d*e+4*d^3+27*e^2) := by
    simp [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    <;> ring
  simp [WeierstrassCurve.Affine.equation_iff,W] at eqv
  have hh := pow_ne_zero 2 hy
  have hg := pow_ne_zero 2 hv
  rw [eq] at hh
  rw [eqv] at hg
  simp [hd, h, ref, WeierstrassCurve.Affine.equation_iff, W, eq, eqv, hh, hg,
    WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  all_goals repeat' first | constructor | ring1 | exact mul_ne_zero (by norm_num) h

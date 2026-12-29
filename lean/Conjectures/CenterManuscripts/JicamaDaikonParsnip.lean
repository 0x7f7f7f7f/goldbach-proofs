import Mathlib

/- Shared rational chord identities for all five Weierstrass coefficients. -/
namespace RationalChords

open WeierstrassCurve WeierstrassCurve.Affine

private theorem meeting (C : WeierstrassCurve ℚ) {x y u v : ℚ}
    (hx : C.toAffine.Equation x y) (hu : C.toAffine.Equation u v) (ne : x ≠ u)
    (m : ℚ) (hm : m = (y-v)/(x-u)) :
    let p := m^2 + C.a₁*m - C.a₂ - x - u
    C.toAffine.Equation p (m*(p-x)+y) ∧
      C.toAffine.Equation p (-(m*(p-x)+y) - C.a₁*p - C.a₃) := by
  intro p
  have h := equation_negAdd hx hu (fun eq => ne eq.1)
  rw [slope_of_X_ne ne, ← hm] at h
  exact ⟨h, (equation_neg _ _).mpr h⟩

private theorem crossed (C : WeierstrassCurve ℚ) {x y u v : ℚ}
    (hx : C.toAffine.Equation x y) (hu : C.toAffine.Equation u v) (ne : x ≠ u) :
    let m := (y+v+C.a₁*u+C.a₃)/(x-u)
    let p := m^2 + C.a₁*m - C.a₂ - x - u
    C.toAffine.Equation p (m*(p-x)+y) ∧
      C.toAffine.Equation p (-(m*(p-x)+y) - C.a₁*p - C.a₃) := by
  intro m p
  apply meeting C hx ((equation_neg _ _).mpr hu) ne m
  dsimp only [m, negY]
  congr 1
  ring

private theorem clear_slope (a b x u t : ℚ) (ne : x ≠ u) :
    let m := t / (x-u)
    (m^2 + a*m - b - x - u + b + x + u) * (x-u)^2 = t^2 + a*t*(x-u) := by
  dsimp only
  field_simp [sub_ne_zero.mpr ne]
  ring

private theorem square_y (C : WeierstrassCurve ℚ) {x y : ℚ} (h : C.toAffine.Equation x y) :
    (2*y+C.a₁*x+C.a₃)^2 = 4*x^3 + C.b₂*x^2 + 2*C.b₄*x + C.b₆ := by
  rw [equation_iff] at h
  unfold b₂ b₄ b₆
  linear_combination 4 * h

/-- The invariant relation isolates the product without dividing by a
chord abscissa, which may be zero. -/
private theorem discriminant (C : WeierstrassCurve ℚ) (x u : ℚ) :
    (2*x*u*(x+u) + C.b₂*x*u + C.b₄*(x+u) + C.b₆)^2 -
      (4*x^3 + C.b₂*x^2 + 2*C.b₄*x + C.b₆) *
      (4*u^3 + C.b₂*u^2 + 2*C.b₄*u + C.b₆) =
    4*(x-u)^2 * ((x*u)^2 - C.b₄*x*u - C.b₆*(x+u) - C.b₈) := by
  linear_combination (x-u)^2 * C.b_relation

private theorem product_of_pair {p q s t d r : ℚ} (hd : d ≠ 0)
    (hs : (p+q)*d = s) (ht : (p-q)*d = t) (h : s^2 - t^2 = 4*d*r) :
    p*q = r/d := by
  apply (eq_div_iff hd).mpr
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) hd)
  rw [← h, ← hs, ← ht]
  ring

private theorem paired (C : WeierstrassCurve ℚ) {x y u v : ℚ}
    (hx : C.toAffine.Equation x y) (hu : C.toAffine.Equation u v) (ne : x ≠ u) :
    let l := (y-v)/(x-u)
    let m := (y+v+C.a₁*u+C.a₃)/(x-u)
    let p := l^2 + C.a₁*l - C.a₂ - x - u
    let q := m^2 + C.a₁*m - C.a₂ - x - u
    p*q = ((x*u)^2 - C.b₄*x*u - C.b₆*(x+u) - C.b₈)/(x-u)^2 ∧
    p-q = -((2*y+C.a₁*x+C.a₃)*(2*v+C.a₁*u+C.a₃))/(x-u)^2 ∧
    p+q = (2*x*u*(x+u) + C.b₂*x*u + C.b₄*(x+u) + C.b₆)/(x-u)^2 ∧
    (p+C.a₂+x+u)*(x-u)^2 = (y-v)^2 + C.a₁*(y-v)*(x-u) ∧
    (q+C.a₂+x+u)*(x-u)^2 =
      (y+v+C.a₁*u+C.a₃)^2 + C.a₁*(y+v+C.a₁*u+C.a₃)*(x-u) ∧
    l*(y+v+C.a₁*u+C.a₃)+C.a₁*y = x^2+x*u+u^2+C.a₂*(x+u)+C.a₄ := by
  intro l m p q
  have dp : (p+C.a₂+x+u)*(x-u)^2 = (y-v)^2 + C.a₁*(y-v)*(x-u) :=
    clear_slope _ _ _ _ _ ne
  have dq : (q+C.a₂+x+u)*(x-u)^2 =
      (y+v+C.a₁*u+C.a₃)^2 + C.a₁*(y+v+C.a₁*u+C.a₃)*(x-u) :=
    clear_slope _ _ _ _ _ ne
  have xy := (equation_iff _ _).mp hx
  have uv := (equation_iff _ _).mp hu
  have sm : (p+q)*(x-u)^2 = 2*x*u*(x+u)+C.b₂*x*u+C.b₄*(x+u)+C.b₆ := by
    unfold b₂ b₄ b₆
    linear_combination dp + dq + 2 * xy + 2 * uv
  have df : (p-q)*(x-u)^2 = -((2*y+C.a₁*x+C.a₃)*(2*v+C.a₁*u+C.a₃)) := by
    linear_combination dp - dq
  have h := sub_ne_zero.mpr ne
  have d := pow_ne_zero 2 h
  refine ⟨product_of_pair d sm df ?_, (eq_div_iff d).mpr df, (eq_div_iff d).mpr sm,
    dp, dq, ?_⟩
  · rw [neg_sq, mul_pow, square_y C hx, square_y C hu]
    exact discriminant C x u
  · apply mul_right_cancel₀ h
    have dl : l*(x-u) = y-v := div_mul_cancel₀ _ h
    linear_combination (y+v+C.a₁*u+C.a₃) * dl + xy - uv

end RationalChords
/- End shared rational chord identities. -/

open RationalChords WeierstrassCurve WeierstrassCurve.Affine

theorem Conjectures.CenterManuscripts.JicamaDaikonParsnip : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d e x y u v U V : ℚ, -(a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e) ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, b, c, d, e)).toAffine.Equation x y → (W (a, b, c, d, e)).toAffine.Equation u v → (W (a, b, c, d, e)).toAffine.Equation U V → V ≠ 0 → (((W (a, b, c, d, e)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, c, d, e)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, c, d, e)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - c)) ∧ ((W (a, b, c, d, e)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (- (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y) - a * (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - c)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) * (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (x ^ 2 * u ^ 2 - 2 * d * x * u - a * c * x * u - c ^ 2 * x - c ^ 2 * u + a * c * d - b * c ^ 2 + d ^ 2 - 4 * e * x - 4 * e * u - a ^ 2 * e - 4 * b * e) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = - (a ^ 2 * x * u + a * c * x + a * c * u + c ^ 2 + 2 * a * u * y + 2 * a * x * v + 2 * c * y + 2 * c * v + 4 * y * v) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (2 * x * u * (x + u) + a ^ 2 * x * u + a * c * x + a * c * u + 4 * b * x * u + c ^ 2 + 2 * d * x + 2 * d * u + 4 * e) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y + v + a * u + c) ^ 2 + a * (y + v + a * u + c) * (x - u)) ∧ ((W (a, b, c, d, e)).toAffine.Equation x (- y - a * x - c)) ∧ ((W (a, b, c, d, e)).toAffine.Equation u (- v - a * u - c)) ∧ (V ^ 2 + a * U * V + c * V = U ^ 3 + b * U ^ 2 + d * U + e) ∧ ((W (a, b, c, d, e)).toAffine.Equation U (- V - a * U - c)) ∧ ((W (a, b, c, d, e)).b₂ = a ^ 2 + 4 * b) ∧ ((W (a, b, c, d, e)).b₄ = a * c + 2 * d) ∧ ((W (a, b, c, d, e)).b₆ = c ^ 2 + 4 * e) ∧ ((W (a, b, c, d, e)).b₈ = a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) ∧ ((W (a, b, c, d, e)).c₄ = (a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)) ∧ ((W (a, b, c, d, e)).c₆ = -(a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * (c ^ 2 + 4 * e)) ∧ ((W (a, b, c, d, e)).Δ = -(a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e)) ∧ ((W (a, b, c, d, e)).Δ ≠ 0) ∧ ((W (a, b, c, d, e)).c₄ ^ 3 - (W (a, b, c, d, e)).c₆ ^ 2 = 1728 * (W (a, b, c, d, e)).Δ) ∧ (y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e) ∧ (v ^ 2 + a * u * v + c * v = u ^ 3 + b * u ^ 2 + d * u + e) ∧ (((y - v) / (x - u)) * (y + v + a * u + c) + a * y = x ^ 2 + x * u + u ^ 2 + b * (x + u) + d))) := by
  intro W a b c d e x y u v U V hΔ hxu _ _ hx hu hU _
  let C := W (a,b,c,d,e)
  have pos := meeting C hx hu hxu ((y-v)/(x-u)) rfl
  have neg := crossed C hx hu hxu
  obtain ⟨hp,hm,hs,ep,em,slope⟩ := paired C hx hu hxu
  have hb₂ : C.b₂ = a^2+4*b := rfl
  have hb₄ : C.b₄ = a*c+2*d := add_comm (2*d) (a*c)
  have hb₆ : C.b₆ = c^2+4*e := rfl
  have hb₈ : C.b₈ = a^2*e+4*b*e-a*c*d+b*c^2-d^2 := rfl
  have hdisc : C.Δ = -(a^2+4*b)^2*(a^2*e+4*b*e-a*c*d+b*c^2-d^2)
      - 8*(a*c+2*d)^3 - 27*(c^2+4*e)^2 + 9*(a^2+4*b)*(a*c+2*d)*(c^2+4*e) := by
    rw [Δ, hb₂, hb₄, hb₆, hb₈]
  refine ⟨pos.1, neg.1, pos.2, neg.2, hp.trans ?_, hm.trans ?_, hs.trans ?_, ep, em,
    (equation_neg _ _).mpr hx, (equation_neg _ _).mpr hu, (equation_iff _ _).mp hU,
    (equation_neg _ _).mpr hU,
    hb₂, hb₄, hb₆, hb₈, ?_, ?_, hdisc, hdisc.trans_ne hΔ, C.c_relation.symm,
    (equation_iff _ _).mp hx, (equation_iff _ _).mp hu, slope⟩
  · rw [hb₄, hb₆, hb₈]
    ring
  · dsimp only [C, W]
    ring
  · rw [hb₂, hb₄, hb₆]
    ring
  · rw [c₄, hb₂, hb₄]
  · rw [c₆, hb₂, hb₄, hb₆]

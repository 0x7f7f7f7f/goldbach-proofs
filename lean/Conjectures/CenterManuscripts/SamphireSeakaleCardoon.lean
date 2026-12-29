import Mathlib

open WeierstrassCurve.Affine
theorem Conjectures.CenterManuscripts.SamphireSeakaleCardoon : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y u v U V : ℚ, - a ^ 6 * c + a ^ 3 * b ^ 3 + 36 * a ^ 3 * b * c - 27 * b ^ 4 - 216 * b ^ 2 * c - 432 * c ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, 0, b, 0, c)).toAffine.Equation x y → (W (a, 0, b, 0, c)).toAffine.Equation u v → (W (a, 0, b, 0, c)).toAffine.Equation U V → V ≠ 0 → (((W (a, 0, b, 0, c)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, b, 0, c)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, b, 0, c)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - b)) ∧ ((W (a, 0, b, 0, c)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (- (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y) - a * (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - b)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) * (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = ((x * u) ^ 2 - a * b * x * u - b ^ 2 * (x + u) - 4 * c * (x + u) - a ^ 2 * c) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = - ((a * x + b + 2 * y) * (a * u + b + 2 * v)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = (a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + 4 * c + 2 * x * u * (x + u)) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y + v + a * u + b) ^ 2 + a * (y + v + a * u + b) * (x - u)) ∧ ((W (a, 0, b, 0, c)).toAffine.Equation x (- y - a * x - b)) ∧ ((W (a, 0, b, 0, c)).toAffine.Equation u (- v - a * u - b)) ∧ (V ^ 2 + a * U * V + b * V = U ^ 3 + c) ∧ ((W (a, 0, b, 0, c)).toAffine.Equation U (- V - a * U - b)) ∧ ((W (a, 0, b, 0, c)).b₂ = a ^ 2) ∧ ((W (a, 0, b, 0, c)).b₄ = a * b) ∧ ((W (a, 0, b, 0, c)).b₆ = b ^ 2 + 4 * c) ∧ ((W (a, 0, b, 0, c)).b₈ = a ^ 2 * c) ∧ ((W (a, 0, b, 0, c)).c₄ = a ^ 4 - 24 * a * b) ∧ ((W (a, 0, b, 0, c)).c₆ = - a ^ 6 + 36 * a ^ 3 * b - 216 * b ^ 2 - 864 * c) ∧ ((W (a, 0, b, 0, c)).Δ = - a ^ 6 * c + a ^ 3 * b ^ 3 + 36 * a ^ 3 * b * c - 27 * b ^ 4 - 216 * b ^ 2 * c - 432 * c ^ 2) ∧ ((W (a, 0, b, 0, c)).Δ ≠ 0) ∧ ((W (a, 0, b, 0, c)).c₄ ^ 3 - (W (a, 0, b, 0, c)).c₆ ^ 2 = 1728 * (W (a, 0, b, 0, c)).Δ) ∧ (y ^ 2 + a * x * y + b * y = x ^ 3 + c) ∧ (v ^ 2 + a * u * v + b * v = u ^ 3 + c) ∧ (((y - v) / (x - u)) * (y + v + a * x + b) = x ^ 2 + x * u + u ^ 2 - a * v))) := by
  intro W a b c x y u v U V hd hx _ _ h k l _
  have d := sub_ne_zero.mpr hx
  have eq (z w : ℚ) : (W (a,0,b,0,c)).toAffine.Equation z w ↔
      w^2+a*z*w+b*w = z^3+c := by simp [equation_iff,W]
  have n (z w : ℚ) (p : (W (a,0,b,0,c)).toAffine.Equation z w) :
      (W (a,0,b,0,c)).toAffine.Equation z (-w-a*z-b) := by
    rw [eq];linear_combination (eq _ _).mp p
  have line (w : ℚ) (p : (W (a,0,b,0,c)).toAffine.Equation u w) :=
    equation_negAdd h p (fun z => hx z.1)
  have z := line v k
  have t := line _ (n _ _ k)
  simp only [slope_of_X_ne hx,negAddY,addX,W,sub_zero,
    show y-(-v-a*u-b) = y+v+a*u+b by ring] at z t
  have i := (eq _ _).mp h
  have j := (eq _ _).mp k
  have e : (W (a,0,b,0,c)).Δ = -a^6*c+a^3*b^3+36*a^3*b*c-27*b^4-216*b^2*c-432*c^2 := by
    simp only [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈];ring
  let f := fun m : ℚ => m^2+a*m-x-u
  let m := (y-v)/(x-u)
  let r := (y+v+a*u+b)/(x-u)
  have ad : f m + f r = (2*x*u*(x+u)+a*b*(x+u)+b^2+4*c+a^2*x*u)/(x-u)^2 := by
    unfold f m r;field_simp;linear_combination 2*i+2*j
  have sb : f m - f r = -((2*v+a*u+b)*(2*y+a*x+b))/(x-u)^2 := by
    unfold f m r;field_simp;ring
  refine ⟨z,t,n _ _ z,n _ _ t,?_,by rw [sb];ring,by rw [ad];ring,?_,?_,n _ _ h,n _ _ k,(eq _ _).mp l,n _ _ l,
    ?_,?_,?_,?_,?_,?_,e,e.symm ▸ hd,(W (a,0,b,0,c)).c_relation.symm,i,j,?_⟩
  · have p : (2*y+a*x+b)^2 = 4*(x^3+c)+(a*x+b)^2 := by linear_combination 4*i
    have q : (2*v+a*u+b)^2 = 4*(u^3+c)+(a*u+b)^2 := by linear_combination 4*j
    have w : f m*f r = ((f m + f r)^2 - (f m - f r)^2)/4 := by ring
    rw [w,ad,sb,div_pow,div_pow,neg_sq,mul_pow (2*v+a*u+b),p,q]
    field_simp;ring
  · field_simp;ring
  · field_simp;ring
  case refine_10 => field_simp;linear_combination i-j
  all_goals simp only [W,WeierstrassCurve.c₄,WeierstrassCurve.c₆,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  all_goals ring

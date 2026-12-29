import Mathlib

open WeierstrassCurve.Affine
set_option maxHeartbeats 500000 in
theorem Conjectures.CenterManuscripts.ArracachaMacaAhipa : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d x y u v U V : ℚ, -a ^ 6 * d - a ^ 4 * b * c ^ 2 - 12 * a ^ 4 * b * d + a ^ 3 * c ^ 3 + 36 * a ^ 3 * c * d - 8 * a ^ 2 * b ^ 2 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 36 * a * b * c ^ 3 + 144 * a * b * c * d - 16 * b ^ 3 * c ^ 2 - 64 * b ^ 3 * d - 27 * c ^ 4 - 216 * c ^ 2 * d - 432 * d ^ 2 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, b, c, 0, d)).toAffine.Equation x y → (W (a, b, c, 0, d)).toAffine.Equation u v → (W (a, b, c, 0, d)).toAffine.Equation U V → V ≠ 0 → (((W (a, b, c, 0, d)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, c, 0, d)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y)) ∧ ((W (a, b, c, 0, d)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - c)) ∧ ((W (a, b, c, 0, d)).toAffine.Equation (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) (- (((y + v + a * u + c) / (x - u)) * ((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - x) + y) - a * (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) - c)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) * (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (x ^ 2 * u ^ 2 - a * c * x * u - c ^ 2 * x - c ^ 2 * u - 4 * d * x - 4 * d * u - a ^ 2 * d - 4 * b * d - b * c ^ 2) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) - (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = - (a ^ 2 * x * u + a * c * x + a * c * u + c ^ 2 + 2 * a * u * y + 2 * a * x * v + 2 * c * y + 2 * c * v + 4 * y * v) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + (((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) = (2 * x * u * (x + u) + a ^ 2 * x * u + a * c * x + a * c * u + 4 * b * x * u + c ^ 2 + 4 * d) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u + c) / (x - u)) ^ 2 + a * ((y + v + a * u + c) / (x - u)) - b - x - u) + b + x + u) * (x - u) ^ 2 = (y + v + a * u + c) ^ 2 + a * (y + v + a * u + c) * (x - u)) ∧ ((W (a, b, c, 0, d)).toAffine.Equation x (- y - a * x - c)) ∧ ((W (a, b, c, 0, d)).toAffine.Equation u (- v - a * u - c)) ∧ (V ^ 2 + a * U * V + c * V = U ^ 3 + b * U ^ 2 + d) ∧ ((W (a, b, c, 0, d)).toAffine.Equation U (- V - a * U - c)) ∧ ((W (a, b, c, 0, d)).b₂ = a ^ 2 + 4 * b) ∧ ((W (a, b, c, 0, d)).b₄ = a * c) ∧ ((W (a, b, c, 0, d)).b₆ = c ^ 2 + 4 * d) ∧ ((W (a, b, c, 0, d)).b₈ = a ^ 2 * d + 4 * b * d + b * c ^ 2) ∧ ((W (a, b, c, 0, d)).c₄ = a ^ 4 + 8 * a ^ 2 * b + 16 * b ^ 2 - 24 * a * c) ∧ ((W (a, b, c, 0, d)).c₆ = -a ^ 6 - 12 * a ^ 4 * b - 48 * a ^ 2 * b ^ 2 + 36 * a ^ 3 * c - 64 * b ^ 3 + 144 * a * b * c - 216 * c ^ 2 - 864 * d) ∧ ((W (a, b, c, 0, d)).Δ = -a ^ 6 * d - a ^ 4 * b * c ^ 2 - 12 * a ^ 4 * b * d + a ^ 3 * c ^ 3 + 36 * a ^ 3 * c * d - 8 * a ^ 2 * b ^ 2 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 36 * a * b * c ^ 3 + 144 * a * b * c * d - 16 * b ^ 3 * c ^ 2 - 64 * b ^ 3 * d - 27 * c ^ 4 - 216 * c ^ 2 * d - 432 * d ^ 2) ∧ ((W (a, b, c, 0, d)).Δ ≠ 0) ∧ ((W (a, b, c, 0, d)).c₄ ^ 3 - (W (a, b, c, 0, d)).c₆ ^ 2 = 1728 * (W (a, b, c, 0, d)).Δ) ∧ (y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d) ∧ (v ^ 2 + a * u * v + c * v = u ^ 3 + b * u ^ 2 + d) ∧ (((y - v) / (x - u)) * (y + v + a * u + c) + a * y = x ^ 2 + x * u + u ^ 2 + b * (x + u)))) := by
  intro W a b c d x y u v U V hd hx _ _ h k l _
  have hx' := sub_ne_zero.mpr hx
  have eq (z w : ℚ) : (W (a,b,c,0,d)).toAffine.Equation z w ↔
      w^2+a*z*w+c*w = z^3+b*z^2+d := by simp [equation_iff,W]
  have n (z w : ℚ) (p : (W (a,b,c,0,d)).toAffine.Equation z w) :
      (W (a,b,c,0,d)).toAffine.Equation z (-w-a*z-c) := by
    rw [eq];linear_combination (eq _ _).mp p
  have line (w : ℚ) (p : (W (a,b,c,0,d)).toAffine.Equation u w) :=
    equation_negAdd h p (fun z => hx z.1)
  have z := line v k
  have t := line _ (n _ _ k)
  simp only [slope_of_X_ne hx,negAddY,addX,W,
    show y-(-v-a*u-c) = y+v+a*u+c by ring] at z t
  have i := (eq _ _).mp h
  have j := (eq _ _).mp k
  have e : (W (a,b,c,0,d)).Δ = -a ^ 6 * d - a ^ 4 * b * c ^ 2 - 12 * a ^ 4 * b * d + a ^ 3 * c ^ 3 + 36 * a ^ 3 * c * d - 8 * a ^ 2 * b ^ 2 * c ^ 2 - 48 * a ^ 2 * b ^ 2 * d + 36 * a * b * c ^ 3 + 144 * a * b * c * d - 16 * b ^ 3 * c ^ 2 - 64 * b ^ 3 * d - 27 * c ^ 4 - 216 * c ^ 2 * d - 432 * d ^ 2 := by
    simp only [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈];ring
  let f := fun m : ℚ => m^2+a*m-b-x-u
  let m := (y-v)/(x-u)
  let r := (y+v+a*u+c)/(x-u)
  have ad : f m + f r = (2*x*u*(x+u)+a*c*(x+u)+c^2+4*d+4*b*x*u+a^2*x*u)/(x-u)^2 := by
    unfold f m r;field_simp;linear_combination 2*i+2*j
  have sb : f m - f r = -((2*v+a*u+c)*(2*y+a*x+c))/(x-u)^2 := by
    unfold f m r;field_simp;ring
  refine ⟨z,t,n _ _ z,n _ _ t,?_,by rw [sb];ring,by rw [ad];ring,?_,?_,n _ _ h,n _ _ k,(eq _ _).mp l,n _ _ l,
    ?_,?_,?_,?_,?_,?_,e,e.symm ▸ hd,(W (a,b,c,0,d)).c_relation.symm,i,j,?_⟩
  · have p : (2*y+a*x+c)^2 = 4*(x^3+b*x^2+d)+(a*x+c)^2 := by linear_combination 4*i
    have q : (2*v+a*u+c)^2 = 4*(u^3+b*u^2+d)+(a*u+c)^2 := by linear_combination 4*j
    have w : f m*f r = ((f m + f r)^2 - (f m - f r)^2)/4 := by ring
    rw [w,ad,sb,div_pow,div_pow,neg_sq,mul_pow (2*v+a*u+c),p,q]
    field_simp;ring
  · field_simp;ring
  · field_simp;ring
  case refine_10 => field_simp;linear_combination i-j
  all_goals simp only [W,WeierstrassCurve.c₄,WeierstrassCurve.c₆,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  all_goals ring
